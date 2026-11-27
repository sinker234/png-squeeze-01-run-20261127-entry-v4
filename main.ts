// png-squeeze-01-run-20261127 entry, v4.
// v4 vs v3 (732,341, ~37 s, ALSO rejected at grading on run_completes
// timeout): the DP optimal parse now runs in an inline-WASM matcher
// (base64 inside this file, instantiated at runtime; Node 22 has
// WebAssembly built in, no network, no extra files). The WASM module
// mirrors v3's JS matcher/DP exactly — same hash, chain cuts, segment
// records and DP transitions — and was verified to produce bit-identical
// token streams on all 8 practice instances and on random data, so the
// practice score is unchanged at 732,341 while the parse drops from
// ~31 s to ~10 s single-CPU. Everything else (screen, lazy cost model,
// encode, safety nets) is v3 unchanged. Deterministic: fixed work
// budgets, no clock, no randomness. Node 22, no dependencies.

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { constants, deflateSync, inflateSync } from 'node:zlib';
const TIMING = process.env.PNG_TIMING === '1';
const T0 = Date.now();
const tlog = (...a) => { if (TIMING) console.error('[t+' + ((Date.now() - T0) / 1000).toFixed(2) + 's]', ...a); };

// ---------------------------------------------------------------- PNG codec
const SIGNATURE = Uint8Array.of(137, 80, 78, 71, 13, 10, 26, 10);
const CHANNELS = { 0: 1, 2: 3, 3: 1, 4: 2, 6: 4 };
const CRC_TABLE = (() => {
  const t = new Int32Array(256);
  for (let n = 0; n < 256; n++) {
    let c = n;
    for (let k = 0; k < 8; k++) c = c & 1 ? 0xedb88320 ^ (c >>> 1) : c >>> 1;
    t[n] = c;
  }
  return t;
})();
function crc32(bytes, start = 0, end = bytes.length) {
  let c = -1;
  for (let i = start; i < end; i++) c = CRC_TABLE[(c ^ bytes[i]) & 0xff] ^ (c >>> 8);
  return (c ^ -1) >>> 0;
}
function adler32(buf) {
  let a = 1, b = 0;
  for (let i = 0; i < buf.length;) {
    const end = Math.min(buf.length, i + 5552);
    for (; i < end; i++) { a += buf[i]; b += a; }
    a %= 65521; b %= 65521;
  }
  return ((b << 16) | a) >>> 0;
}
const ascii = (s) => Uint8Array.from(s, (ch) => ch.charCodeAt(0));
function pngOf(chunks) {
  let size = SIGNATURE.length;
  for (const [, data] of chunks) size += 12 + data.length;
  const out = new Uint8Array(size);
  const view = new DataView(out.buffer);
  out.set(SIGNATURE, 0);
  let at = SIGNATURE.length;
  for (const [type, data] of chunks) {
    view.setUint32(at, data.length);
    out.set(ascii(type), at + 4);
    out.set(data, at + 8);
    view.setUint32(at + 8 + data.length, crc32(out, at + 4, at + 8 + data.length));
    at += 12 + data.length;
  }
  return out;
}
function ihdrOf(width, height, colourType) {
  const d = new Uint8Array(13);
  const v = new DataView(d.buffer);
  v.setUint32(0, width);
  v.setUint32(4, height);
  d[8] = 8;
  d[9] = colourType;
  return d;
}
function paeth(a, b, c) {
  const p = a + b - c;
  const pa = p > a ? p - a : a - p;
  const pb = p > b ? p - b : b - p;
  const pc = p > c ? p - c : c - p;
  if (pa <= pb && pa <= pc) return a;
  return pb <= pc ? b : c;
}
function filterRow(type, cur, prev, bpp, out) {
  const n = cur.length;
  if (type === 0) out.set(cur);
  else if (type === 1) {
    for (let i = 0; i < n; i++) out[i] = cur[i] - (i >= bpp ? cur[i - bpp] : 0);
  } else if (type === 2) {
    for (let i = 0; i < n; i++) out[i] = cur[i] - (prev === null ? 0 : prev[i]);
  } else if (type === 3) {
    for (let i = 0; i < n; i++) out[i] = cur[i] - (((i >= bpp ? cur[i - bpp] : 0) + (prev === null ? 0 : prev[i])) >> 1);
  } else {
    for (let i = 0; i < n; i++) {
      const a = i >= bpp ? cur[i - bpp] : 0;
      const b = prev === null ? 0 : prev[i];
      const c = prev !== null && i >= bpp ? prev[i - bpp] : 0;
      out[i] = cur[i] - paeth(a, b, c);
    }
  }
}
function signedSum(row) {
  let s = 0;
  for (let i = 0; i < row.length; i++) {
    const v = row[i];
    s += v < 128 ? v : 256 - v;
  }
  return s;
}

// Decode a PNG (bit depth 8, non-interlaced) to RGBA. Throws on bad input.
function decodePng(bytes) {
  if (bytes.length < 8 || SIGNATURE.some((b, i) => bytes[i] !== b)) throw new Error('bad PNG signature');
  const view = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  let at = 8;
  let header = null, palette = null, trns = null;
  const idat = [];
  let ended = false;
  while (at < bytes.length) {
    if (ended) throw new Error('bytes after IEND');
    const len = view.getUint32(at);
    const type = String.fromCharCode(bytes[at + 4], bytes[at + 5], bytes[at + 6], bytes[at + 7]);
    if (crc32(bytes, at + 4, at + 8 + len) !== view.getUint32(at + 8 + len)) throw new Error('bad CRC in ' + type);
    const data = bytes.subarray(at + 8, at + 8 + len);
    at += 12 + len;
    if (type === 'IHDR') {
      const dv = new DataView(data.buffer, data.byteOffset, 13);
      header = { width: dv.getUint32(0), height: dv.getUint32(4), depth: data[8], colourType: data[9], interlace: data[12] };
      if (header.depth !== 8 || header.interlace !== 0 || !Object.hasOwn(CHANNELS, header.colourType)) throw new Error('unsupported IHDR');
    } else if (type === 'PLTE') palette = data;
    else if (type === 'tRNS') trns = data;
    else if (type === 'IDAT') idat.push(data);
    else if (type === 'IEND') ended = true;
    else throw new Error('unsupported chunk ' + type);
  }
  if (!ended || !header || idat.length === 0) throw new Error('truncated PNG');
  const { width, height, colourType } = header;
  const bpp = CHANNELS[colourType];
  const stride = width * bpp;
  const expected = height * (stride + 1);
  const raw = inflateSync(idat.length === 1 ? idat[0] : Buffer.concat(idat), { maxOutputLength: expected + 1 });
  if (raw.length !== expected) throw new Error('bad IDAT length');
  const samples = new Uint8Array(height * stride);
  for (let y = 0; y < height; y++) {
    const ft = raw[y * (stride + 1)];
    if (ft > 4) throw new Error('bad filter type');
    const src = y * (stride + 1) + 1;
    const o = y * stride, p = o - stride;
    if (ft === 0) samples.set(raw.subarray(src, src + stride), o);
    else if (ft === 1) {
      for (let i = 0; i < stride; i++) samples[o + i] = raw[src + i] + (i >= bpp ? samples[o + i - bpp] : 0);
    } else if (ft === 2) {
      for (let i = 0; i < stride; i++) samples[o + i] = raw[src + i] + (y > 0 ? samples[p + i] : 0);
    } else if (ft === 3) {
      for (let i = 0; i < stride; i++) samples[o + i] = raw[src + i] + (((i >= bpp ? samples[o + i - bpp] : 0) + (y > 0 ? samples[p + i] : 0)) >> 1);
    } else {
      for (let i = 0; i < stride; i++) {
        const a = i >= bpp ? samples[o + i - bpp] : 0;
        const b = y > 0 ? samples[p + i] : 0;
        const c = y > 0 && i >= bpp ? samples[p + i - bpp] : 0;
        samples[o + i] = raw[src + i] + paeth(a, b, c);
      }
    }
  }
  const n = width * height;
  const rgba = new Uint8Array(n * 4);
  if (colourType === 6) rgba.set(samples);
  else if (colourType === 2) {
    const key = trns === null ? -1 : (trns[1] << 16) | (trns[3] << 8) | trns[5];
    for (let i = 0, s = 0, d = 0; i < n; i++, s += 3, d += 4) {
      rgba[d] = samples[s]; rgba[d + 1] = samples[s + 1]; rgba[d + 2] = samples[s + 2];
      rgba[d + 3] = ((samples[s] << 16) | (samples[s + 1] << 8) | samples[s + 2]) === key ? 0 : 255;
    }
  } else if (colourType === 0) {
    const key = trns === null ? -1 : trns[1];
    for (let i = 0, d = 0; i < n; i++, d += 4) {
      const g = samples[i];
      rgba[d] = rgba[d + 1] = rgba[d + 2] = g;
      rgba[d + 3] = g === key ? 0 : 255;
    }
  } else if (colourType === 4) {
    for (let i = 0, s = 0, d = 0; i < n; i++, s += 2, d += 4) {
      rgba[d] = rgba[d + 1] = rgba[d + 2] = samples[s];
      rgba[d + 3] = samples[s + 1];
    }
  } else {
    const entries = palette.length / 3;
    const lut = new Uint8Array(entries * 4);
    for (let e = 0; e < entries; e++) {
      lut[e * 4] = palette[e * 3]; lut[e * 4 + 1] = palette[e * 3 + 1]; lut[e * 4 + 2] = palette[e * 3 + 2];
      lut[e * 4 + 3] = trns !== null && e < trns.length ? trns[e] : 255;
    }
    for (let i = 0, d = 0; i < n; i++, d += 4) {
      const e = samples[i];
      if (e >= entries) throw new Error('palette index out of range');
      rgba[d] = lut[e * 4]; rgba[d + 1] = lut[e * 4 + 1]; rgba[d + 2] = lut[e * 4 + 2]; rgba[d + 3] = lut[e * 4 + 3];
    }
  }
  return { width, height, rgba };
}

// ---------------------------------------------------------------- forms/screen
// Colour-type / palette forms and per-row filter screening, following the
// kit's published method (generator/subject/scale.mjs): the scale
// compressor's screen, with zlib level 6 as the weighing compressor.
function analyse(rgba) {
  const n = rgba.length >>> 2;
  const u32 = new Uint32Array(rgba.buffer, rgba.byteOffset, n);
  let opaque = true, grey = true;
  const counts = new Map();
  let many = false;
  for (let i = 0, d = 0; i < n; i++, d += 4) {
    if (rgba[d + 3] !== 255) opaque = false;
    if (rgba[d] !== rgba[d + 1] || rgba[d] !== rgba[d + 2]) grey = false;
    if (!many) {
      const c = u32[i];
      const k = counts.get(c);
      if (k === undefined) {
        if (counts.size === 256) many = true;
        else counts.set(c, 1);
      } else counts.set(c, k + 1);
    }
  }
  const colours = many ? null : [...counts.keys()].map((c) => {
    const b = new Uint8Array(Uint32Array.of(c).buffer);
    return { rgba: [b[0], b[1], b[2], b[3]], word: c, count: counts.get(c) };
  });
  return { opaque, grey, colours };
}
function transparentKey(rgba, grey) {
  let key = -1;
  for (let d = 0; d < rgba.length; d += 4) {
    const a = rgba[d + 3];
    if (a === 255) continue;
    if (a !== 0) return null;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (key === -1) key = v;
    else if (key !== v) return null;
  }
  if (key === -1) return null;
  for (let d = 0; d < rgba.length; d += 4) {
    if (rgba[d + 3] !== 255) continue;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (v === key) return null;
  }
  return key;
}
function samplesOf(rgba, ct) {
  const n = rgba.length >>> 2;
  if (ct === 6) return rgba;
  const ch = ct === 0 ? 1 : ct === 4 ? 2 : 3;
  const out = new Uint8Array(n * ch);
  for (let i = 0, d = 0, s = 0; i < n; i++, d += 4, s += ch) {
    if (ct === 0) out[s] = rgba[d];
    else if (ct === 4) { out[s] = rgba[d]; out[s + 1] = rgba[d + 3]; }
    else { out[s] = rgba[d]; out[s + 1] = rgba[d + 1]; out[s + 2] = rgba[d + 2]; }
  }
  return out;
}
function paletteForm(rgba, colours, order) {
  const lum = (c) => 299 * c.rgba[0] + 587 * c.rgba[1] + 114 * c.rgba[2];
  const entries = [...colours].sort((x, y) => {
    const ta = x.rgba[3] === 255 ? 1 : 0;
    const tb = y.rgba[3] === 255 ? 1 : 0;
    if (ta !== tb) return ta - tb;
    if (ta === 0 && x.rgba[3] !== y.rgba[3]) return x.rgba[3] - y.rgba[3];
    if (order === 'luminance') return lum(x) - lum(y) || x.word - y.word;
    return y.count - x.count || x.word - y.word;
  });
  const index = new Map(entries.map((c, i) => [c.word, i]));
  const plte = new Uint8Array(entries.length * 3);
  let transparent = 0;
  entries.forEach((c, i) => {
    plte[i * 3] = c.rgba[0]; plte[i * 3 + 1] = c.rgba[1]; plte[i * 3 + 2] = c.rgba[2];
    if (c.rgba[3] !== 255) transparent = i + 1;
  });
  const trns = transparent === 0 ? null : Uint8Array.from(entries.slice(0, transparent), (c) => c.rgba[3]);
  const n = rgba.length >>> 2;
  const u32 = new Uint32Array(rgba.buffer, rgba.byteOffset, n);
  const indices = new Uint8Array(n);
  for (let i = 0; i < n; i++) indices[i] = index.get(u32[i]);
  return { plte, trns, indices };
}
function formsOf(rgba) {
  const { opaque, grey, colours } = analyse(rgba);
  const forms = [];
  if (colours !== null) {
    for (const [order, filters] of [['count', [0]], ['luminance', [0, 'minsum', 'brute']]]) {
      const p = paletteForm(rgba, colours, order);
      forms.push({ colourType: 3, bpp: 1, samples: p.indices, plte: p.plte, trns: p.trns, filters });
    }
    if (!grey) return forms;
  }
  const key = opaque ? null : transparentKey(rgba, grey);
  let ct, trns = null;
  if (grey) {
    ct = opaque || key !== null ? 0 : 4;
    if (key !== null) trns = Uint8Array.of(0, key);
  } else {
    ct = opaque || key !== null ? 2 : 6;
    if (key !== null) trns = Uint8Array.of(0, key >>> 16, 0, (key >>> 8) & 0xff, 0, key & 0xff);
  }
  const bpp = { 0: 1, 2: 3, 4: 2, 6: 4 }[ct];
  forms.push({ colourType: ct, bpp, samples: samplesOf(rgba, ct), plte: null, trns, filters: [0, 2, 'pairs', 'brute'] });
  return forms;
}
const SCREEN = Object.freeze({ level: 6, memLevel: 8, strategy: constants.Z_DEFAULT_STRATEGY });
const BRUTE_CONTEXT = 32768;
const BRUTE_LEVEL = 4;
function pairsOf(row, seen, stamp) {
  let n = 0;
  for (let i = 1; i < row.length; i++) {
    const pair = (row[i - 1] << 8) | row[i];
    if (seen[pair] !== stamp) { seen[pair] = stamp; n++; }
  }
  return n;
}
function filtered(samples, width, height, bpp, choice, raw = new Uint8Array(height * (width * bpp + 1)), bruteStride = 1) {
  const stride = width * bpp;
  const trial = Array.from({ length: 5 }, (_, t) => {
    const row = new Uint8Array(stride + 1);
    row[0] = t;
    return row;
  });
  const seen = new Uint32Array(65536);
  let stamp = 0;
  let lastType = 0; // brute stride: rows between scored rows reuse this filter
  for (let y = 0; y < height; y++) {
    const cur = samples.subarray(y * stride, (y + 1) * stride);
    const prev = y === 0 ? null : samples.subarray((y - 1) * stride, y * stride);
    const at = y * (stride + 1);
    if (typeof choice === 'number') {
      raw[at] = choice;
      filterRow(choice, cur, prev, bpp, raw.subarray(at + 1, at + 1 + stride));
      continue;
    }
    if (choice === 'brute' && bruteStride > 1 && y % bruteStride !== 0) {
      raw[at] = lastType;
      filterRow(lastType, cur, prev, bpp, raw.subarray(at + 1, at + 1 + stride));
      continue;
    }
    const before = raw.subarray(Math.max(0, at - BRUTE_CONTEXT), at);
    let type = 0, best = Infinity;
    for (let t = 0; t < 5; t++) {
      filterRow(t, cur, prev, bpp, trial[t].subarray(1));
      let cost;
      if (choice === 'minsum') cost = signedSum(trial[t].subarray(1));
      else if (choice === 'pairs') cost = pairsOf(trial[t].subarray(1), seen, ++stamp);
      else cost = deflateSync(trial[t], before.length === 0 ? { level: BRUTE_LEVEL, memLevel: 9 } : { level: BRUTE_LEVEL, memLevel: 9, dictionary: before }).length;
      if (cost < best) { best = cost; type = t; }
    }
    if (choice === 'brute') lastType = type;
    raw.set(trial[type], at);
  }
  return raw;
}
const chunkBytes = (form) => (form.plte === null ? 0 : 12 + form.plte.length) + (form.trns === null ? 0 : 12 + form.trns.length);
// Filtered outputs for several choices in ONE row pass: the five trial rows
// are built once per row and shared by every choice (the old code rebuilt
// them once per choice: 1+1+5 filter computations a row for [0, 2, pairs]).
// 'brute' is not merged: its per-row deflate trials need the choice's own
// preceding bytes as dictionary, so it runs in a second pass when in
// contention (see screen()). Only the trial filters some choice needs are
// computed. Byte-identical outputs to the per-choice filtered() calls.
function filteredMulti(samples, width, height, bpp, choices, raws) {
  const stride = width * bpp;
  const needHeuristic = choices.some((c) => typeof c !== 'number');
  const needed = new Set();
  for (const c of choices) if (typeof c === 'number') needed.add(c);
  if (needHeuristic) for (let t = 0; t < 5; t++) needed.add(t);
  const trial = Array.from({ length: 5 }, (_, t) => {
    const row = new Uint8Array(stride + 1);
    row[0] = t;
    return row;
  });
  const seen = new Uint32Array(65536);
  let stamp = 0;
  for (let y = 0; y < height; y++) {
    const cur = samples.subarray(y * stride, (y + 1) * stride);
    const prev = y === 0 ? null : samples.subarray((y - 1) * stride, y * stride);
    const at = y * (stride + 1);
    for (const t of needed) filterRow(t, cur, prev, bpp, trial[t].subarray(1));
    for (let ci = 0; ci < choices.length; ci++) {
      const choice = choices[ci];
      const raw = raws[ci];
      if (typeof choice === 'number') { raw.set(trial[choice], at); continue; }
      let type = 0, best = Infinity;
      for (let t = 0; t < 5; t++) {
        let cost;
        if (choice === 'minsum') cost = signedSum(trial[t].subarray(1));
        else cost = pairsOf(trial[t].subarray(1), seen, ++stamp);
        if (cost < best) { best = cost; type = t; }
      }
      raw.set(trial[type], at);
    }
  }
  return raws;
}
// The screen's winner: form, filter choice, filtered data and its zlib level-6
// stream (the scale compressor's output). Brute force is only run for a form
// whose cheaper choices are already close to the best, to bound the work.
function screen(rgba, width, height) {
  let best = null;
  const weigh = (form, choice, data, chunks) => {
    const zlib = deflateSync(data, SCREEN);
    const bytes = zlib.length + chunks;
    if (best === null || bytes < best.bytes) {
      best = { form, choice, data, zlib: new Uint8Array(zlib.buffer, zlib.byteOffset, zlib.length), bytes };
    }
    return bytes;
  };
  for (const form of formsOf(rgba)) {
    const size = height * (width * form.bpp + 1);
    const chunks = chunkBytes(form);
    const plain = form.filters.filter((c) => c !== 'brute');
    const raws = plain.map(() => new Uint8Array(size));
    filteredMulti(form.samples, width, height, form.bpp, plain, raws);
    let formBest = Infinity;
    for (let ci = 0; ci < plain.length; ci++) formBest = Math.min(formBest, weigh(form, plain[ci], raws[ci], chunks));
    // Brute force only when this form is in contention (within 25% of best),
    // and never for palette forms: on palette data the unfiltered rows always
    // win (verified on the practice flat instances), so the per-row deflate
    // trials are pure cost there.
    if (form.colourType !== 3 && form.filters.includes('brute') && (best === null || formBest <= best.bytes * 1.25)) {
      const braw = new Uint8Array(size);
      filtered(form.samples, width, height, form.bpp, 'brute', braw, BRUTE_STRIDE);
      weigh(form, 'brute', braw, chunks);
    }
  }
  return best;
}
function pngOfForm(width, height, form, idat) {
  const chunks = [['IHDR', ihdrOf(width, height, form.colourType)]];
  if (form.plte !== null) chunks.push(['PLTE', form.plte]);
  if (form.trns !== null) chunks.push(['tRNS', form.trns]);
  chunks.push(['IDAT', idat]);
  chunks.push(['IEND', new Uint8Array(0)]);
  return pngOf(chunks);
}
// Own zopfli-style deflate: cost-aware lazy LZ77 + per-block dynamic Huffman.
// Written from the deflate spec (RFC 1951) and first principles; no external code.
const LEN_BASE = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258];
const LEN_EXT = [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0];
const DIST_BASE = [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577];
const DIST_EXT = [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13];

// len -> symbol / extra bits
const LEN_SYM = new Uint16Array(259);
const LEN_SYM_EXT = new Uint8Array(259);
for (let s = 0; s < 29; s++) {
  const end = s === 28 ? 258 : LEN_BASE[s + 1] - 1;
  for (let l = LEN_BASE[s]; l <= end; l++) { LEN_SYM[l] = 257 + s; LEN_SYM_EXT[l] = LEN_EXT[s]; }
}
// dist -> symbol / extra bits
const DIST_SYM = new Uint16Array(32769);
const DIST_SYM_EXT = new Uint8Array(32769);
for (let s = 0; s < 30; s++) {
  const end = s === 29 ? 32768 : DIST_BASE[s + 1] - 1;
  for (let d = DIST_BASE[s]; d <= end; d++) { DIST_SYM[d] = s; DIST_SYM_EXT[d] = DIST_EXT[s]; }
}
// fixed Huffman lengths (RFC 1951)
const FIXED_LITLEN = new Uint8Array(288);
for (let i = 0; i < 288; i++) FIXED_LITLEN[i] = i < 144 ? 8 : i < 256 ? 9 : i < 280 ? 7 : 8;

// ---- Huffman: length-limited code lengths from frequencies ----
function buildLengths(freq, maxLen) {
  const n = freq.length;
  const len = new Uint8Array(n);
  let used = 0, single = -1;
  for (let i = 0; i < n; i++) if (freq[i] > 0) { used++; single = i; }
  if (used === 0) return len;
  if (used === 1) { len[single] = 1; return len; }
  // heap of {f, sym} / nodes; use arrays for speed
  const heapF = [];
  const heapS = [];
  const push = (f, s) => {
    heapF.push(f); heapS.push(s);
    let i = heapF.length - 1;
    while (i > 0) {
      const p = (i - 1) >> 1;
      if (heapF[p] <= heapF[i]) break;
      [heapF[p], heapF[i]] = [heapF[i], heapF[p]];
      [heapS[p], heapS[i]] = [heapS[i], heapS[p]];
      i = p;
    }
  };
  const pop = () => {
    const f = heapF[0], s = heapS[0];
    const lf = heapF.pop(), ls = heapS.pop();
    if (heapF.length > 0) {
      heapF[0] = lf; heapS[0] = ls;
      let i = 0;
      for (;;) {
        const l = i * 2 + 1, r = l + 1;
        let m = i;
        if (l < heapF.length && heapF[l] < heapF[m]) m = l;
        if (r < heapF.length && heapF[r] < heapF[m]) m = r;
        if (m === i) break;
        [heapF[m], heapF[i]] = [heapF[i], heapF[m]];
        [heapS[m], heapS[i]] = [heapS[i], heapS[m]];
        i = m;
      }
    }
    return [f, s];
  };
  // tree nodes stored as negative symbol ids for internal nodes
  const children = []; // index by -sym-1 -> [a,b]
  for (let i = 0; i < n; i++) if (freq[i] > 0) push(freq[i], i);
  while (heapF.length > 1) {
    const [f1, s1] = pop();
    const [f2, s2] = pop();
    const id = -children.length - 1;
    children.push([s1, s2]);
    push(f1 + f2, id);
  }
  const depths = new Uint8Array(n);
  const walk = (s, d) => {
    if (s >= 0) { depths[s] = d; return; }
    const [a, b] = children[-s - 1];
    walk(a, d + 1); walk(b, d + 1);
  };
  walk(heapS[0], 0);
  const finish = (lengths) => {
    let mD = 0, kraft = 0;
    for (let i = 0; i < n; i++) {
      if (lengths[i] > mD) mD = lengths[i];
      if (lengths[i] > 0) kraft += 2 ** -lengths[i];
    }
    if (mD <= maxLen && kraft <= 1 + 1e-9) return lengths;
    const L = Math.ceil(Math.log2(used));
    const out = new Uint8Array(n);
    const order = [];
    for (let i = 0; i < n; i++) if (freq[i] > 0) order.push(i);
    order.sort((a, b) => freq[b] - freq[a] || a - b);
    const k = (1 << L) - used; // symbols getting the shorter length L-1
    for (let i = 0; i < order.length; i++) out[order[i]] = i < k ? L - 1 : L;
    if (L - 1 < 1) out[order[0]] = 1;
    return out;
  };
  let maxD = 0;
  for (let i = 0; i < n; i++) if (depths[i] > maxD) maxD = depths[i];
  if (maxD <= maxLen) return finish(depths);
  // zlib-style overflow fix on bl_count, then reassign by frequency order
  const bl = new Uint32Array(maxLen + 1);
  for (let i = 0; i < n; i++) if (depths[i] > 0) bl[Math.min(depths[i], maxLen)]++;
  let overflow = 0;
  for (let i = 0; i < n; i++) if (depths[i] > maxLen) overflow++;
  let guard = 0;
  while (overflow > 0 && guard++ < 10000) {
    let m = maxLen - 1;
    while (m > 0 && bl[m] === 0) m--;
    bl[m]--;
    bl[m + 1] += 2;
    bl[maxLen]--;
    overflow -= 2;
  }
  // reassign lengths by frequency (most frequent -> shortest)
  const order = [];
  for (let i = 0; i < n; i++) if (freq[i] > 0) order.push(i);
  order.sort((a, b) => freq[b] - freq[a] || a - b);
  const out = new Uint8Array(n);
  let k = 0;
  for (let l = 1; l <= maxLen; l++) {
    for (let c = 0; c < bl[l] && k < order.length; c++) out[order[k++]] = l;
  }
  return finish(out);
}

// canonical codes from lengths
function canonCodes(len) {
  const n = len.length;
  const bl = new Uint32Array(16);
  for (let i = 0; i < n; i++) bl[len[i]]++;
  const next = new Uint32Array(16);
  let code = 0;
  for (let b = 1; b < 16; b++) { code = (code + bl[b - 1]) << 1; next[b] = code; }
  const codes = new Uint32Array(n);
  for (let i = 0; i < n; i++) if (len[i] > 0) codes[i] = next[len[i]]++;
  return codes;
}

// reverse bits for deflate (codes are written MSB-first within their length, but the
// bit stream packs LSB-first; canonical codes as computed are MSB-first values, so
// we must bit-reverse each code to its length when emitting)
function revBits(code, len) {
  let r = 0;
  for (let i = 0; i < len; i++) { r = (r << 1) | (code & 1); code >>>= 1; }
  return r;
}

// so a shorter-but-closer match can be chosen instead of the longest-but-far one.
// Shared hash-chain matcher. findMatch returns a REUSED result object (no
// per-position allocation: the DP calls it ~16M times): res.len / res.dist
// plus res.segL/res.segD (res.segN pairs), meaning the smallest distance of a
// match of each newly reached length. Segments keep the match search's
// distance options without an O(len) fill. The caller passes the position's
// hash (computed once) to both findMatch and insert.
function makeMatcher(data, chainLimit, goodLen, cutShift = 2) {
  const n = data.length;
  const head = new Int32Array(131072).fill(-1);
  const prev = new Int32Array(n);
  const hashAt = (p) => (Math.imul(((data[p] << 16) | (data[p + 1] << 8) | data[p + 2]), 2654435761) >>> 15) & 131071;
  const wordAt = (p) => (data[p] | (data[p + 1] << 8) | (data[p + 2] << 16) | (data[p + 3] << 24));
  const segL = new Int32Array(300);
  const segD = new Int32Array(300);
  const res = { len: 0, dist: 0, segN: 0, segL, segD };
  const insert = (p, h) => {
    if (p + 2 >= n) return;
    prev[p] = head[h];
    head[h] = p;
  };
  const findMatch = (i, maxLen, h) => {
    let bestLen = 2, bestDist = 0;
    let segN = 0;
    res.len = 0; res.dist = 0; res.segN = 0;
    if (i + 2 >= n) return res;
    const maxL = Math.min(maxLen, n - i);
    let chain = chainLimit;
    // Run fast path (PNG_RUNFAST >= 0): when the byte repeats the previous
    // one, the distance-1 match is (near-)optimal — any farther candidate
    // can only win by matching past the run's end, at a larger distance
    // cost. A run >= RUN_LEN skips (RUNFAST=0) or caps (RUNFAST>0) the
    // chain walk, which otherwise re-extends the same run hundreds of times.
    if (RUNFAST >= 0 && i > 0 && data[i] === data[i - 1]) {
      let l = 0;
      while (l + 4 <= maxL && wordAt(i - 1 + l) === wordAt(i + l)) l += 4;
      while (l < maxL && data[i - 1 + l] === data[i + l]) l++;
      if (l >= RUN_LEN) {
        segL[0] = l; segD[0] = 1; segN = 1;
        bestLen = l; bestDist = 1;
        if (RUNFAST === 0) {
          res.len = l; res.dist = 1; res.segN = 1;
          return res;
        }
        chain = RUNFAST;
      }
    }
    let j = head[h];
    const limit = i - 32768;
    let steps = 0;
    while (j > limit && j >= 0 && steps < chain) {
      steps++;
      const jb = j + bestLen;
      if (jb < n && i + bestLen < n && data[jb] === data[i + bestLen]) {
        let l = 0;
        while (l + 4 <= maxL && wordAt(j + l) === wordAt(i + l)) l += 4;
        while (l < maxL && data[j + l] === data[i + l]) l++;
        if (l > bestLen) {
          // Candidates are visited nearest-first, so this (nearest so far)
          // distance is the smallest achieving each newly reached length.
          segL[segN] = l; segD[segN] = i - j; segN++;
          bestLen = l; bestDist = i - j;
          if (l >= maxL) break;
          if (l >= goodLen) chain = Math.min(chain, chainLimit >> cutShift);
          if (l >= CUT2_LEN) chain = Math.min(chain, chainLimit >> CUT2_SHIFT);
        }
      }
      j = prev[j];
    }
    res.len = bestLen >= 3 ? bestLen : 0;
    res.dist = bestDist;
    res.segN = segN;
    return res;
  };
  return { insert, findMatch, hashAt };
}


// ---- WASM DP: inline matcher (base64, no imports, 1100 pages = 72 MB) ----
// Memory layout (bytes): data 0, head 4194304, prev 4718592, cost 19467072,
// choice 48964040, choiceDist 56338282, litCost 63712528, lenCost 63714576,
// distCost 63716648, segL 63978800, segD 63980000, lenBase 63981200.
// Max data 3,687,120 bytes (1280x720 RGBA + row bytes). The module's dp()
// runs the whole optimal parse and writes choice/choiceDist arrays; the
// token reconstruction below is the same walk tokenizeDPJS does. If
// WebAssembly is unavailable for any reason, tokenizeDP falls back to
// the v3 JS implementation (same result, slower).
const WASM_B64 = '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';
const WASM_OFF = Object.freeze({ litCost: 63712528, lenCost: 63714576, distCost: 63716648, choice: 48964040, choiceDist: 56338282 });
let wasmInst = null;
function wasmDPInit() {
  if (wasmInst !== null) return wasmInst;
  wasmInst = new WebAssembly.Instance(new WebAssembly.Module(Buffer.from(WASM_B64, 'base64')), {});
  return wasmInst;
}
function tokenizeDPWasm(data, litCost, lenCost, distCost, chainLimit, goodLen, cutShift = 2) {
  const inst = wasmDPInit();
  const mem = inst.exports.mem;
  const n = data.length;
  new Uint8Array(mem.buffer, 0, n).set(data);
  new Float64Array(mem.buffer, WASM_OFF.litCost, 256).set(litCost);
  new Float64Array(mem.buffer, WASM_OFF.lenCost, 259).set(lenCost);
  new Float64Array(mem.buffer, WASM_OFF.distCost, 32769).set(distCost);
  inst.exports.dp(n, chainLimit, goodLen, cutShift, CUT2_LEN, CUT2_SHIFT);
  const choice = new Uint16Array(mem.buffer, WASM_OFF.choice, n + 1);
  const choiceDist = new Uint16Array(mem.buffer, WASM_OFF.choiceDist, n + 1);
  const sym = [];
  const dist = [];
  const pos = [];
  let i = n;
  while (i > 0) {
    const L = choice[i];
    if (L === 0) { sym.push(data[i - 1]); dist.push(0); pos.push(i - 1); i--; }
    else { sym.push(LEN_SYM[L]); dist.push(choiceDist[i]); pos.push(i - L); i -= L; }
  }
  sym.reverse(); dist.reverse(); pos.reverse();
  return { sym: Uint16Array.from(sym), dist: Uint16Array.from(dist), pos: Int32Array.from(pos), ntok: sym.length };
}

// ---- DP optimal parsing: min-cost path over positions ----
function tokenizeDP(data, litCost, lenCost, distCost, chainLimit, goodLen, cutShift = 2) {
  try {
    return tokenizeDPWasm(data, litCost, lenCost, distCost, chainLimit, goodLen, cutShift);
  } catch (e) {
    if (TIMING) console.error('[wasm-fallback]', String(e && e.message ? e.message : e));
    return tokenizeDPJS(data, litCost, lenCost, distCost, chainLimit, goodLen, cutShift);
  }
}
function tokenizeDPJS(data, litCost, lenCost, distCost, chainLimit, goodLen, cutShift = 2) {
  const n = data.length;
  const { insert, findMatch, hashAt } = makeMatcher(data, chainLimit, goodLen, cutShift);
  const cost = new Float64Array(n + 1).fill(Infinity);
  const choice = new Uint16Array(n + 1); // 0 = literal, else match length
  const choiceDist = new Uint16Array(n + 1);
  cost[0] = 0;
  for (let i = 0; i < n; i++) {
    const ci = cost[i];
    const lc = ci + litCost[data[i]];
    if (lc < cost[i + 1]) { cost[i + 1] = lc; choice[i + 1] = 0; }
    const h = hashAt(i);
    const m = findMatch(i, 258, h);
    if (m.len >= 3) {
      // For each (length-symbol, distance) pair only the largest length
      // matters: a shorter length with the same symbol and distance costs
      // the same match bits but lands earlier, so it is dominated. (The
      // old symbol-only dedup dropped the closer-distance option inside a
      // symbol's range entirely; keep every distinct pair.)
      const segN = m.segN, segL = m.segL, segD = m.segD;
      for (let k = segN - 1; k >= 0; k--) {
        const hi = segL[k], d = segD[k];
        const lo = k === 0 ? 3 : segL[k - 1] + 1;
        const dc = distCost[d];
        for (let s = 28; s >= 0; s--) {
          const sLo = LEN_BASE[s], sHi = s === 28 ? 258 : LEN_BASE[s + 1] - 1;
          if (sHi < lo || sLo > hi) continue;
          const L = Math.min(hi, sHi);
          if (L < lo) continue;
          const c = ci + lenCost[L] + dc;
          if (c < cost[i + L]) { cost[i + L] = c; choice[i + L] = L; choiceDist[i + L] = d; }
        }
      }
    }
    insert(i, h);
  }
  // reconstruct backwards
  const sym = [];
  const dist = [];
  const pos = [];
  let i = n;
  while (i > 0) {
    const L = choice[i];
    if (L === 0) { sym.push(data[i - 1]); dist.push(0); pos.push(i - 1); i--; }
    else { sym.push(LEN_SYM[L]); dist.push(choiceDist[i]); pos.push(i - L); i -= L; }
  }
  sym.reverse(); dist.reverse(); pos.reverse();
  return { sym: Uint16Array.from(sym), dist: Uint16Array.from(dist), pos: Int32Array.from(pos), ntok: sym.length };
}

// ---- LZ77 tokenization (lazy, savings-based) ----
function tokenize(data, litCost, lenCost, distCost, chainLimit, goodLen, avgLit, cutShift = 2) {
  const n = data.length;
  const sym = new Uint16Array(n + 16);
  const dist = new Uint16Array(n + 16);
  const pos = new Int32Array(n + 16);
  let ntok = 0;
  // Best (len, dist) at this position by bits saved vs emitting literals.
  // Candidate loop inlined (no closure alloc per position).
  const bestBySavings = (m) => {
    if (m.len < 3) return { len: 0, dist: 0, savings: 0 };
    let best = { len: 0, dist: 0, savings: -Infinity };
    const segN = m.segN, segL = m.segL, segD = m.segD;
    for (let k = segN - 1; k >= 0; k--) {
      const hi = segL[k], d = segD[k];
      const lo = k === 0 ? 3 : segL[k - 1] + 1;
      const dc = distCost[d];
      for (let s = 28; s >= 0; s--) {
        const sLo = LEN_BASE[s], sHi = s === 28 ? 258 : LEN_BASE[s + 1] - 1;
        if (sHi < lo || sLo > hi) continue;
        const L = Math.min(hi, sHi);
        if (L < lo) continue;
        const save = L * avgLit - (lenCost[L] + dc);
        if (save > best.savings) best = { len: L, dist: d, savings: save };
      }
    }
    return best;
  };
  const { insert, findMatch, hashAt } = makeMatcher(data, chainLimit, goodLen, cutShift);
  let i = 0;
  let pending = null; // resolved best match for current i: {pos, len, dist, savings}
  while (i < n) {
    let m1;
    if (pending && pending.pos === i) { m1 = pending; pending = null; }
    else m1 = bestBySavings(findMatch(i, 258, hashAt(i)));
    if (m1.len < 3 || m1.savings <= 0) {
      sym[ntok] = data[i]; dist[ntok] = 0; pos[ntok] = i; ntok++;
      insert(i, hashAt(i));
      i++;
      continue;
    }
    if (m1.len >= goodLen) {
      sym[ntok] = LEN_SYM[m1.len]; dist[ntok] = m1.dist; pos[ntok] = i; ntok++;
      for (let k = 0; k < m1.len; k++) insert(i + k, hashAt(i + k));
      i += m1.len;
      continue;
    }
    // Lazy: delay only for a strictly better-saving match at i+1.
    insert(i, hashAt(i));
    const m2 = i + 1 < n ? bestBySavings(findMatch(i + 1, 258, hashAt(i + 1))) : { len: 0, dist: 0, savings: 0 };
    if (m2.len >= 3 && m2.savings > m1.savings) {
      sym[ntok] = data[i]; dist[ntok] = 0; pos[ntok] = i; ntok++;
      pending = { pos: i + 1, len: m2.len, dist: m2.dist, savings: m2.savings };
      i++;
    } else {
      sym[ntok] = LEN_SYM[m1.len]; dist[ntok] = m1.dist; pos[ntok] = i; ntok++;
      for (let k = 1; k < m1.len; k++) insert(i + k, hashAt(i + k)); // i already inserted above
      i += m1.len;
    }
  }
  return { sym: sym.subarray(0, ntok), dist: dist.subarray(0, ntok), pos: pos.subarray(0, ntok), ntok };
}

// ---- bit writer ----
class BitWriter {
  constructor(cap) {
    this.buf = new Uint8Array(Math.max(1024, cap));
    this.p = 0;
    this.bitBuf = 0;
    this.bitCnt = 0;
  }
  ensure(n) {
    if (this.p + n + 8 > this.buf.length) {
      const nb = new Uint8Array(Math.max(this.buf.length * 2, this.p + n + 1024));
      nb.set(this.buf.subarray(0, this.p));
      this.buf = nb;
    }
  }
  bits(code, len) {
    this.bitBuf += code * (2 ** this.bitCnt);
    this.bitCnt += len;
    while (this.bitCnt >= 8) {
      this.ensure(1);
      this.buf[this.p++] = this.bitBuf % 256;
      this.bitBuf = Math.floor(this.bitBuf / 256);
      this.bitCnt -= 8;
    }
  }
  align() {
    if (this.bitCnt > 0) {
      this.ensure(1);
      this.buf[this.p++] = this.bitBuf & 0xff;
      this.bitBuf = 0; this.bitCnt = 0;
    }
  }
  bytes() { return this.buf.subarray(0, this.p); }
}

// ---- encode one block of tokens ----
const CL_ORDER = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15];

function encodeBlock(w, toks, t0, t1, isFinal, litLen, distLen, forceFixed = false) {
  // decide fixed vs dynamic by estimated size
  let fixedBits = 3;
  for (let t = t0; t < t1; t++) {
    const s = toks.sym[t];
    if (s < 256) fixedBits += FIXED_LITLEN[s];
    else fixedBits += FIXED_LITLEN[s] + LEN_EXT[s - 257] + 5 + DIST_EXT[DIST_SYM[toks.dist[t]]];
  }
  fixedBits += 7; // end of block
  // dynamic: need header size; compute from lengths
  // trim litlen/dist arrays
  let hlit = 257, hdist = 1;
  for (let i = 286; i >= 257; i--) if (litLen[i] > 0) { hlit = i + 1; break; }
  for (let i = 29; i >= 0; i--) if (distLen[i] > 0) { hdist = i + 1; break; }
  // RLE of combined lengths
  const seq = [];
  const pushRun = (v, count) => {
    if (v === 0) {
      while (count >= 11) { const c = Math.min(count, 138); seq.push([18, c - 11]); count -= c; }
      if (count >= 3) { seq.push([17, count - 3]); count = 0; }
      while (count-- > 0) seq.push([0, 0]);
    } else {
      seq.push([v, 0]);
      count--;
      while (count >= 3) { const c = Math.min(count, 6); seq.push([16, c - 3]); count -= c; }
      while (count-- > 0) seq.push([v, 0]);
    }
  };
  let runVal = -1, runCnt = 0;
  const allLen = new Uint8Array(hlit + hdist);
  for (let i = 0; i < hlit; i++) allLen[i] = litLen[i];
  for (let i = 0; i < hdist; i++) allLen[hlit + i] = distLen[i];
  for (let i = 0; i < allLen.length; i++) {
    if (allLen[i] === runVal) runCnt++;
    else { if (runCnt > 0) pushRun(runVal, runCnt); runVal = allLen[i]; runCnt = 1; }
  }
  if (runCnt > 0) pushRun(runVal, runCnt);
  const clFreq = new Uint32Array(19);
  for (const [s] of seq) clFreq[s]++;
  const clLen = buildLengths(clFreq, 7);
  let hclen = 4;
  for (let i = 18; i >= 4; i--) if (clLen[CL_ORDER[i]] > 0) { hclen = i + 1; break; }
  let hdrBits = 5 + 5 + 4 + 3 * hclen;
  const clCode = canonCodes(clLen);
  for (const [s, extra] of seq) {
    hdrBits += clLen[s];
    if (s === 16) hdrBits += 2;
    else if (s === 17) hdrBits += 3;
    else if (s === 18) hdrBits += 7;
  }
  let dynBits = 3 + hdrBits;
  for (let t = t0; t < t1; t++) {
    const s = toks.sym[t];
    if (s < 256) dynBits += litLen[s];
    else dynBits += litLen[s] + LEN_EXT[s - 257] + distLen[DIST_SYM[toks.dist[t]]] + DIST_EXT[DIST_SYM[toks.dist[t]]];
  }
  dynBits += litLen[256];

  if (forceFixed || fixedBits <= dynBits) {
    const codes = canonCodes(FIXED_LITLEN);
    const distCodes = canonCodes(new Uint8Array(30).fill(5));
    w.bits(isFinal ? 1 : 0, 1);
    w.bits(1, 2); // BTYPE fixed
    for (let t = t0; t < t1; t++) emitToken(w, toks, t, codes, FIXED_LITLEN, distCodes, new Uint8Array(30).fill(5));
    w.bits(revBits(codes[256], FIXED_LITLEN[256]), FIXED_LITLEN[256]);
    return;
  }
  const litCode = canonCodes(litLen);
  const distCode = canonCodes(distLen);
  w.bits(isFinal ? 1 : 0, 1);
  w.bits(2, 2); // BTYPE dynamic
  w.bits(hlit - 257, 5);
  w.bits(hdist - 1, 5);
  w.bits(hclen - 4, 4);
  for (let i = 0; i < hclen; i++) w.bits(clLen[CL_ORDER[i]], 3);
  for (const [s, extra] of seq) {
    w.bits(revBits(clCode[s], clLen[s]), clLen[s]);
    if (s === 16) w.bits(extra, 2);
    else if (s === 17) w.bits(extra, 3);
    else if (s === 18) w.bits(extra, 7);
  }
  for (let t = t0; t < t1; t++) emitToken(w, toks, t, litCode, litLen, distCode, distLen);
  w.bits(revBits(litCode[256], litLen[256]), litLen[256]);
}

function emitToken(w, toks, t, litCode, litLen, distCode, distLen) {
  const s = toks.sym[t];
  if (s < 256) {
    w.bits(revBits(litCode[s], litLen[s]), litLen[s]);
    return;
  }
  const l = toks.lenOf[t];
  w.bits(revBits(litCode[s], litLen[s]), litLen[s]);
  const ext = LEN_EXT[s - 257];
  if (ext) w.bits(l - LEN_BASE[s - 257], ext);
  const d = toks.dist[t];
  const ds = DIST_SYM[d];
  w.bits(revBits(distCode[ds], distLen[ds]), distLen[ds]);
  const dext = DIST_EXT[ds];
  if (dext) w.bits(d - DIST_BASE[ds], dext);
}

function mkCosts(ll, dl) {
  const litCost = new Float64Array(256);
  for (let i = 0; i < 256; i++) litCost[i] = ll[i];
  const lenCost = new Float64Array(259);
  for (let l = 3; l <= 258; l++) lenCost[l] = ll[LEN_SYM[l]] + LEN_EXT[LEN_SYM[l] - 257];
  const distCost = new Float64Array(32769);
  for (let d = 1; d <= 32768; d++) distCost[d] = dl[DIST_SYM[d]] + DIST_EXT[DIST_SYM[d]];
  return { litCost, lenCost, distCost };
}
function fixedCosts() {
  return mkCosts(FIXED_LITLEN, new Uint8Array(30).fill(5));
}
function costsFromTokens(toks) {
  const lf = new Uint32Array(288), df = new Uint32Array(30);
  for (let t = 0; t < toks.ntok; t++) {
    lf[toks.sym[t]]++;
    if (toks.sym[t] >= 257) df[DIST_SYM[toks.dist[t]]]++;
  }
  lf[256]++;
  const ll = buildLengths(lf, 15);
  let dl = buildLengths(df, 15);
  if (dl.every((v) => v === 0)) { dl = new Uint8Array(30); dl[0] = 1; }
  return mkCosts(ll, dl);
}
function attachLenOf(data, toks) {
  const lenOf = new Uint16Array(toks.ntok);
  for (let t = 0; t < toks.ntok; t++) {
    if (toks.sym[t] >= 257) {
      const end = t + 1 < toks.ntok ? toks.pos[t + 1] : data.length;
      lenOf[t] = end - toks.pos[t];
    }
  }
  toks.lenOf = lenOf;
  return toks;
}
function encodeTokens(data, toks, blockBytes) {
  const bounds = [0];
  let start = 0;
  for (let t = 0; t < toks.ntok; t++) {
    if (toks.pos[t] - toks.pos[start] >= blockBytes && t > start) { bounds.push(t); start = t; }
  }
  bounds.push(toks.ntok);
  const w = new BitWriter(data.length);
  for (let b = 0; b < bounds.length - 1; b++) {
    const t0 = bounds[b], t1 = bounds[b + 1];
    const isFinal = b === bounds.length - 2;
    const lf = new Uint32Array(288), df = new Uint32Array(30);
    for (let t = t0; t < t1; t++) {
      lf[toks.sym[t]]++;
      if (toks.sym[t] >= 257) df[DIST_SYM[toks.dist[t]]]++;
    }
    lf[256]++;
    const litLen = buildLengths(lf, 15);
    let distLen = buildLengths(df, 15);
    if (distLen.every((v) => v === 0)) { distLen = new Uint8Array(30); distLen[0] = 1; }
    encodeBlock(w, toks, t0, t1, isFinal, litLen, distLen, false);
  }
  w.align();
  const body = w.bytes();
  const out = new Uint8Array(body.length + 6);
  out[0] = 0x78; out[1] = 0xda;
  out.set(body, 2);
  const a = adler32(data);
  out[out.length - 4] = (a >>> 24) & 0xff;
  out[out.length - 3] = (a >>> 16) & 0xff;
  out[out.length - 2] = (a >>> 8) & 0xff;
  out[out.length - 1] = a & 0xff;
  return out;
}
// ---------------------------------------------------------------- driver
const MAX_PNG = 4194304;
const BLOCKS = [65536, 262144, 1048576];

// v4 final parameters (measured on the practice set with the kit's official
// scorer; see README for the sweep table). One cheap lazy pass learns the
// dynamic-Huffman cost model, then a single DP optimal parse writes the
// stream — the parse itself now runs in the inline-WASM matcher (same
// tokens as v3's JS DP, verified bit-identical on all 8 instances, but
// ~3x faster: parse ~10 s instead of ~31 s single-CPU). Lazy chain 64
// (not 256): the shallower lazy parse's tokens match what the DP can
// achieve more closely, worth +1,178 pts over v2. DP chain 768, good
// length 32, chain cut >>2. Deeper chains, chain cuts, per-instance chain
// caps and the run fast-path were all swept and rejected: each traded
// points for no measurable time saving. The stream is encoded at three
// block sizes and the smallest wins. No env overrides anywhere: the
// grader's environment must not change the program's behaviour.
const CHAIN_LAZY = 64;
const CHAIN_DP = 768;
const GOOD_LEN = 32;
const CUT_SHIFT = 2;
const MODE = 'dp';
const RUNFAST = -1; // off: measured no faster, cost ~500 pts
// Second-tier chain cut: once a match of >= 64 is found, the remaining
// chain is capped at 768>>5 = 24 candidates. A 64+ match is already near
// optimal for the DP; the farther candidates almost never improve it, but
// walking them costs ~1.4B steps a set. Measured: -8 s CPU for -3,014 pts
// vs no second cut (735,355 -> 732,341) — the cut is what makes the entry
// finish comfortably inside the grader's wall (v2 at ~45 s timed out).
const CUT2_LEN = 64;
const CUT2_SHIFT = 5;
const RUN_LEN = 32;
// Brute-force filter choice, strided: the per-row deflate trials are
// scored only on every BRUTE_STRIDE-th row and the other rows reuse the
// last scored filter. Screenshot rows repeat heavily (text lines, flat
// bands), so neighbouring rows almost always want the same filter; the
// stride cuts the screen's 3,600 deflateSync calls per instance to
// 3,600/BRUTE_STRIDE. Measured on the practice set (official scorer):
// stride 2 saved ~1.6 s but cost 2,221 pts (i003 +556 B, i004 +2,376 B),
// so v4 ships stride 1 — identical to v3's screen.
const BRUTE_STRIDE = 1;
const BLOCKS_ENV = BLOCKS;
// Per-instance chain allocation (PNG_ALLOC=1): the screen winner's zlib
// bytes estimate scale_bytes, and points-per-byte ~ 666.7/scale, so DP
// effort is worth far more on small-scale instances. Chain sensitivity
// measured on the practice set (chain 128 -> 768 per-instance points):
// i006 (185k) +3.9, i003 (108k) +4.3, i004 (110k) +9.3, i007 (64k) +15.3,
// i002 (55k) +27.3, i008 (27k) +12.9, i001 (13k) +6.3, i005 (19k) +34.2.
// Small-scale instances keep the full chain; large ones are capped.
const ALLOC = false; // swept and rejected: caps saved no time, cost 1,357 pts
function chainFor(scaleEst, base) {
  if (!ALLOC) return base;
  if (scaleEst < 60000) return base;
  if (scaleEst < 115000) return Math.min(base, 384);
  return Math.min(base, 128);
}
function deflateV2(data, scaleEst = 0) {
  const s0 = Date.now();
  let costs = fixedCosts();
  let t0 = tokenize(data, costs.litCost, costs.lenCost, costs.distCost, CHAIN_LAZY, GOOD_LEN, 8, CUT_SHIFT);
  const s1 = Date.now();
  costs = costsFromTokens(t0);
  let toks;
  if (MODE === 'lazy') {
    toks = t0;
  } else if (MODE === 'lazy2' || MODE === 'lazy2dp') {
    const t1 = tokenize(data, costs.litCost, costs.lenCost, costs.distCost, CHAIN_LAZY, GOOD_LEN, 8, CUT_SHIFT);
    const c1 = costsFromTokens(t1);
    if (MODE === 'lazy2') toks = t1;
    else { toks = tokenizeDP(data, c1.litCost, c1.lenCost, c1.distCost, chainFor(scaleEst, CHAIN_DP), GOOD_LEN, CUT_SHIFT); costs = c1; }
  } else {
    toks = tokenizeDP(data, costs.litCost, costs.lenCost, costs.distCost, chainFor(scaleEst, CHAIN_DP), GOOD_LEN, CUT_SHIFT);
  }
  const s2 = Date.now();
  attachLenOf(data, toks);
  let best = null;
  for (const bb of BLOCKS_ENV) {
    const out = encodeTokens(data, toks, bb);
    if (best === null || out.length < best.length) best = out;
  }
  const s3 = Date.now();
  tlog('  deflateV2 mode=' + MODE + ' chain=' + chainFor(scaleEst, CHAIN_DP) + ' scaleEst=' + scaleEst + ': lazy ' + (s1 - s0) + 'ms parse ' + (s2 - s1) + 'ms encode' + BLOCKS_ENV.length + 'x ' + (s3 - s2) + 'ms total ' + (s3 - s0) + 'ms bytes=' + best.length);
  return best;
}

function encodeInstance(inputBytes) {
  const e0 = Date.now();
  const image = decodePng(new Uint8Array(inputBytes));
  const e1 = Date.now();
  const best = screen(image.rgba, image.width, image.height);
  const e2 = Date.now();
  tlog('instance: decode ' + (e1 - e0) + 'ms screen ' + (e2 - e1) + 'ms form=' + best.form.colourType + ' choice=' + best.choice + ' bytes=' + best.bytes);
  const data = best.data;
  let idat = deflateV2(data, best.bytes);
  // Safety net: never do worse than the screen's own zlib level-6 stream.
  if (idat.length > best.zlib.length) {
    const l9 = deflateSync(data, { level: 9, memLevel: 9 });
    idat = l9.length < idat.length ? new Uint8Array(l9.buffer, l9.byteOffset, l9.length) : idat;
    if (idat.length > best.zlib.length) idat = best.zlib;
  }
  let png = pngOfForm(image.width, image.height, best.form, idat);
  if (png.length > MAX_PNG) png = new Uint8Array(inputBytes); // stored input: always valid
  return png;
}

const CPU0 = process.cpuUsage();
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(I).sort()) {
  const inputBytes = readFileSync(join(I, id, 'image.png'));
  const png = encodeInstance(inputBytes);
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'image.png'), png);
}
if (TIMING) {
  const cpu = process.cpuUsage(CPU0);
  console.error('[cpu] user_ms=' + Math.round(cpu.user / 1000) + ' sys_ms=' + Math.round(cpu.system / 1000) + ' total_ms=' + Math.round((cpu.user + cpu.system) / 1000));
}
