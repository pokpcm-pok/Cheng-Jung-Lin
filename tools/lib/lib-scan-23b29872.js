/* ===== PDF 掃描核心（在 Web Worker 內執行）=====
   直接讀內容串流，保留 CMYK、專色、疊印等原始設定；
   另把每頁改寫成「CMY 版」「K 版」與各專色版，交給 PDF.js 描繪，得到真正的分色畫面 */
const { PDFDocument, PDFName, PDFDict, PDFArray, PDFNumber, PDFRawStream, PDFStream, PDFRef, PDFString, PDFHexString, PDFBool, decodePDFRawStream } = PDFLib;
const N = s => PDFName.of(s), isN = o => o instanceof PDFName, nm = o => isN(o) ? o.decodeText() : '', num = (o, d = 0) => o instanceof PDFNumber ? o.asNumber() : d;
const mul = (a, b) => [a[0] * b[0] + a[1] * b[2], a[0] * b[1] + a[1] * b[3], a[2] * b[0] + a[3] * b[2], a[2] * b[1] + a[3] * b[3], a[4] * b[0] + a[5] * b[2] + b[4], a[4] * b[1] + a[5] * b[3] + b[5]];
const pt = (m, x, y) => [m[0] * x + m[2] * y + m[4], m[1] * x + m[3] * y + m[5]], det = m => Math.sqrt(Math.abs(m[0] * m[3] - m[1] * m[2]));
const box4 = (m, x0, y0, x1, y1) => { const p = [pt(m, x0, y0), pt(m, x1, y0), pt(m, x0, y1), pt(m, x1, y1)], X = p.map(q => q[0]), Y = p.map(q => q[1]); return [Math.min(...X), Math.min(...Y), Math.max(...X), Math.max(...Y)]; };
const cut = (a, b) => !b ? a : [Math.max(a[0], b[0]), Math.max(a[1], b[1]), Math.min(a[2], b[2]), Math.min(a[3], b[3])], empty = b => !(b[2] >= b[0] && b[3] >= b[1]);
const clamp = v => v < 0 ? 0 : v > 1 ? 1 : v;
const latin = s => Uint8Array.from(s, c => c.charCodeAt(0) & 255);
const join = a => { const p = a.map(x => typeof x === 'string' ? latin(x) : x), n = p.reduce((s, x) => s + x.length, 0), o = new Uint8Array(n); let i = 0; for (const x of p) { o.set(x, i); i += x.length; } return o; };

/* ---------- 內容串流斷詞 ---------- */
const WS = new Uint8Array(256), DL = new Uint8Array(256); for (const c of [0, 9, 10, 12, 13, 32]) WS[c] = 1; for (const c of '()<>[]{}/%') DL[c.charCodeAt(0)] = 1;
function lex(b, on) {
  let i = 0, st = [], from = 0; const n = b.length;
  const skip = () => { for (; i < n;) { if (WS[b[i]]) i++; else if (b[i] === 37) { while (i < n && b[i] !== 10 && b[i] !== 13) i++; } else break; } };
  function val() {
    skip(); if (i >= n) return undefined; const c = b[i];
    if (c === 47) { let s = '', j = ++i; while (i < n && !WS[b[i]] && !DL[b[i]]) { if (b[i] === 35) { s += String.fromCharCode(parseInt(String.fromCharCode(b[i + 1], b[i + 2]), 16)); i += 3; } else s += String.fromCharCode(b[i++]); } try { s = decodeURIComponent(escape(s)); } catch (e) {} return { n: s, raw: String.fromCharCode(...b.subarray(j, i)) }; }
    if (c === 40) { i++; const o = []; let d = 1; while (i < n) { let q = b[i++]; if (q === 92) { q = b[i++]; if (q === 110) o.push(10); else if (q === 114) o.push(13); else if (q === 116) o.push(9); else if (q === 98) o.push(8); else if (q === 102) o.push(12); else if (q >= 48 && q <= 55) { let v = q - 48; for (let k = 0; k < 2 && b[i] >= 48 && b[i] <= 55; k++) v = v * 8 + b[i++] - 48; o.push(v & 255); } else if (q === 13) { if (b[i] === 10) i++; } else if (q !== 10) o.push(q); } else if (q === 40) { d++; o.push(q); } else if (q === 41) { if (!--d) break; o.push(q); } else o.push(q); } return { s: Uint8Array.from(o) }; }
    if (c === 60 && b[i + 1] !== 60) { i++; let h = ''; while (i < n && b[i] !== 62) { if (!WS[b[i]]) h += String.fromCharCode(b[i]); i++; } i++; if (h.length & 1) h += '0'; const o = new Uint8Array(h.length / 2); for (let k = 0; k < o.length; k++) o[k] = parseInt(h.substr(k * 2, 2), 16); return { s: o }; }
    if (c === 60) { i += 2; const d = {}; for (;;) { skip(); if (i >= n) break; if (b[i] === 62) { i += 2; break; } const k = val(), v = val(); if (k && k.n !== undefined) d[k.n] = v; else if (!k) break; } return { d }; }
    if (c === 91) { i++; const a = []; for (;;) { skip(); if (i >= n) break; if (b[i] === 93) { i++; break; } a.push(val()); } return a; }
    if (c === 62 || c === 93 || c === 41 || c === 123 || c === 125) { i++; return null; }
    const j = i; while (i < n && !WS[b[i]] && !DL[b[i]]) i++; const w = String.fromCharCode(...b.subarray(j, i));
    if ((c >= 48 && c <= 57) || c === 45 || c === 46 || c === 43) { const v = parseFloat(w.replace(/^-+/, '-')); return isNaN(v) ? 0 : v; }
    if (w === 'true') return true; if (w === 'false') return false; if (w === 'null') return null; return { op: w };
  }
  for (;;) {
    skip(); if (i >= n) break; if (!st.length) from = i; const v = val(); if (v === undefined) break;
    if (v && v.op !== undefined) {
      if (v.op === 'BI') {
        const d = {}; for (;;) { const k = val(); if (!k || k.op) break; d[k.n] = val(); } i++; const s = i, g = (a, c) => d[a] !== undefined ? d[a] : d[c]; let e = i;
        if (!g('F', 'Filter')) { const cs = g('CS', 'ColorSpace'), c = { G: 1, DeviceGray: 1, RGB: 3, DeviceRGB: 3, CMYK: 4, DeviceCMYK: 4 }[cs && cs.n] || 1; e = s + Math.ceil(g('W', 'Width') * c * (g('IM', 'ImageMask') ? 1 : g('BPC', 'BitsPerComponent') || 8) / 8) * g('H', 'Height'); }
        for (i = e; i < n; i++) if (b[i] === 69 && b[i + 1] === 73 && WS[b[i - 1]] && (i + 2 >= n || WS[b[i + 2]])) break; i += 2; on('BI', [d], from, i);
      } else on(v.op, st, from, i);
      st = [];
    } else { st.push(v); if (st.length > 400) st.shift(); }
  }
}

/* ---------- PDF 函數 ---------- */
function makeFn(o, L) {
  o = L(o); if (o instanceof PDFArray) { const f = o.asArray().map(x => makeFn(x, L)); return a => f.map(g => g(a)[0]); }
  const d = o.dict || o, A = k => { const a = L(d.get(N(k))); return a ? a.asArray().map(x => num(L(x))) : null; }, dom = A('Domain') || [0, 1], rng = A('Range'), ty = num(L(d.get(N('FunctionType'))));
  const lim = r => rng ? r.slice(0, rng.length / 2).map((v, i) => Math.min(rng[2 * i + 1], Math.max(rng[2 * i], v))) : r, inn = a => a.map((v, i) => Math.min(dom[2 * i + 1], Math.max(dom[2 * i], v)));
  if (ty === 2) { const c0 = A('C0') || [0], c1 = A('C1') || [1], e = num(L(d.get(N('N'))), 1); return a => { const x = Math.pow(inn(a)[0], e); return lim(c0.map((v, i) => v + x * (c1[i] - v))); }; }
  if (ty === 3) { const f = L(d.get(N('Functions'))).asArray().map(x => makeFn(x, L)), bd = A('Bounds'), en = A('Encode'); return a => { const x = inn(a)[0]; let k = 0; while (k < bd.length && x >= bd[k]) k++; const lo = k ? bd[k - 1] : dom[0], hi = k < bd.length ? bd[k] : dom[1]; return lim(f[k]([hi === lo ? en[2 * k] : en[2 * k] + (x - lo) / (hi - lo) * (en[2 * k + 1] - en[2 * k])])); }; }
  if (ty === 0) {
    const sz = A('Size'), bp = num(L(d.get(N('BitsPerSample'))), 8), n = rng.length / 2, en = A('Encode') || sz.flatMap(s => [0, s - 1]), de = A('Decode') || rng, by = decodePDFRawStream(o).decode(), mx = 2 ** bp - 1;
    const at = i => { let v = 0; for (let k = 0, p = i * bp; k < bp; k += 8) { if (bp >= 8) v = v * 256 + (by[(p + k) >> 3] || 0); else v = ((by[p >> 3] || 0) >> (8 - bp - (p & 7))) & mx; } return v; };
    return a => { const e = inn(a).map((x, i) => Math.min(sz[i] - 1, Math.max(0, en[2 * i] + (x - dom[2 * i]) / ((dom[2 * i + 1] - dom[2 * i]) || 1) * (en[2 * i + 1] - en[2 * i])))), out = new Array(n).fill(0); for (let c = 0; c < 1 << sz.length; c++) { let w = 1, ix = 0, st = 1; for (let i = 0; i < sz.length; i++) { const f = Math.floor(e[i]), hi = c >> i & 1; w *= hi ? e[i] - f : 1 - (e[i] - f); ix += Math.min(sz[i] - 1, f + hi) * st; st *= sz[i]; } if (w) for (let j = 0; j < n; j++) out[j] += w * at(ix * n + j); } return lim(out.map((v, j) => de[2 * j] + v / mx * (de[2 * j + 1] - de[2 * j]))); };
  }
  if (ty === 4) {
    const src = String.fromCharCode(...decodePDFRawStream(o).decode()).match(/[{}]|[^\s{}]+/g); let p = 0; const blk = () => { const a = []; for (p++; src[p] !== '}'; p++) a.push(src[p] === '{' ? blk() : isNaN(src[p]) ? src[p] : +src[p]); return a; }, prog = blk(), D = Math.PI / 180;
    const B = { add: (a, b) => a + b, sub: (a, b) => a - b, mul: (a, b) => a * b, div: (a, b) => a / b, idiv: (a, b) => Math.trunc(a / b), mod: (a, b) => a % b, exp: (a, b) => a ** b, atan: (a, b) => (Math.atan2(a, b) / D + 360) % 360, eq: (a, b) => a === b, ne: (a, b) => a !== b, gt: (a, b) => a > b, ge: (a, b) => a >= b, lt: (a, b) => a < b, le: (a, b) => a <= b, and: (a, b) => typeof a === 'boolean' ? a && b : a & b, or: (a, b) => typeof a === 'boolean' ? a || b : a | b, xor: (a, b) => typeof a === 'boolean' ? a !== b : a ^ b, bitshift: (a, b) => b > 0 ? a << b : a >> -b };
    const U = { neg: a => -a, abs: Math.abs, ceiling: Math.ceil, floor: Math.floor, round: Math.round, truncate: Math.trunc, cvi: Math.trunc, cvr: a => a, sqrt: Math.sqrt, sin: a => Math.sin(a * D), cos: a => Math.cos(a * D), ln: Math.log, log: Math.log10, not: a => typeof a === 'boolean' ? !a : ~a };
    const run = (c, s) => { for (let i = 0; i < c.length; i++) { const t = c[i]; if (typeof t === 'number') s.push(t); else if (Array.isArray(t)) { if (c[i + 1] === 'if') { if (s.pop()) run(t, s); i++; } else { run(s.pop() ? t : c[i + 1], s); i += 2; } } else if (B[t]) { const b = s.pop(), a = s.pop(); s.push(B[t](a, b)); } else if (U[t]) s.push(U[t](s.pop())); else if (t === 'true' || t === 'false') s.push(t === 'true'); else if (t === 'pop') s.pop(); else if (t === 'dup') s.push(s[s.length - 1]); else if (t === 'exch') { const b = s.pop(), a = s.pop(); s.push(b, a); } else if (t === 'copy') { const k = s.pop(); if (k) s.push(...s.slice(-k)); } else if (t === 'index') { const k = s.pop(); s.push(s[s.length - 1 - k]); } else if (t === 'roll') { let j = s.pop(); const k = s.pop(), a = s.splice(s.length - k, k); j = ((j % k) + k) % k; s.push(...a.slice(k - j), ...a.slice(0, k - j)); } } };
    return a => { const s = [...inn(a)]; run(prog, s); return lim(s.slice(-rng.length / 2)); };
  }
  return () => [0];
}

/* ---------- 色彩空間 → 墨量 {p:[C,M,Y,K], s:{專色:值}} ---------- */
const PROC = { Cyan: 0, Magenta: 1, Yellow: 2, Black: 3 };
const rgbInk = (r, g, b) => { const k = 1 - Math.max(r, g, b), d = 1 - k; return d < 1e-4 ? [0, 0, 0, 1] : [(d - r) / d, (d - g) / d, (d - b) / d, k]; };
const GRAY = { kind: 'gray', n: 1, init: [0], ink: c => ({ p: [0, 0, 0, 1 - clamp(c[0])] }) }, RGB = { kind: 'rgb', n: 3, init: [0, 0, 0], ink: c => ({ p: rgbInk(clamp(c[0]), clamp(c[1]), clamp(c[2])) }) }, CMYK = { kind: 'cmyk', n: 4, init: [0, 0, 0, 1], ink: c => ({ p: [clamp(c[0]), clamp(c[1]), clamp(c[2]), clamp(c[3])] }) }, PAT = { kind: 'pattern', n: 0, init: [], ink: () => ({ p: [0, 0, 0, 0] }) };
function resolveCS(o, res, L, depth = 0) {
  o = L(o); if (!o || depth > 6) return GRAY;
  if (isN(o)) { const k = nm(o); const d = { DeviceGray: GRAY, G: GRAY, CalGray: GRAY, DeviceRGB: RGB, RGB, CalRGB: RGB, DeviceCMYK: CMYK, CMYK, Pattern: PAT }[k]; if (d) return d; const cs = res && L(res.get(N('ColorSpace'))), v = cs && cs.get && cs.get(N(k)); return v ? resolveCS(v, null, L, depth + 1) : GRAY; }
  if (!(o instanceof PDFArray)) return GRAY; if (o.__cs) return o.__cs;
  const a = i => o.get(i), t = nm(L(a(0))); let r = GRAY;
  if (t === 'ICCBased') { const s = L(a(1)), n = num(L(s.dict.get(N('N'))), 3), A = L(s.dict.get(N('Alternate'))); r = A instanceof PDFArray && nm(L(A.get(0))) === 'Lab' ? resolveCS(A, null, L, depth + 1) : { ...(n === 4 ? CMYK : n === 1 ? GRAY : RGB), icc: true }; }
  else if (t === 'CalRGB') r = RGB; else if (t === 'DeviceRGB') r = RGB; else if (t === 'DeviceCMYK') r = CMYK;
  else if (t === 'Pattern') r = { ...PAT, base: o.size() > 1 ? resolveCS(a(1), null, L, depth + 1) : null };
  else if (t === 'Lab') { const R = L(L(a(1)).get(N('Range'))), rg = R ? R.asArray().map(x => num(x)) : [-100, 100, -100, 100]; r = { kind: 'lab', n: 3, init: [0, 0, 0], dec: [0, 100, ...rg], ink: c => { const fy = (c[0] + 16) / 116, f = t => t > 6 / 29 ? t * t * t : 3 * 36 / 841 * (t - 4 / 29), X = .9642 * f(fy + c[1] / 500), Y = f(fy), Z = .8249 * f(fy - c[2] / 200), G = v => clamp(v <= .0031308 ? 12.92 * v : 1.055 * Math.pow(v, 1 / 2.4) - .055); return { p: rgbInk(G(3.1339 * X - 1.6169 * Y - .4906 * Z), G(-.9788 * X + 1.9161 * Y + .0335 * Z), G(.0719 * X - .229 * Y + 1.4052 * Z)) }; } }; }
  else if (t === 'Indexed' || t === 'I') { const b = resolveCS(a(1), res, L, depth + 1), hi = num(L(a(2))), lk = L(a(3)), by = lk instanceof PDFRawStream ? decodePDFRawStream(lk).decode() : lk && lk.asBytes ? lk.asBytes() : new Uint8Array(0), pal = []; for (let i = 0; i <= hi; i++) { const c = []; for (let j = 0; j < b.n; j++) { const v = (by[i * b.n + j] || 0) / 255; c.push(b.dec ? b.dec[2 * j] + v * (b.dec[2 * j + 1] - b.dec[2 * j]) : v); } pal.push(b.ink(c)); } r = { kind: b.kind, n: 1, init: [0], indexed: pal, spots: b.spots, base: b, ink: c => pal[Math.max(0, Math.min(hi, Math.round(c[0])))] || { p: [0, 0, 0, 0] } }; }
  else if (t === 'Separation' || t === 'DeviceN') {
    const names = t === 'Separation' ? [nm(L(a(1)))] : L(a(1)).asArray().map(x => nm(L(x))), spots = names.filter(k => !(k in PROC) && k !== 'All' && k !== 'None'); let alt = null; if (spots.length) try { const f = makeFn(a(3), L), b = resolveCS(a(2), null, L, depth + 1); alt = {}; for (const s of spots) alt[s] = b.ink(f(names.map(k => k === s ? 1 : 0))).p; } catch (e) {}
    r = { kind: 'sep', n: names.length, init: names.map(() => 1), names, spots, alt, ink: c => { const p = [0, 0, 0, 0], s = {}; names.forEach((k, i) => { const v = clamp(c[i]); if (k in PROC) p[PROC[k]] = Math.max(p[PROC[k]], v); else if (k === 'All') { p[0] = p[1] = p[2] = p[3] = v; s.All = v; } else if (k !== 'None') s[k] = v; }); return { p, s }; } };
  }
  try { Object.defineProperty(o, '__cs', { value: r }); } catch (e) {} return r;
}

/* ---------- 影像解碼：輸出 comps 0–255，可縮小 ---------- */
const filters = (d, L) => { const f = L(d.get(N('Filter'))) || L(d.get(N('F'))); return !f ? [] : isN(f) ? [nm(f)] : f.asArray().map(x => nm(L(x))); };
function unpredict(b, P, comps, bpc, w) {
  const pr = P ? num(P.get(N('Predictor')), 1) : 1; if (pr < 2) return b; const c = num(P.get(N('Colors')), 1), bp = num(P.get(N('BitsPerComponent')), 8), col = num(P.get(N('Columns')), 1), bpp = Math.max(1, c * bp >> 3), row = Math.ceil(c * bp * col / 8);
  if (pr === 2) { if (bp === 8) for (let r = 0; r + row <= b.length; r += row) for (let i = bpp; i < row; i++) b[r + i] = b[r + i] + b[r + i - bpp] & 255; return b; }
  const h = Math.floor(b.length / (row + 1)), o = new Uint8Array(h * row); for (let y = 0; y < h; y++) { const t = b[y * (row + 1)], s = y * (row + 1) + 1, q = y * row; for (let i = 0; i < row; i++) { const x = b[s + i], l = i >= bpp ? o[q + i - bpp] : 0, u = y ? o[q - row + i] : 0; let v = x; if (t === 1) v += l; else if (t === 2) v += u; else if (t === 3) v += l + u >> 1; else if (t === 4) { const ul = y && i >= bpp ? o[q - row + i - bpp] : 0, e = l + u - ul, a = Math.abs(e - l), g = Math.abs(e - u), z = Math.abs(e - ul); v += a <= g && a <= z ? l : g <= z ? u : ul; } o[q + i] = v; } } return o;
}
function decodeImage(st, cs, L, want) {
  const d = st.dict, w = num(L(d.get(N('Width')))), h = num(L(d.get(N('Height')))), F = filters(d, L), last = F[F.length - 1]; if (w * h > 6e7) return null;
  let P = L(d.get(N('DecodeParms'))); if (P instanceof PDFArray) P = L(P.get(P.size() - 1)); if (!(P instanceof PDFDict)) P = null; const n = cs.n;
  if (last === 'DCTDecode' || last === 'DCT') {
    let by = st.contents; if (F.length > 1) { const c = PDFDict.withContext(d.context); c.set(N('Filter'), d.context.obj(F.slice(0, -1).map(x => N(x)))); by = decodePDFRawStream(PDFRawStream.of(c, st.contents)).decode(); }
    const s = want >= 8 ? 1 : want >= 4 ? 2 : want >= 2 ? 4 : 8, j = new JpegImage(); j.opts = { N: s, maxResolutionInMP: 100, tolerantDecoding: true }; JpegImage.resetMaxMemoryUsage(2 ** 31); j.parse(by); const cw = Math.ceil(j.width * s / 8), ch = Math.ceil(j.height * s / 8), k = j.components.length; if (k !== n) return null;
    const o = new Uint8Array(cw * ch * k), ad = j.adobe, pt = P ? L(P.get(N('ColorTransform'))) : null, tr = ad ? ad.transformCode : pt ? num(pt) : k === 3 && !j.rgbIds ? 1 : 0;
    j.components.forEach((c, i) => { const q = c.lines; for (let y = 0, p = i; y < ch; y++) { const r = Math.min(q.h - 1, y * c.scaleY | 0) * q.w; for (let x = 0; x < cw; x++, p += k) o[p] = q.data[r + (x * c.scaleX | 0)]; } });
    if (tr && k >= 3) { const C = v => v < 0 ? 0 : v > 255 ? 255 : v; for (let p = 0; p < o.length; p += k) { const Y = o[p], b = o[p + 1] - 128, r = o[p + 2] - 128, R = C(Y + 1.402 * r), G = C(Y - .344136 * b - .714136 * r), B = C(Y + 1.772 * b); if (k === 4) { o[p] = 255 - R; o[p + 1] = 255 - G; o[p + 2] = 255 - B; } else { o[p] = R; o[p + 1] = G; o[p + 2] = B; } } }
    return { w: cw, h: ch, data: o };
  }
  if (F.some(f => ['JPXDecode', 'JBIG2Decode', 'CCITTFaxDecode', 'CCF', 'Crypt'].includes(f))) return null;
  const bpc = num(L(d.get(N('BitsPerComponent'))), 8), raw = unpredict(F.length ? decodePDFRawStream(st).decode() : st.contents, P), row = Math.ceil(w * n * bpc / 8), s = cs.indexed ? 1 : Math.max(1, Math.floor(want)), cw = Math.ceil(w / s), ch = Math.ceil(h / s), o = new Uint8Array(cw * ch * n), mx = 2 ** bpc - 1;
  const at = bpc === 8 ? (y, i) => raw[y * row + i] : bpc === 16 ? (y, i) => raw[y * row + i * 2] : (y, i) => { const p = i * bpc, v = (raw[y * row + (p >> 3)] >> (8 - bpc - (p & 7))) & mx; return cs.indexed ? v : v * 255 / mx; };
  if (s === 1) { for (let y = 0, p = 0; y < h; y++) for (let i = 0; i < w * n; i++) o[p++] = at(y, i); return { w, h, data: o }; }
  for (let y = 0; y < ch; y++) for (let x = 0; x < cw; x++) for (let c = 0; c < n; c++) { let v = 0, k = 0; for (let j = y * s; j < Math.min(h, y * s + s); j++) for (let i = x * s; i < Math.min(w, x * s + s); i++) { v += at(j, i * n + c); k++; } o[(y * cw + x) * n + c] = v / k; } return { w: cw, h: ch, data: o };
}

/* ---------- 字型：字寬、Unicode、是否嵌入 ---------- */
function loadFont(f, L) {
  if (f.__f) return f.__f; const g = k => L(f.get(N(k))), sub = nm(g('Subtype')), o = { name: nm(g('BaseFont')) || 'Type 3', type: sub, w: {}, dw: .5, two: false, emb: true, uni: null, fm: .001, vert: false };
  const has = d => { const x = L(d && d.get(N('FontDescriptor'))); return !!(x && ['FontFile', 'FontFile2', 'FontFile3'].some(k => x.get(N(k)))); };
  if (sub === 'Type0') {
    const d = L(g('DescendantFonts').get(0)); o.two = true; o.emb = has(d); o.dw = num(L(d.get(N('DW'))), 1000) / 1000; const e = g('Encoding'), en = isN(e) ? nm(e) : e && e.dict ? nm(L(e.dict.get(N('CMapName')))) : ''; o.vert = /V$/.test(en); o.enc = en; const W = L(d.get(N('W')));
    if (W && /^Identity/.test(en)) { const a = W.asArray().map(L); for (let i = 0; i < a.length;) { const c = num(a[i]); if (a[i + 1] instanceof PDFArray) { a[i + 1].asArray().forEach((x, k) => { o.w[c + k] = num(L(x)) / 1000; }); i += 2; } else { const e2 = Math.min(num(a[i + 1]), c + 70000), v = num(a[i + 2]) / 1000; for (let k = c; k <= e2; k++) o.w[k] = v; i += 3; } } }
  } else { o.emb = sub === 'Type3' || has(f); const fc = num(g('FirstChar')), W = g('Widths'); if (sub === 'Type3') { const m = g('FontMatrix'); o.fm = m ? Math.abs(num(L(m.get(0)))) : .001; } if (W) W.asArray().forEach((x, k) => { o.w[fc + k] = num(L(x)) * o.fm; }); }
  const tu = g('ToUnicode'); if (tu instanceof PDFRawStream) try {
    o.uni = {}; const s = String.fromCharCode.apply(null, decodePDFRawStream(tu).decode().subarray(0, 9e4)), U = h => { let r = ''; for (let i = 0; i + 3 < h.length + 1; i += 4) r += String.fromCharCode(parseInt(h.substr(i, 4), 16)); return r; };
    const cr = s.match(/begincodespacerange\s*<([0-9a-fA-F]+)>/); if (cr && !o.two && cr[1].length > 2 && sub === 'Type0') o.two = true;
    for (const m of s.matchAll(/beginbfchar([\s\S]*?)endbfchar/g)) for (const q of m[1].matchAll(/<([0-9a-fA-F\s]+)>\s*<([0-9a-fA-F\s]*)>/g)) o.uni[parseInt(q[1].replace(/\s/g, ''), 16)] = U(q[2].replace(/\s/g, ''));
    for (const m of s.matchAll(/beginbfrange([\s\S]*?)endbfrange/g)) for (const q of m[1].matchAll(/<([0-9a-fA-F]+)>\s*<([0-9a-fA-F]+)>\s*(?:<([0-9a-fA-F]+)>|\[([^\]]*)\])/g)) { const a = parseInt(q[1], 16), b = Math.min(parseInt(q[2], 16), a + 65535); if (q[3]) { const u = U(q[3]), l = u.charCodeAt(u.length - 1); for (let k = a; k <= b; k++) o.uni[k] = u.slice(0, -1) + String.fromCharCode(l + k - a); } else [...q[4].matchAll(/<([0-9a-fA-F]+)>/g)].forEach((x, k) => { o.uni[a + k] = U(x[1]); }); }
  } catch (e) { o.uni = null; }
  Object.defineProperty(f, '__f', { value: o }); return o;
}

/* ---------- 走訪內容串流 ---------- */
const fnv = b => { let h = 2166136261, k = 5381; for (let i = 0; i < b.length; i++) { h = Math.imul(h ^ b[i], 16777619); k = Math.imul(k, 33) + b[i] | 0; } return (h >>> 0) + '-' + (k >>> 0) + '-' + b.length; };
const hashOf = (x, L) => { if (x.__h) return x.__h; let h = ''; try { h = fnv(x.contents); const m = L(x.dict.get(N('SMask'))); if (m && m.contents) h += '/' + fnv(m.contents); } catch (e) {} Object.defineProperty(x, '__h', { value: h }); return h; };
class Walker {
  constructor(doc, o) { Object.assign(this, { doc, cx: doc.context, L: x => x instanceof PDFRef ? doc.context.lookup(x) : x, marks: [], fonts: new Map(), spots: {}, done: new Set(), plate: null, hidden: new Set(), flags: {}, depth: 0 }, o); }
  gs0() { return { m: [1, 0, 0, 1, 0, 0], clip: null, fc: GRAY, fv: [0], sc: GRAY, sv: [0], lw: 1, op: false, OP: false, opm: 0, ca: 1, CA: 1, bm: 'Normal', font: null, fs: 1, Tc: 0, Tw: 0, Tz: 1, TL: 0, Ts: 0, Tr: 0 }; }
  col(s, st) { const cs = st ? s.sc : s.fc, v = st ? s.sv : s.fv; if (cs.kind === 'pattern') return (st ? s.sp : s.fp) || { p: [0, 0, 0, 0], kind: 'pattern', any: 1 }; const k = cs.ink(v); if (k.s) for (const q in k.s) if (q !== 'All' && !(q in this.spots)) this.spots[q] = cs.alt && cs.alt[q] || [0, 0, 0, .5]; return { p: k.p, s: k.s, kind: cs.kind, v: cs.kind === 'rgb' ? v : undefined }; }
  /* 某版上的描繪值：1＝紙白、0＝滿版 */
  tone(c) { const P = this.plate; if (P === 'CMY') return c.p.slice(0, 3).map(v => 1 - v); if (P === 'K') return [1 - c.p[3]]; return [1 - (c.s ? c.s[P] || c.s.All || 0 : 0)]; }
  paint(c, st) { const t = this.tone(c).map(v => +v.toFixed(4)).join(' '); return t + (this.plate === 'CMY' ? st ? ' RG ' : ' rg ' : st ? ' G ' : ' g '); }
  over(c, s, st) { if (!(st ? s.OP : s.op) || s.bm !== 'Normal') return false; if (c.kind === 'sep') return true; if (c.kind === 'cmyk') return s.opm === 1 || !['CMY', 'K'].includes(this.plate) && !!this.plate; return !!this.plate && !['CMY', 'K'].includes(this.plate); }
  sub(res, k, n) { const d = res && this.L(res.get(N(k))); return d instanceof PDFDict ? d.get(N(n)) : undefined; }
  fnTo(fn, dom, cs, two) { /* 把漸層函數換算成本版的取樣函數 */
    const c = this.plate === 'CMY' ? 3 : 1, n = two ? 32 : 128, out = []; for (let j = 0; j < (two ? n : 1); j++) for (let i = 0; i < n; i++) { const x = dom[0] + i / (n - 1) * (dom[1] - dom[0]), a = two ? [x, dom[2] + j / (n - 1) * (dom[3] - dom[2])] : [x]; for (const v of this.tone(cs.ink(fn(a)))) out.push(Math.round(clamp(v) * 255)); }
    return this.cx.register(this.cx.stream(Uint8Array.from(out), { FunctionType: 0, Domain: dom, Range: Array(c).fill([0, 1]).flat(), Size: two ? [n, n] : [n], BitsPerSample: 8 }));
  }
  shading(o, res) { const s = this.L(o); if (!s) return; const d = s.dict || s, L = this.L, cs = resolveCS(d.get(N('ColorSpace')), res, L); if (!this.plate || this.done.has(d)) return cs; this.done.add(d);
    try { const f = d.get(N('Function')), ty = num(L(d.get(N('ShadingType')))); if (!f) { this.flags.approx = 1; return cs; } const D = L(d.get(N('Domain'))), dom = D ? D.asArray().map(x => num(L(x))) : ty === 1 ? [0, 1, 0, 1] : [0, 1], nd = ty < 4 ? dom : (() => { const q = L(d.get(N('Decode'))).asArray().map(x => num(x)); return q.slice(-2); })(); d.set(N('Function'), this.fnTo(makeFn(f, L), nd, cs, ty === 1)); d.set(N('ColorSpace'), N(this.plate === 'CMY' ? 'DeviceRGB' : 'DeviceGray')); d.delete(N('Background')); } catch (e) { this.flags.approx = 1; } return cs; }
  image(ref, st, s, res) { /* 影像改寫成本版階調 */
    const L = this.L, d = st.dict; if (!(ref instanceof PDFRef) || this.done.has(ref.tag)) return; this.done.add(ref.tag); if (L(d.get(N('ImageMask'))) === PDFBool.True) return;
    const cs = resolveCS(d.get(N('ColorSpace')) || (filters(d, L).includes('JPXDecode') ? N('DeviceRGB') : N('DeviceGray')), res, L), F = filters(d, L), P = this.plate, w = num(L(d.get(N('Width')))), h = num(L(d.get(N('Height')))), cy = P === 'CMY', keep = {}; for (const k of ['SMask', 'Mask']) { const v = d.get(N(k)); if (v && !(L(v) instanceof PDFArray)) keep[k] = v; }
    const put = (data, W, H, x = {}) => this.cx.assign(ref, this.cx.stream(data, { Type: 'XObject', Subtype: 'Image', Width: W, Height: H, BitsPerComponent: 8, ColorSpace: cy ? 'DeviceRGB' : 'DeviceGray', ...keep, ...x })), blank = () => put(Uint8Array.from(cy ? [255, 255, 255] : [255]), 1, 1), DA = L(d.get(N('Decode'))), dec = DA ? DA.asArray().map(x => num(L(x))) : null;
    if (cs.indexed) { const t = cs.indexed.map(q => this.tone(q).map(v => Math.round(v * 255))).flat(), a = this.cx.obj([]); a.push(N('Indexed')); a.push(N(cy ? 'DeviceRGB' : 'DeviceGray')); a.push(PDFNumber.of(cs.indexed.length - 1)); a.push(PDFHexString.of(t.map(v => v.toString(16).padStart(2, '0')).join(''))); d.set(N('ColorSpace'), a); return; }
    if (cs.kind === 'gray' || cs.kind === 'sep' && cs.n === 1 && cs.names[0] === 'Black') { if (P !== 'K') return blank(); d.set(N('ColorSpace'), N('DeviceGray')); if (cs.kind === 'sep') d.set(N('Decode'), this.cx.obj(dec ? [dec[1], dec[0]] : [1, 0])); return; }
    const ppi = Math.min(w / Math.hypot(s.m[0], s.m[1]), h / Math.hypot(s.m[2], s.m[3])) * 72, want = ppi / 150; let im = null; try { im = decodeImage(st, cs, L, want); } catch (e) {}
    if (!im) { this.flags.approx = 1; return cy ? undefined : blank(); }
    if (!cy && P !== 'K' && !(cs.names || []).includes(P)) return blank(); const n = cs.n, q = im.data, m = im.w * im.h, o = new Uint8Array(m * (cy ? 3 : 1)), lut = Array.from({ length: n }, (_, j) => { const a = dec ? dec[2 * j] : cs.dec ? cs.dec[2 * j] : 0, b = dec ? dec[2 * j + 1] : cs.dec ? cs.dec[2 * j + 1] : 1; return Float32Array.from({ length: 256 }, (_, v) => a + v / 255 * (b - a)); });
    if (cs.kind === 'cmyk') { if (cy) for (let i = 0; i < m; i++) for (let j = 0; j < 3; j++) o[i * 3 + j] = 255.5 - 255 * lut[j][q[i * 4 + j]]; else for (let i = 0; i < m; i++) o[i] = 255.5 - 255 * lut[3][q[i * 4 + 3]]; }
    else { const memo = new Map(); for (let i = 0; i < m; i++) { let key = 0; for (let j = 0; j < n; j++) key = key * 256 + q[i * n + j]; let t = memo.get(key); if (!t) { t = this.tone(cs.ink(Array.from({ length: n }, (_, j) => lut[j][q[i * n + j]]))).map(v => Math.round(clamp(v) * 255)); if (memo.size < 3e5) memo.set(key, t); } if (cy) { o[i * 3] = t[0]; o[i * 3 + 1] = t[1]; o[i * 3 + 2] = t[2]; } else o[i] = t[0]; } }
    put(o, im.w, im.h);
  }
  ocOff(v) { const o = this.L(v); if (!o || !(o instanceof PDFDict)) return false; if (nm(this.L(o.get(N('Type')))) === 'OCMD') { const g = o.get(N('OCGs')), a = this.L(g) instanceof PDFArray ? this.L(g).asArray() : [g]; return a.length > 0 && a.every(x => x instanceof PDFRef && this.hidden.has(x.tag)); } return v instanceof PDFRef && this.hidden.has(v.tag); }

  run(bytes, res, s, top) {
    const L = this.L, P = this.plate, out = [], self = this, stack = [], M = this.marks; let pth = null, cp = null, clipNext = false, tm = null, tl = null, hid = 0; const mc = [];
    if (P && top) out.push(this.paint(this.col(s, 0), 0), this.paint(this.col(s, 1), 1));
    const raw = (a, b) => { if (P) { out.push(bytes.subarray(a, b)); out.push('\n'); } }, say = t => { if (P) out.push(t + '\n'); };
    const add = (x, y) => { const q = pt(s.m, x, y); if (!pth) pth = { b: [q[0], q[1], q[0], q[1]], n: 0 }; const b = pth.b; if (q[0] < b[0]) b[0] = q[0]; if (q[1] < b[1]) b[1] = q[1]; if (q[0] > b[2]) b[2] = q[0]; if (q[1] > b[3]) b[3] = q[1]; pth.n++; };
    const curve = (a, b, c, d) => { for (let i = 1; i <= 8; i++) { const t = i / 8, u = 1 - t; add(u * u * u * a[0] + 3 * u * u * t * b[0] + 3 * u * t * t * c[0] + t * t * t * d[0], u * u * u * a[1] + 3 * u * u * t * b[1] + 3 * u * t * t * c[1] + t * t * t * d[1]); } pth.n -= 6; cp = d; };
    const mark = o => { if (P || hid || M.length > 3e5) return; o.b = cut(o.b, s.clip); if (empty(o.b)) return; if (s.bm !== 'Normal') o.bm = s.bm; M.push(o); };
    const setCol = (st, cs, v, pat) => { if (st) { s.sc = cs; s.sv = v; s.sp = pat; } else { s.fc = cs; s.fv = v; s.fp = pat; } };
    const pattern = name => { const ref = self.sub(res, 'Pattern', name), p = L(ref); if (!p) return null; const d = p.dict || p, c = { p: [.2, .2, .2, .2], kind: 'pattern', any: 1 }; if (num(L(d.get(N('PatternType')))) === 2) { const cs = self.shading(d.get(N('Shading')), res); if (cs) { c.kind = cs.kind; c.sh = 1; } } else { if (d.__k) c.kind = d.__k; else if (self.depth < 8) { const w = new Walker(self.doc, { plate: P, hidden: self.hidden, done: self.done, spots: self.spots, flags: self.flags, depth: self.depth + 1 }); if (!P || !self.done.has(d)) { self.done.add(d); const o = w.run(decodePDFRawStream(p).decode(), L(d.get(N('Resources'))) || res, w.gs0(), true); if (P) { const e = {}; for (const [k, v] of d.entries()) if (!['/Filter', '/DecodeParms', '/Length'].includes(k.asString())) e[k.decodeText()] = v; if (ref instanceof PDFRef) self.cx.assign(ref, self.cx.stream(o, e)); } if (w.marks.some(q => q.col && q.col.kind === 'rgb' || q.kind === 'rgb')) c.kind = 'rgb'; } } } return c; };
    const paint = (f, k, a, b) => { /* f 填色、k 描線 */
      if (hid && P) { say('n'); } else if (pth || P) {
        const cf = f && self.col(s, 0), ck = k && self.col(s, 1);
        if (!P) { if (f && s.ca > 0) mark({ t: 'fill', b: [...pth.b], n: pth.n, col: cf, o: s.op ? s.opm + 1 : 0, a: s.ca }); if (k && s.CA > 0) { const w = s.lw * det(s.m) / 2, q = pth.b; mark({ t: 'line', b: [q[0] - w, q[1] - w, q[2] + w, q[3] + w], w: w * 2, n: pth.n, col: ck, o: s.OP ? s.opm + 1 : 0, a: s.CA }); } }
        else { const ov = cf && self.over(cf, s, 0) || ck && self.over(ck, s, 1); if (ov) say('/PfDk gs'); raw(a, b); if (ov) say('/PfNm gs'); }
      }
      if (clipNext && pth) { s.clip = cut([...pth.b], s.clip); } clipNext = false; pth = null;
    };
    const show = arr => {
      const f = s.font; if (!f || !tm) return; let u = ''; const H = s.Tz, start = [...tm], gl = []; let adv = 0, ch, a0;
      for (const it of arr) { if (typeof it === 'number') { adv -= it / 1000 * s.fs * (f.vert ? 1 : H); continue; } if (!it || !it.s) continue; const q = it.s; for (let i = 0; i < q.length; i += f.two ? 2 : 1) { const c = f.two ? q[i] * 256 + (q[i + 1] || 0) : q[i], w = f.vert ? -1 : f.w[c] !== undefined ? f.w[c] : f.dw; ch = f.uni ? f.uni[c] || '' : f.two ? /^Uni.*(UCS2|UTF16)/.test(f.enc || '') ? String.fromCharCode(c) : '' : String.fromCharCode(c), a0 = adv; u += ch; adv += f.vert ? w * s.fs + -s.Tc : (w * s.fs + s.Tc + (c === 32 && !f.two ? s.Tw : 0)) * H; if (!P) gl.push([ch || '\ufffd', a0, adv - (f.vert ? 0 : s.Tc * H)]); } }
      const m = mul(start, s.m), size = s.fs * Math.hypot(m[2], m[3]) || 0, z = Math.abs(s.fs); if (!P && s.Tr !== 3 && s.Tr !== 7 && s.ca > 0 && !(u && !u.trim())) { const st = s.Tr === 1; const b = f.vert ? box4(m, -z / 2, adv, z / 2, 0) : box4(m, 0, s.Ts - .14 * s.fs, adv - s.Tc * H, s.Ts + .8 * s.fs); mark({ t: 'text', gl: gl.map(([c, a, e]) => f.vert ? [c, ...pt(m, 0, a), ...pt(m, 0, e)] : [c, ...pt(m, a, s.Ts), ...pt(m, e, s.Ts)]), b, size: Math.abs(size), u, f: f.name, base: pt(m, 0, 0), vert: f.vert, col: self.col(s, st), o: (st ? s.OP : s.op) ? s.opm + 1 : 0, a: s.ca }); if (!hid) self.fonts.set(f.name + '|' + f.type, f); }
      tm = mul(f.vert ? [1, 0, 0, 1, 0, adv] : [1, 0, 0, 1, adv, 0], tm);
    };
    const showOp = (arr, a, b) => { if (P) { if (hid || !s.font) { if (!hid) raw(a, b); } else { const c = self.col(s, s.Tr === 1), ov = self.over(c, s, s.Tr === 1); if (ov) say('/PfDk gs'); raw(a, b); if (ov) say('/PfNm gs'); } } show(arr); };
    const td = (x, y) => { tl = mul([1, 0, 0, 1, x, y], tl || [1, 0, 0, 1, 0, 0]); tm = [...tl]; };
    const imgMark = (w, h, bpc, cs, mask, key, hs) => { const b = box4(s.m, 0, 0, 1, 1), ppi = Math.min(w / Math.hypot(s.m[0], s.m[1]), h / Math.hypot(s.m[2], s.m[3])) * 72; mark({ t: 'img', b, m: [...s.m], q: b, hash: hs || 0, w, h, bpc: mask ? 1 : bpc, kind: mask ? self.col(s, 0).kind : cs.kind, col: mask ? self.col(s, 0) : null, spots: cs && cs.spots, mask, ppi, key, o: s.op ? s.opm + 1 : 0, a: s.ca }); if (cs && cs.spots) cs.spots.forEach(k => { if (!(k in self.spots)) self.spots[k] = cs.alt && cs.alt[k] || cs.base && cs.base.alt && cs.base.alt[k] || [0, 0, 0, .5]; }); };
    const ops = {
      q() { stack.push({ ...s }); }, Q() { const p = stack.pop(); if (p) s = p; }, cm(a) { if (a.length >= 6) s.m = mul(a.slice(-6), s.m); }, w(a) { s.lw = a[0] || 0; },
      m(a) { add(a[0], a[1]); cp = a; }, l(a) { add(a[0], a[1]); cp = a; }, c(a) { curve(cp || [a[0], a[1]], [a[0], a[1]], [a[2], a[3]], [a[4], a[5]]); }, v(a) { const p = cp || [a[0], a[1]]; curve(p, p, [a[0], a[1]], [a[2], a[3]]); }, y(a) { curve(cp || [a[0], a[1]], [a[0], a[1]], [a[2], a[3]], [a[2], a[3]]); },
      re(a) { add(a[0], a[1]); add(a[0] + a[2], a[1]); add(a[0] + a[2], a[1] + a[3]); add(a[0], a[1] + a[3]); cp = [a[0], a[1]]; }, W() { clipNext = true; }, 'W*'() { clipNext = true; },
      BT() { tm = [1, 0, 0, 1, 0, 0]; tl = [1, 0, 0, 1, 0, 0]; }, Tc(a) { s.Tc = a[0]; }, Tw(a) { s.Tw = a[0]; }, Tz(a) { s.Tz = a[0] / 100; }, TL(a) { s.TL = a[0]; }, Ts(a) { s.Ts = a[0]; }, Tr(a) { s.Tr = a[0]; },
      Tf(a) { const f = L(self.sub(res, 'Font', a[0] && a[0].n)); s.fs = a[1]; try { s.font = f ? loadFont(f, L) : null; } catch (e) { s.font = null; } }, Td(a) { td(a[0], a[1]); }, TD(a) { s.TL = -a[1]; td(a[0], a[1]); }, Tm(a) { tl = a.slice(0, 6); tm = [...tl]; }, 'T*'() { td(0, -s.TL); },
    };
    const PAINT = { f: [1, 0], F: [1, 0], 'f*': [1, 0], S: [0, 1], s: [0, 1], B: [1, 1], 'B*': [1, 1], b: [1, 1], 'b*': [1, 1], n: [0, 0] }, DEV = { g: GRAY, G: GRAY, rg: RGB, RG: RGB, k: CMYK, K: CMYK };
    lex(bytes, (op, a, i0, i1) => {
      if (ops[op]) { ops[op](a); return raw(i0, i1); }
      if (PAINT[op]) { if (op === 'n') { if (clipNext && pth) s.clip = cut([...pth.b], s.clip); clipNext = false; pth = null; return raw(i0, i1); } return paint(...PAINT[op], i0, i1); }
      if (DEV[op]) { const st = op < 'a'; setCol(st, DEV[op], a.map(Number)); if (P) say(self.paint(self.col(s, st), st)); return; }
      switch (op) {
        case 'cs': case 'CS': { const st = op === 'CS', cs = resolveCS(N(a[0].n), res, L); setCol(st, cs, cs.init); if (P && cs.kind !== 'pattern') say(self.paint(self.col(s, st), st)); return; }
        case 'sc': case 'scn': case 'SC': case 'SCN': {
          const st = op[0] === 'S', cs = st ? s.sc : s.fc, last = a[a.length - 1];
          if (last && last.n !== undefined) { const c = pattern(last.n), v = a.slice(0, -1); if (v.length && cs.base) { const k = cs.base.ink(v); setCol(st, cs, [], { ...k, kind: cs.base.kind }); if (P) say(self.paint(k, st)); } else { setCol(st, cs.kind === 'pattern' ? cs : PAT, [], c); if (P) say(`/Pattern ${st ? 'CS' : 'cs'} /${last.raw} ${op}`); } return; }
          setCol(st, cs, a.map(Number)); if (P) say(self.paint(self.col(s, st), st)); return;
        }
        case 'gs': { const g = L(self.sub(res, 'ExtGState', a[0].n)); if (g) { const v = k => L(g.get(N(k))), bo = x => x === PDFBool.True; if (v('OP')) { s.OP = bo(v('OP')); if (!v('op')) s.op = s.OP; } if (v('op')) s.op = bo(v('op')); if (v('OPM')) s.opm = num(v('OPM')); if (v('LW')) s.lw = num(v('LW')); if (v('ca')) s.ca = num(v('ca')); if (v('CA')) s.CA = num(v('CA')); const bm = v('BM'); if (bm) { s.bm = nm(bm instanceof PDFArray ? L(bm.get(0)) : bm); if (s.bm === 'Compatible') s.bm = 'Normal'; } const f = v('Font'); if (f) { try { s.font = loadFont(L(f.get(0)), L); } catch (e) {} s.fs = num(L(f.get(1))); } if (s.ca < 1 || s.CA < 1 || s.bm !== 'Normal' || v('SMask') instanceof PDFDict) self.flags.trans = 1; } return raw(i0, i1); }
        case 'Tj': return showOp(a, i0, i1); case 'TJ': return showOp(a[0] || [], i0, i1);
        case "'": td(0, -s.TL); if (P) say('T*'); { const h = a[0]; if (P && h && h.s) { const x = latin('<' + [...h.s].map(v => v.toString(16).padStart(2, '0')).join('') + '> Tj\n'); if (!hid) out.push(x); } } return show(a);
        case '"': s.Tw = a[0]; s.Tc = a[1]; td(0, -s.TL); if (P && !hid) out.push(`${a[0]} Tw ${a[1]} Tc T* <` + [...a[2].s].map(v => v.toString(16).padStart(2, '0')).join('') + '> Tj\n'); return show([a[2]]);
        case 'BDC': case 'BMC': { let off = 0; if (a[0] && a[0].n === 'OC' && a[1] && a[1].n) off = self.ocOff(self.sub(res, 'Properties', a[1].n)) ? 1 : 0; mc.push(off); hid += off; return raw(i0, i1); }
        case 'EMC': hid -= mc.pop() || 0; return raw(i0, i1);
        case 'sh': { const cs = self.shading(self.sub(res, 'Shading', a[0].n), res); if (cs) mark({ t: 'sh', b: s.clip ? [...s.clip] : [-1e5, -1e5, 1e5, 1e5], col: { p: [.2, .2, .2, .2], kind: cs.kind, any: 1 }, o: 0, a: s.ca }); if (!hid) raw(i0, i1); return; }
        case 'BI': { const d = a[0], g = (x, y) => d[x] !== undefined ? d[x] : d[y], c = g('CS', 'ColorSpace'), mk = g('IM', 'ImageMask') === true, cs = c && c.n ? resolveCS(N(c.n), res, L) : c && c[1] && c[1].n ? resolveCS(N(c[1].n), res, L) : GRAY; if (!P) imgMark(g('W', 'Width'), g('H', 'Height'), g('BPC', 'BitsPerComponent') || 8, cs, mk, 'inline', fnv(bytes.subarray(i0, i1))); if (P && !hid) { if (mk || (cs.kind === 'gray' ? P === 'K' : P === 'CMY')) raw(i0, i1); } return; }
        case 'Do': {
          const ref = self.sub(res, 'XObject', a[0] && a[0].n), x = L(ref); if (!x || !x.dict) return; const d = x.dict; if (hid || d.get(N('OC')) && self.ocOff(d.get(N('OC')))) return; const ty = nm(L(d.get(N('Subtype'))));
          if (ty === 'Image') { const mk = L(d.get(N('ImageMask'))) === PDFBool.True, c = d.get(N('ColorSpace')); if (P) { self.image(ref, x, s, res); const cs = mk ? null : c && resolveCS(c, res, L), col = mk ? self.col(s, 0) : { kind: cs ? cs.kind : 'gray' }; const ov = self.over(col, s, 0); if (ov) say('/PfDk gs'); raw(i0, i1); if (ov) say('/PfNm gs'); } else { const jpx = filters(d, L).includes('JPXDecode'); if (d.get(N('SMask'))) self.flags.trans = 1; imgMark(num(L(d.get(N('Width')))), num(L(d.get(N('Height')))), num(L(d.get(N('BitsPerComponent'))), 8), c ? resolveCS(c, res, L) : jpx ? { kind: 'unknown' } : GRAY, mk, ref instanceof PDFRef ? ref.tag : a[0].n, hashOf(x, L)); } return; }
          if (ty !== 'Form' || self.depth > 14) return; const m = L(d.get(N('Matrix'))), bb = L(d.get(N('BBox'))), t = { ...s }; if (m) t.m = mul(m.asArray().map(v => num(L(v))), s.m); if (bb) t.clip = cut(box4(t.m, ...bb.asArray().map(v => num(L(v)))), s.clip); const G = L(d.get(N('Group'))); if (G) { if (s.ca < 1 || s.bm !== 'Normal') self.flags.trans = 1; t.ca = 1; t.CA = 1; t.bm = 'Normal'; }
          if (P && ref instanceof PDFRef && self.done.has(ref.tag)) return raw(i0, i1); if (ref instanceof PDFRef) self.done.add(ref.tag); self.depth++; const r = L(d.get(N('Resources'))) || res; if (P) self.darken(r); try { const o = self.run(decodePDFRawStream(x).decode(), r, t, false); if (P && ref instanceof PDFRef) { const e = {}; for (const [k, v] of d.entries()) if (!['/Filter', '/DecodeParms', '/Length'].includes(k.asString())) e[k.decodeText()] = v; self.cx.assign(ref, self.cx.stream(o, e)); } } finally { self.depth--; } return raw(i0, i1);
        }
        case 'ri': return; default: return raw(i0, i1);
      }
    });
    return P ? join(out) : null;
  }
  darken(res) { if (!res) return; let g = this.L(res.get(N('ExtGState'))); if (!(g instanceof PDFDict)) { g = this.cx.obj({}); res.set(N('ExtGState'), g); } g.set(N('PfDk'), this.cx.obj({ BM: 'Darken' })); g.set(N('PfNm'), this.cx.obj({ BM: 'Normal' })); }
}

function pageBytes(page, L) { const c = L(page.node.get(N('Contents'))), a = !c ? [] : c instanceof PDFArray ? c.asArray().map(L) : [c], o = []; for (const s of a) { if (!s) continue; try { o.push(s instanceof PDFRawStream ? decodePDFRawStream(s).decode() : s.getContents()); o.push('\n'); } catch (e) {} } return join(o); }
const inherit = (node, k, L) => { for (let n = node; n; n = L(n.get(N('Parent')))) { const v = n.get(N(k)); if (v) return L(v); } };

let DOC, HID;
async function open(bytes) {
  DOC = await PDFDocument.load(bytes, { updateMetadata: false, throwOnInvalidObject: false }); const cx = DOC.context, L = x => x instanceof PDFRef ? cx.lookup(x) : x, cat = DOC.catalog; HID = new Set();
  const oc = L(cat.get(N('OCProperties'))), D = oc && L(oc.get(N('D'))), off = D && L(D.get(N('OFF'))), on = D && L(D.get(N('ON'))); if (D && nm(L(D.get(N('BaseState')))) === 'OFF') { L(oc.get(N('OCGs'))).asArray().forEach(r => HID.add(r.tag)); if (on) on.asArray().forEach(r => HID.delete(r.tag)); } if (off) off.asArray().forEach(r => HID.add(r.tag));
  const txt = v => { v = L(v); try { return v && v.decodeText ? v.decodeText() : ''; } catch (e) { return ''; } }, oi = L(cat.get(N('OutputIntents'))), o0 = oi && L(oi.get(0)), info = L(cx.trailerInfo.Info), ig = k => info && info.get ? txt(info.get(N(k))) : '';
  const B = (r) => { r = r && r.asArray && r.asArray().map(v => num(L(v))); return r && r.length > 3 ? [Math.min(r[0], r[2]), Math.min(r[1], r[3]), Math.max(r[0], r[2]), Math.max(r[1], r[3])] : null; };
  const pages = DOC.getPages().map(p => { const g = k => inherit(p.node, k, L), an = L(p.node.get(N('Annots'))), media = B(g('MediaBox')) || [0, 0, 612, 792], own = k => { const v = B(L(p.node.get(N(k)))); return v ? cut(v, media) : null; }; let ann = 0; if (an && an.asArray) for (const x of an.asArray()) { const a = L(x); if (a && a.get && !['Link', 'Popup', 'PrinterMark', 'TrapNet'].includes(nm(L(a.get(N('Subtype')))))) ann++; } return { media, crop: B(g('CropBox')) ? cut(B(g('CropBox')), media) : media, trim: own('TrimBox'), bleed: own('BleedBox'), art: own('ArtBox'), rot: ((num(g('Rotate')) % 360) + 360) % 360, uu: num(L(p.node.get(N('UserUnit'))), 1), ann }; });
  return { pages, ver: (cx.header.toString().match(/\d\.\d/) || [''])[0], title: ig('Title'), creator: ig('Creator'), producer: ig('Producer'), pdfx: txt(info && info.get && info.get(N('GTS_PDFXVersion'))), intent: o0 ? txt(o0.get(N('OutputConditionIdentifier'))) || txt(o0.get(N('OutputCondition'))) || '已指定' : '', layersOff: HID.size };
}
async function scan(i) {
  const p = DOC.getPage(i), w = new Walker(DOC, { hidden: HID }), L = w.L, res = inherit(p.node, 'Resources', L); w.run(pageBytes(p, L), res, w.gs0(), true);
  const fonts = [...w.fonts.values()].map(f => ({ name: f.name, type: f.type, emb: f.emb })), flags = w.flags;
  SPOT[i] = Object.keys(w.spots); return { marks: w.marks, fonts, spots: w.spots, flags };
}
/* 分色檔：專色版依 scan 找到的名稱產生 */
const SPOT = {};
async function plate(i) {
  const plates = {}, flags = {};
  for (const P of ['CMY', 'K', ...(SPOT[i] || [])]) {
    const d = await PDFDocument.create(), [q] = await d.copyPages(DOC, [i]); d.addPage(q); q.node.delete(N('Annots')); const hid = new Set(); const v = new Walker(d, { plate: P, hidden: hid }), l = v.L;
    if (HID.size) { /* 複製後的圖層參照不同，以名稱重新對應 */ const names = new Set([...HID].map(t => nameOf(DOC, t))); for (const [r, o] of d.context.enumerateIndirectObjects()) if (o instanceof PDFDict && nm(l(o.get(N('Type')))) === 'OCG' && names.has(nameOf(d, r.tag))) hid.add(r.tag); }
    const rs = inherit(q.node, 'Resources', l) || d.context.obj({}); v.darken(rs); q.node.set(N('Resources'), rs); const o = v.run(pageBytes(q, l), rs, v.gs0(), true); q.node.set(N('Contents'), d.context.register(d.context.stream(o))); plates[P] = await d.save({ useObjectStreams: false }); if (v.flags.approx) flags.approx = 1;
  }
  return { plates, flags };
}
const nameOf = (doc, tag) => { for (const [r, o] of doc.context.enumerateIndirectObjects()) if (r.tag === tag) { const n = o.get && o.get(N('Name')); return n && n.decodeText ? n.decodeText() : ''; } };
if (typeof self !== 'undefined' && typeof window === 'undefined') self.onmessage = async e => {
  const { id, cmd, arg } = e.data; try { const r = await (cmd === 'open' ? open(arg) : cmd === 'plate' ? plate(arg) : scan(arg)); self.postMessage({ id, r }, r.plates ? Object.values(r.plates).map(b => b.buffer) : []); } catch (x) { self.postMessage({ id, err: String(x && x.message || x) }); }
};