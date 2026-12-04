import { chmodSync, mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const EMPTY = 1;
const FILLED = 2;

interface LineDFA {
  M: number; // number of transitions (states 0..M)
  S: number; // M + 1
  canLoop: Uint8Array;
  reqSym: Uint8Array; // EMPTY or FILLED for state s -> s+1 (s < M)
  clue: number[];
}

interface Puzzle {
  width: number;
  height: number;
  rows: number[][];
  cols: number[][];
  rowDFA: LineDFA[];
  colDFA: LineDFA[];
}

function buildDFA(clue: number[]): LineDFA {
  if (clue.length === 0) {
    const canLoop = new Uint8Array(1);
    canLoop[0] = 1;
    return { M: 0, S: 1, canLoop, reqSym: new Uint8Array(0), clue };
  }
  let M = 0;
  for (let i = 0; i < clue.length; i++) M += clue[i];
  M += clue.length - 1;
  const S = M + 1;
  const canLoop = new Uint8Array(S);
  const reqSym = new Uint8Array(M);
  let s = 0;
  canLoop[0] = 1;
  for (let b = 0; b < clue.length; b++) {
    const len = clue[b];
    for (let k = 0; k < len; k++) reqSym[s++] = FILLED;
    if (b + 1 < clue.length) {
      reqSym[s++] = EMPTY;
      canLoop[s] = 1;
    }
  }
  canLoop[M] = 1;
  return { M, S, canLoop, reqSym, clue };
}

function parsePuzzle(text: string): Puzzle {
  const lines = text.trim().split('\n');
  const [width, height] = lines[0].trim().split(/\s+/).map(Number);
  const parseClue = (line: string): number[] => {
    const t = line.trim();
    return t === '0' || t === '' ? [] : t.split(/\s+/).map(Number);
  };
  const rows: number[][] = [];
  for (let y = 0; y < height; y++) rows.push(parseClue(lines[1 + y]));
  const cols: number[][] = [];
  for (let x = 0; x < width; x++) cols.push(parseClue(lines[1 + height + x]));
  return {
    width,
    height,
    rows,
    cols,
    rowDFA: rows.map(buildDFA),
    colDFA: cols.map(buildDFA),
  };
}

const MAX_DIM = 256;
const fwdBool = new Uint8Array((MAX_DIM + 1) * (MAX_DIM + 1));
const bwdBool = new Uint8Array((MAX_DIM + 1) * (MAX_DIM + 1));
const lineCells = new Uint8Array(MAX_DIM);
const lineOut = new Uint8Array(MAX_DIM);

// Exact boolean line constraint propagation with tight [lo, hi] state bounds.
function solveLineExact(dfa: LineDFA, len: number, cells: Uint8Array, out: Uint8Array): number {
  const M = dfa.M;
  const S = dfa.S;
  const canLoop = dfa.canLoop;
  const reqSym = dfa.reqSym;
  const slack = len - M;
  if (slack < 0) return -1;

  fwdBool.fill(0, 0, (len + 1) * S);
  fwdBool[0] = 1;

  for (let t = 0; t < len; t++) {
    const c = cells[t];
    const allowE = c !== FILLED;
    const allowF = c !== EMPTY;
    const base = t * S;
    const next = base + S;
    const lo = t > slack ? t - slack : 0;
    const hi = t < M ? t : M;
    let any = 0;
    for (let s = lo; s <= hi; s++) {
      if (!fwdBool[base + s]) continue;
      if (allowE && canLoop[s]) {
        fwdBool[next + s] = 1;
        any = 1;
      }
      if (s < M) {
        const req = reqSym[s];
        if ((req === FILLED && allowF) || (req === EMPTY && allowE)) {
          fwdBool[next + s + 1] = 1;
          any = 1;
        }
      }
    }
    if (!any) return -1;
  }

  if (!fwdBool[len * S + M]) return -1;

  bwdBool.fill(0, 0, (len + 1) * S);
  bwdBool[len * S + M] = 1;

  let changed = 0;
  for (let t = len - 1; t >= 0; t--) {
    const c = cells[t];
    const allowE = c !== FILLED;
    const allowF = c !== EMPTY;
    const base = t * S;
    const next = base + S;
    const lo = t > slack ? t - slack : 0;
    const hi = t < M ? t : M;
    let canE = 0;
    let canF = 0;
    for (let s = lo; s <= hi; s++) {
      let b = 0;
      const f = fwdBool[base + s];
      if (allowE && canLoop[s] && bwdBool[next + s]) {
        b = 1;
        if (f) canE = 1;
      }
      if (s < M && bwdBool[next + s + 1]) {
        const req = reqSym[s];
        if (req === FILLED && allowF) {
          b = 1;
          if (f) canF = 1;
        } else if (req === EMPTY && allowE) {
          b = 1;
          if (f) canE = 1;
        }
      }
      bwdBool[base + s] = b;
    }
    if (!canE && !canF) return -1;
    if (c === UNKNOWN) {
      if (canE && !canF) {
        out[t] = EMPTY;
        changed++;
      } else if (canF && !canE) {
        out[t] = FILLED;
        changed++;
      } else {
        out[t] = UNKNOWN;
      }
    } else {
      out[t] = c;
    }
  }
  return changed;
}

// Queue-based exact row/column constraint propagation to fixed point.
function propagate(
  p: Puzzle,
  grid: Uint8Array,
  initRows?: Uint8Array,
  initCols?: Uint8Array,
): number {
  const W = p.width;
  const H = p.height;
  const rowDirty = new Uint8Array(H);
  const colDirty = new Uint8Array(W);
  if (initRows && initCols) {
    rowDirty.set(initRows);
    colDirty.set(initCols);
  } else {
    rowDirty.fill(1);
    colDirty.fill(1);
  }

  let progress = true;
  while (progress) {
    progress = false;
    for (let y = 0; y < H; y++) {
      if (!rowDirty[y]) continue;
      rowDirty[y] = 0;
      const rowOff = y * W;
      for (let x = 0; x < W; x++) lineCells[x] = grid[rowOff + x];
      const res = solveLineExact(p.rowDFA[y], W, lineCells, lineOut);
      if (res < 0) return -1;
      if (res > 0) {
        progress = true;
        for (let x = 0; x < W; x++) {
          if (grid[rowOff + x] === UNKNOWN && lineOut[x] !== UNKNOWN) {
            grid[rowOff + x] = lineOut[x];
            colDirty[x] = 1;
          }
        }
      }
    }
    for (let x = 0; x < W; x++) {
      if (!colDirty[x]) continue;
      colDirty[x] = 0;
      for (let y = 0; y < H; y++) lineCells[y] = grid[y * W + x];
      const res = solveLineExact(p.colDFA[x], H, lineCells, lineOut);
      if (res < 0) return -1;
      if (res > 0) {
        progress = true;
        for (let y = 0; y < H; y++) {
          if (grid[y * W + x] === UNKNOWN && lineOut[y] !== UNKNOWN) {
            grid[y * W + x] = lineOut[y];
            rowDirty[y] = 1;
          }
        }
      }
    }
  }

  let unk = 0;
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) unk++;
  return unk;
}

// Independent clue validator: verifies every row and every column against clues.
function verifySolution(p: Puzzle, grid: Uint8Array): boolean {
  const W = p.width;
  const H = p.height;
  for (let y = 0; y < H; y++) {
    const clue = p.rows[y];
    let ci = 0;
    let run = 0;
    const rowOff = y * W;
    for (let x = 0; x < W; x++) {
      const c = grid[rowOff + x];
      if (c === FILLED) {
        run++;
      } else if (c === EMPTY) {
        if (run > 0) {
          if (ci >= clue.length || clue[ci] !== run) return false;
          ci++;
          run = 0;
        }
      } else {
        return false;
      }
    }
    if (run > 0) {
      if (ci >= clue.length || clue[ci] !== run) return false;
      ci++;
    }
    if (ci !== clue.length) return false;
  }
  for (let x = 0; x < W; x++) {
    const clue = p.cols[x];
    let ci = 0;
    let run = 0;
    for (let y = 0; y < H; y++) {
      const c = grid[y * W + x];
      if (c === FILLED) {
        run++;
      } else if (c === EMPTY) {
        if (run > 0) {
          if (ci >= clue.length || clue[ci] !== run) return false;
          ci++;
          run = 0;
        }
      } else {
        return false;
      }
    }
    if (run > 0) {
      if (ci >= clue.length || clue[ci] !== run) return false;
      ci++;
    }
    if (ci !== clue.length) return false;
  }
  return true;
}

// Weighted Forward-Backward Sum-Product Line DP buffers
const fwdF = new Float64Array((MAX_DIM + 1) * (MAX_DIM + 1));
const bwdNextF = new Float64Array(MAX_DIM + 1);
const bwdCurF = new Float64Array(MAX_DIM + 1);
const w0Buf = new Float64Array(MAX_DIM);
const w1Buf = new Float64Array(MAX_DIM);
const qOut = new Float64Array(MAX_DIM);
const extOut = new Float64Array(MAX_DIM);
const pInBuf = new Float64Array(MAX_DIM);

const EPS = 1e-4;
function clampP(v: number): number {
  return v < EPS ? EPS : v > 1 - EPS ? 1 - EPS : v;
}

// Computes exact posterior marginals (qOut) and extrinsic marginals (extOut) for a line.
function weightedLineDP(
  dfa: LineDFA,
  len: number,
  cells: Uint8Array,
  pIn: Float64Array,
  fromLogit: boolean,
  temp: number,
): boolean {
  const M = dfa.M;
  const S = dfa.S;
  const canLoop = dfa.canLoop;
  const reqSym = dfa.reqSym;
  const slack = len - M;
  if (slack < 0) return false;

  for (let t = 0; t < len; t++) {
    const c = cells[t];
    if (c === EMPTY) {
      w0Buf[t] = 1;
      w1Buf[t] = 0;
    } else if (c === FILLED) {
      w0Buf[t] = 0;
      w1Buf[t] = 1;
    } else if (fromLogit) {
      let z = (pIn[t] - 0.5) * temp;
      if (z < -12) z = -12;
      else if (z > 12) z = 12;
      const p = 1 / (1 + Math.exp(-z));
      w1Buf[t] = p;
      w0Buf[t] = 1 - p;
    } else {
      const p = clampP(pIn[t]);
      w1Buf[t] = p;
      w0Buf[t] = 1 - p;
    }
  }

  fwdF.fill(0, 0, (len + 1) * S);
  fwdF[0] = 1;

  for (let t = 0; t < len; t++) {
    const w0 = w0Buf[t];
    const w1 = w1Buf[t];
    const base = t * S;
    const next = base + S;
    const lo = t > slack ? t - slack : 0;
    const hi = t < M ? t : M;
    let sum = 0;
    for (let s = lo; s <= hi; s++) {
      const fv = fwdF[base + s];
      if (fv === 0) continue;
      if (w0 > 0 && canLoop[s]) {
        const add = fv * w0;
        fwdF[next + s] += add;
        sum += add;
      }
      if (s < M) {
        const w = reqSym[s] === FILLED ? w1 : w0;
        if (w > 0) {
          const add = fv * w;
          fwdF[next + s + 1] += add;
          sum += add;
        }
      }
    }
    if (sum === 0 || !Number.isFinite(sum)) return false;
    const inv = 1 / sum;
    const nlo = t + 1 > slack ? t + 1 - slack : 0;
    const nhi = t + 1 < M ? t + 1 : M;
    for (let s = nlo; s <= nhi; s++) fwdF[next + s] *= inv;
  }

  if (fwdF[len * S + M] === 0) return false;

  bwdNextF.fill(0, 0, S);
  bwdNextF[M] = 1;

  for (let t = len - 1; t >= 0; t--) {
    const w0 = w0Buf[t];
    const w1 = w1Buf[t];
    const base = t * S;
    const lo = t > slack ? t - slack : 0;
    const hi = t < M ? t : M;
    let e0 = 0;
    let e1 = 0;
    let bSum = 0;
    for (let s = lo; s <= hi; s++) {
      const fv = fwdF[base + s];
      let bv = 0;
      if (w0 > 0 && canLoop[s]) {
        const bn = bwdNextF[s];
        if (bn > 0) {
          bv += w0 * bn;
          if (fv > 0) e0 += fv * bn;
        }
      }
      if (s < M) {
        const bn = bwdNextF[s + 1];
        if (bn > 0) {
          if (reqSym[s] === FILLED) {
            if (w1 > 0) {
              bv += w1 * bn;
              if (fv > 0) e1 += fv * bn;
            }
          } else {
            if (w0 > 0) {
              bv += w0 * bn;
              if (fv > 0) e0 += fv * bn;
            }
          }
        }
      }
      bwdCurF[s] = bv;
      bSum += bv;
    }
    if (bSum === 0 || !Number.isFinite(bSum)) return false;
    const inv = 1 / bSum;
    for (let s = lo; s <= hi; s++) bwdNextF[s] = bwdCurF[s] * inv;

    if (cells[t] === EMPTY) {
      qOut[t] = 0;
      extOut[t] = 0;
    } else if (cells[t] === FILLED) {
      qOut[t] = 1;
      extOut[t] = 1;
    } else {
      const etot = e0 + e1;
      extOut[t] = etot > 0 ? e1 / etot : 0.5;
      const p0 = e0 * w0;
      const p1 = e1 * w1;
      const ptot = p0 + p1;
      qOut[t] = ptot > 0 ? p1 / ptot : 0.5;
    }
  }
  return true;
}

// Deterministic Soft-RRR (Relaxed Reflect-Reflect) projection respecting exact fixed cells.
function solveSoftRRR(
  p: Puzzle,
  fixedGrid: Uint8Array,
  maxIters: number,
  beta: number,
  temp: number,
  seed: number,
): Uint8Array | null {
  const W = p.width;
  const H = p.height;
  const N = W * H;
  const x = new Float64Array(N);
  let rng = ((seed * 2654435761) ^ 0x9e3779b9) >>> 0;
  if (rng === 0) rng = 1;
  for (let i = 0; i < N; i++) {
    if (fixedGrid[i] === FILLED) x[i] = 1;
    else if (fixedGrid[i] === EMPTY) x[i] = 0;
    else if (seed === 0) x[i] = 0.5;
    else {
      rng ^= rng << 13;
      rng ^= rng >>> 17;
      rng ^= rng << 5;
      x[i] = 0.5 + 0.06 * (((rng >>> 0) / 4294967296) * 2 - 1);
    }
  }

  const yA = new Float64Array(N);
  const yB = new Float64Array(N);
  const ref = new Float64Array(N);
  const cand = new Uint8Array(N);

  for (let it = 0; it < maxIters; it++) {
    // Row projection P_A(x)
    for (let r = 0; r < H; r++) {
      const off = r * W;
      for (let c = 0; c < W; c++) {
        lineCells[c] = fixedGrid[off + c];
        pInBuf[c] = x[off + c];
      }
      if (!weightedLineDP(p.rowDFA[r], W, lineCells, pInBuf, true, temp)) return null;
      for (let c = 0; c < W; c++) yA[off + c] = qOut[c];
    }
    for (let i = 0; i < N; i++) {
      cand[i] = fixedGrid[i] !== UNKNOWN ? fixedGrid[i] : yA[i] >= 0.5 ? FILLED : EMPTY;
    }
    if (verifySolution(p, cand)) return cand;

    for (let i = 0; i < N; i++) ref[i] = 2 * yA[i] - x[i];

    // Col projection P_B(2 yA - x)
    for (let c = 0; c < W; c++) {
      for (let r = 0; r < H; r++) {
        const idx = r * W + c;
        lineCells[r] = fixedGrid[idx];
        pInBuf[r] = ref[idx];
      }
      if (!weightedLineDP(p.colDFA[c], H, lineCells, pInBuf, true, temp)) return null;
      for (let r = 0; r < H; r++) yB[r * W + c] = qOut[r];
    }
    for (let i = 0; i < N; i++) {
      cand[i] = fixedGrid[i] !== UNKNOWN ? fixedGrid[i] : yB[i] >= 0.5 ? FILLED : EMPTY;
    }
    if (verifySolution(p, cand)) return cand;

    for (let i = 0; i < N; i++) {
      if (fixedGrid[i] === UNKNOWN) x[i] += beta * (yB[i] - yA[i]);
    }
  }
  return null;
}

function combineBelief(r: number, c: number): number {
  const b1 = r * c;
  const b0 = (1 - r) * (1 - c);
  return b1 + b0 > 0 ? b1 / (b1 + b0) : 0.5;
}

// Damped Belief Propagation for guiding deterministic branch-and-propagate DFS.
function runBP(
  p: Puzzle,
  grid: Uint8Array,
  iters: number,
  damp: number,
  msgR: Float64Array,
  msgC: Float64Array,
): { beliefs: Float64Array; solvedGrid: Uint8Array | null } | null {
  const W = p.width;
  const H = p.height;
  const N = W * H;
  const rounded = new Uint8Array(N);

  for (let it = 0; it < iters; it++) {
    let maxDiff = 0;
    for (let y = 0; y < H; y++) {
      const rowOff = y * W;
      let hasUnk = false;
      for (let x = 0; x < W; x++) {
        const idx = rowOff + x;
        const c = grid[idx];
        lineCells[x] = c;
        if (c === UNKNOWN) hasUnk = true;
        pInBuf[x] = msgC[idx];
      }
      if (!hasUnk) continue;
      if (!weightedLineDP(p.rowDFA[y], W, lineCells, pInBuf, false, 1)) return null;
      for (let x = 0; x < W; x++) {
        const idx = rowOff + x;
        if (grid[idx] !== UNKNOWN) continue;
        const nv = clampP(extOut[x]);
        const ov = msgR[idx];
        const up = ov + damp * (nv - ov);
        const d = Math.abs(up - ov);
        if (d > maxDiff) maxDiff = d;
        msgR[idx] = up;
      }
    }
    for (let x = 0; x < W; x++) {
      let hasUnk = false;
      for (let y = 0; y < H; y++) {
        const idx = y * W + x;
        const c = grid[idx];
        lineCells[y] = c;
        if (c === UNKNOWN) hasUnk = true;
        pInBuf[y] = msgR[idx];
      }
      if (!hasUnk) continue;
      if (!weightedLineDP(p.colDFA[x], H, lineCells, pInBuf, false, 1)) return null;
      for (let y = 0; y < H; y++) {
        const idx = y * W + x;
        if (grid[idx] !== UNKNOWN) continue;
        const nv = clampP(extOut[y]);
        const ov = msgC[idx];
        const up = ov + damp * (nv - ov);
        const d = Math.abs(up - ov);
        if (d > maxDiff) maxDiff = d;
        msgC[idx] = up;
      }
    }
    if ((it & 1) === 1 || it === iters - 1 || maxDiff < 1e-3) {
      for (let i = 0; i < N; i++) {
        const c = grid[i];
        rounded[i] = c !== UNKNOWN ? c : combineBelief(msgR[i], msgC[i]) >= 0.5 ? FILLED : EMPTY;
      }
      if (verifySolution(p, rounded)) return { beliefs: new Float64Array(0), solvedGrid: rounded };
      if (maxDiff < 1e-4) break;
    }
  }

  const beliefs = new Float64Array(N);
  for (let i = 0; i < N; i++) {
    const c = grid[i];
    beliefs[i] = c === FILLED ? 1 : c === EMPTY ? 0 : combineBelief(msgR[i], msgC[i]);
  }
  return { beliefs, solvedGrid: null };
}

function assignAndPropagate(
  p: Puzzle,
  grid: Uint8Array,
  idx: number,
  val: number,
): number {
  grid[idx] = val;
  const y = Math.floor(idx / p.width);
  const x = idx - y * p.width;
  const rDirty = new Uint8Array(p.height);
  const cDirty = new Uint8Array(p.width);
  rDirty[y] = 1;
  cDirty[x] = 1;
  return propagate(p, grid, rDirty, cDirty);
}

// Deterministic BP-guided branch-and-propagate search with fixed node budget.
function searchBranchPropagate(
  p: Puzzle,
  baseGrid: Uint8Array,
  rootIters: number,
  stepIters: number,
  damp: number,
  maxNodes: number,
  decimateBatch: number,
): Uint8Array | null {
  const N = p.width * p.height;
  let nodes = 0;

  function dfs(
    grid: Uint8Array,
    msgR: Float64Array,
    msgC: Float64Array,
    depth: number,
  ): Uint8Array | null {
    if (nodes >= maxNodes) return null;
    nodes++;

    const res = runBP(p, grid, depth === 0 ? rootIters : stepIters, damp, msgR, msgC);
    if (!res) return null;
    if (res.solvedGrid) return res.solvedGrid;
    const beliefs = res.beliefs;

    let bestIdx = -1;
    let bestConf = -1;
    let bestVal = FILLED;
    for (let i = 0; i < N; i++) {
      if (grid[i] !== UNKNOWN) continue;
      const b = beliefs[i];
      const conf = Math.abs(b - 0.5);
      if (conf > bestConf) {
        bestConf = conf;
        bestIdx = i;
        bestVal = b >= 0.5 ? FILLED : EMPTY;
      }
    }
    if (bestIdx < 0) return verifySolution(p, grid) ? grid : null;

    if (decimateBatch > 1) {
      const batch: { idx: number; val: number; conf: number }[] = [];
      for (let i = 0; i < N; i++) {
        if (grid[i] !== UNKNOWN) continue;
        const b = beliefs[i];
        const conf = Math.abs(b - 0.5);
        if (conf >= 0.47) batch.push({ idx: i, val: b >= 0.5 ? FILLED : EMPTY, conf });
      }
      if (batch.length >= 2) {
        batch.sort((a, b) => b.conf - a.conf || a.idx - b.idx);
        const take = Math.min(decimateBatch, batch.length);
        const nextGrid = grid.slice();
        const rDirty = new Uint8Array(p.height);
        const cDirty = new Uint8Array(p.width);
        for (let k = 0; k < take; k++) {
          const item = batch[k];
          nextGrid[item.idx] = item.val;
          const y = Math.floor(item.idx / p.width);
          rDirty[y] = 1;
          cDirty[item.idx - y * p.width] = 1;
        }
        const unk = propagate(p, nextGrid, rDirty, cDirty);
        if (unk === 0) {
          if (verifySolution(p, nextGrid)) return nextGrid;
        } else if (unk > 0) {
          const sol = dfs(nextGrid, msgR.slice(), msgC.slice(), depth + 1);
          if (sol) return sol;
        }
      }
    }

    for (let attempt = 0; attempt < 2; attempt++) {
      if (nodes >= maxNodes) return null;
      const val = attempt === 0 ? bestVal : bestVal === FILLED ? EMPTY : FILLED;
      const nextGrid = grid.slice();
      const unk = assignAndPropagate(p, nextGrid, bestIdx, val);
      if (unk < 0) continue;
      if (unk === 0) {
        if (verifySolution(p, nextGrid)) return nextGrid;
        continue;
      }
      const sol = dfs(nextGrid, msgR.slice(), msgC.slice(), depth + 1);
      if (sol) return sol;
    }
    return null;
  }

  return dfs(baseGrid.slice(), new Float64Array(N).fill(0.5), new Float64Array(N).fill(0.5), 0);
}

function solvePuzzle(p: Puzzle): Uint8Array {
  const N = p.width * p.height;
  const grid = new Uint8Array(N);

  // Step 1: Exact row/column constraint propagation to fixed point
  const unk = propagate(p, grid);
  if (unk === 0 && verifySolution(p, grid)) return grid;
  if (unk < 0) return grid;

  // Step 2: Fast deterministic Soft-RRR projection (respecting all deduced cells)
  const rrrSchedule: [number, number, number, number][] = [
    [600, 0.85, 6.0, 0],
    [600, 0.8, 5.5, 1],
    [600, 0.9, 7.0, 2],
  ];
  for (const [iters, beta, temp, seed] of rrrSchedule) {
    const sol = solveSoftRRR(p, grid, iters, beta, temp, seed);
    if (sol && verifySolution(p, sol)) return sol;
  }

  // Step 3: Deterministic BP-guided branch-and-propagate DFS
  const bpSchedule: [number, number, number, number, number][] = [
    [24, 5, 0.5, 120, 8],
    [28, 5, 0.35, 160, 4],
  ];
  for (const [ri, si, damp, maxNodes, batch] of bpSchedule) {
    const sol = searchBranchPropagate(p, grid, ri, si, damp, maxNodes, batch);
    if (sol && verifySolution(p, sol)) return sol;
  }

  // Step 4: Extended deterministic Soft-RRR restarts on remaining hard instances
  const freeGrid = new Uint8Array(N);
  for (let s = 0; s < 6; s++) {
    const base = s % 2 === 0 ? freeGrid : grid;
    const sol = solveSoftRRR(p, base, 900, 0.85 - (s % 3) * 0.05, 6.0 + (s % 2), s);
    if (sol && verifySolution(p, sol)) return sol;
  }

  return grid;
}

function formatGrid(p: Puzzle, grid: Uint8Array): string {
  const lines: string[] = [];
  for (let y = 0; y < p.height; y++) {
    let row = '';
    const off = y * p.width;
    for (let x = 0; x < p.width; x++) {
      row += grid[off + x] === FILLED ? '#' : '.';
    }
    lines.push(row);
  }
  return lines.join('\n') + '\n';
}

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

for (const id of readdirSync(I).sort()) {
  const text = readFileSync(join(I, id, 'puzzle.txt'), 'utf8');
  const puzzle = parsePuzzle(text);
  const sol = solvePuzzle(puzzle);
  const outDir = join(O, id);
  mkdirSync(outDir, { recursive: true, mode: 0o755 });
  try { chmodSync(outDir, 0o755); } catch {}
  const outFile = join(O, id, 'solution.txt');
  writeFileSync(outFile, formatGrid(puzzle, sol), { mode: 0o644 });
  try { chmodSync(outFile, 0o644); } catch {}
}
