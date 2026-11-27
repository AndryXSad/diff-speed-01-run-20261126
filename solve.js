// Fast drop-in for makefun-diff 1.0.0.
//
// Same answers, same rule, less work per step. The design, from the rule's own
// description:
//
//   Lines. A text is cut after every "\n" (the only separator; a "\r" is part
//   of its line), and a last line with no "\n" is a line too. Two lines are
//   equal only when they are the same code units, newline or its absence
//   included.
//
//   The edit script. The common prefix of lines is kept, then the common
//   suffix of the lines left. Between them, Myers's greedy search from the
//   first lines: for d = 0, 1, 2, ... edits and each diagonal k = x - y from
//   -d to d in steps of 2, the furthest point a path of d edits reaches on k
//   is either one old line past the furthest (d-1)-point on diagonal k - 1
//   (a deletion) or one new line past the furthest (d-1)-point on diagonal
//   k + 1 (an insertion), whichever lies further into the old text, and the
//   deletion when both reach the same point; a move past the end of either
//   text is no candidate, and no edge diagonal is pruned. From that point the
//   path keeps every line equal in both texts as far as it can. The first
//   path to reach the ends of both texts is the script.
//
//   The patch. A first line "makefun-diff/1 old=<N> new=<M> hunks=<H>
//   deleted=<D> inserted=<I>", then each hunk: a line "@ <os> <ol> <ns>
//   <nl>", then one line per line it covers: "=" and the line for a kept
//   line, "-" for a deleted one, "+" for an inserted one. Each run of
//   changes between two kept lines lists its deletions, then its insertions.
//   A hunk holds every change run with up to 3 kept lines before and after
//   it, and two runs with at most 6 kept lines between them share a hunk.
//   A line that ends its file without a newline is written with one and
//   followed by a line "%". Identical texts are the first line alone.
//
// Speed comes from four choices, none of which changes an answer:
//
//   1. Lines are interned: every distinct line string becomes one small
//      integer id, so every comparison in the search is an integer compare
//      on typed arrays instead of a string compare.
//   2. The search keeps no object per step. It stores one integer per
//      (d, k) visited -- the furthest old position reached on that diagonal
//      after its run of equal lines -- in a single flat Int32Array, snapshot
//      d starting at index d*d (the snapshots before it hold d*d entries:
//      sum_{i<d} (2i+1) = d*d). The path is recovered afterwards by walking
//      those snapshots back with the same choice rule the forward search
//      used, so the recovered script is the forward search's own script.
//   3. A diagonal with no path holds a sentinel so large it fails both
//      end-of-text checks by construction, so the loop needs no "no path"
//      test; the two edge diagonals are handled outside the inner loop, and
//      the insertion candidate of one k is the deletion candidate of the
//      next, so each step reads one frontier value instead of two.
//   4. The two line-id arrays are padded with distinct sentinels (-1 and
//      -2, never a real id), so the run of equal lines needs no bounds
//      checks: it stops at either text's end because the sentinels differ.

const KEEP = 0;
const DELETE = 1;
const INSERT = 2;

/** A diagonal with no path: so large it fails both end checks by construction. */
const BIG = 0x3fffffff;

/**
 * A text's lines, each with its "\n" (the last one without, when the text
 * does not end in one), interned to integer ids through `intern`.
 * Returns [strings, ids] where ids[i] is the id of strings[i].
 */
function tokenize(text, intern) {
  const strings = [];
  const ids = [];
  let start = 0;
  for (;;) {
    const nl = text.indexOf('\n', start);
    if (nl === -1) {
      if (start < text.length) {
        const s = text.slice(start);
        strings.push(s);
        ids.push(intern(s));
      }
      break;
    }
    const s = text.slice(start, nl + 1);
    strings.push(s);
    ids.push(intern(s));
    start = nl + 1;
  }
  return [strings, Int32Array.from(ids)];
}

/**
 * The runs of the edit script of A into B (both Int32Array of interned line
 * ids, already prefix- and suffix-trimmed): [{ kind, count }], in order.
 * kind is KEEP, DELETE or INSERT.
 */
function editRuns(A, B) {
  const n = A.length;
  const m = B.length;
  // Pad with distinct sentinels so the run of equal lines needs no bounds checks.
  const Ap = new Int32Array(n + 1);
  Ap.set(A);
  Ap[n] = -1;
  const Bp = new Int32Array(m + 1);
  Bp.set(B);
  Bp[m] = -2;

  // Flat store of one V snapshot per d, snapshot d starting at d*d and holding
  // 2d+1 entries, diagonal k at index d*d + k + d. Pre-sized for the edit
  // distances this competition's cases carry, grown by doubling past that.
  let flat = new Int32Array(4500 * 4500);
  const ensure = (need) => {
    if (need <= flat.length) return;
    let cap = flat.length;
    while (cap < need) cap *= 2;
    const next = new Int32Array(cap);
    next.set(flat);
    flat = next;
  };

  // d = 0: one path, no old line consumed yet, then its run of equal lines.
  let x = -1;
  let y = -1;
  while (Ap[x + 1] === Bp[y + 1]) {
    x++;
    y++;
  }
  flat[0] = x;
  if (x + 1 >= n && y + 1 >= m) return [];
  let D = -1;
  let kEnd = n - m;

  for (let d = 1; d <= n + m; d++) {
    ensure(d * d + 2 * d + 1);
    const F = flat;
    const cb = d * d + d; // this snapshot's index of diagonal k is cb + k
    const pb = (d - 1) * (d - 1) + (d - 1); // previous snapshot's is pb + k
    let done = false;
    // k = -d: only the insertion candidate (from k+1 = -(d-1)).
    {
      const k = -d;
      const add = F[pb + k + 1];
      if (add - k < m) {
        x = add;
        y = x - k;
        while (Ap[x + 1] === Bp[y + 1]) {
          x++;
          y++;
        }
        F[cb + k] = x;
        if (x + 1 >= n && y + 1 >= m) {
          D = d;
          kEnd = k;
          done = true;
        }
      } else F[cb + k] = BIG;
    }
    if (!done) {
      // Interior k: both candidates in range. The edge step above read
      // V_{d-1}[-(d-1)] as its insertion candidate; that is the deletion
      // candidate for the first interior k, and in general one step's
      // insertion candidate is the next step's deletion candidate.
      let add = F[pb - d + 1];
      for (let k = -d + 2; k <= d - 2; k += 2) {
        const rem = add;
        const addNext = F[pb + k + 1];
        const canRemove = rem + 1 < n;
        const canAdd = addNext - k < m;
        if (!canRemove && !canAdd) {
          F[cb + k] = BIG;
          add = addNext;
          continue;
        }
        // Furthest into the old text wins; the deletion wins a tie.
        const byDeletion = canRemove ? rem + 1 : -2;
        const byInsertion = canAdd ? addNext : -2;
        x = byDeletion >= byInsertion ? rem + 1 : addNext;
        y = x - k;
        while (Ap[x + 1] === Bp[y + 1]) {
          x++;
          y++;
        }
        F[cb + k] = x;
        if (x + 1 >= n && y + 1 >= m) {
          D = d;
          kEnd = k;
          done = true;
          break;
        }
        add = addNext;
      }
    }
    if (!done) {
      // k = d: only the deletion candidate (from k-1 = d-1).
      const k = d;
      const rem = F[pb + k - 1];
      if (rem + 1 < n) {
        x = rem + 1;
        y = x - k;
        while (Ap[x + 1] === Bp[y + 1]) {
          x++;
          y++;
        }
        F[cb + k] = x;
        if (x + 1 >= n && y + 1 >= m) {
          D = d;
          kEnd = k;
          done = true;
        }
      } else F[cb + k] = BIG;
    }
    if (done) break;
  }
  if (D === -1) throw new Error('makefun-diff: the search ended without reaching both ends');

  // Walk the snapshots back from (D, kEnd), re-applying the forward
  // choice rule at each step, and collect the script in reverse.
  const rev = [];
  const pushRev = (kind, count) => {
    const last = rev[rev.length - 1];
    if (last !== undefined && last.kind === kind) last.count += count;
    else rev.push({ kind, count });
  };
  let d = D;
  let k = kEnd;
  while (d > 0) {
    const curX = flat[d * d + d + k];
    const pb = (d - 1) * (d - 1) + (d - 1);
    const rem = k - 1 >= -(d - 1) ? flat[pb + k - 1] : BIG;
    const add = k + 1 <= d - 1 ? flat[pb + k + 1] : BIG;
    const canRemove = rem + 1 < n;
    const canAdd = add - k < m;
    const byDeletion = canRemove ? rem + 1 : -2;
    const byInsertion = canAdd ? add : -2;
    let x0;
    let prevK;
    let kind;
    if (byDeletion >= byInsertion) {
      x0 = rem + 1;
      prevK = k - 1;
      kind = DELETE;
    } else {
      x0 = add;
      prevK = k + 1;
      kind = INSERT;
    }
    if (curX > x0) pushRev(KEEP, curX - x0);
    pushRev(kind, 1);
    d--;
    k = prevK;
  }
  // The d = 0 run of equal lines, from no line consumed.
  const x0 = flat[0];
  if (x0 >= 0) pushRev(KEEP, x0 + 1);
  rev.reverse();
  return rev;
}

/** A line as the patch writes it: its op, the line, a newline, and "%" on a line of its own when it had none. */
function written(op, line) {
  return line.endsWith('\n') ? op + line : op + line + '\n%\n';
}

/** makefun-diff 1.0.0's answer for one case's input: its patch of { old, new }. */
export function run(input) {
  if (input === null || typeof input !== 'object' || typeof input.old !== 'string' || typeof input.new !== 'string') {
    throw new TypeError('makefun-diff: the input is { old, new }, two strings');
  }
  const ids = new Map();
  const intern = (s) => {
    let id = ids.get(s);
    if (id === undefined) {
      id = ids.size;
      ids.set(s, id);
    }
    return id;
  };
  const [a, A] = tokenize(input.old, intern);
  const [b, B] = tokenize(input.new, intern);
  const n = A.length;
  const m = B.length;

  // The common prefix, then the common suffix of what is left.
  let prefix = 0;
  while (prefix < n && prefix < m && A[prefix] === B[prefix]) prefix++;
  let suffix = 0;
  while (suffix < n - prefix && suffix < m - prefix && A[n - 1 - suffix] === B[m - 1 - suffix]) suffix++;

  const runs = [];
  if (prefix > 0) runs.push({ kind: KEEP, count: prefix });
  runs.push(...editRuns(A.subarray(prefix, n - suffix), B.subarray(prefix, m - suffix)));
  if (suffix > 0) runs.push({ kind: KEEP, count: suffix });

  // The change runs: each a stretch of deletions and insertions between two kept lines, at old line o and new line p.
  const changes = [];
  let o = 0;
  let p = 0;
  let deleted = 0;
  let inserted = 0;
  for (const r of runs) {
    if (r.kind === KEEP) {
      o += r.count;
      p += r.count;
      continue;
    }
    let c = changes[changes.length - 1];
    if (c === undefined || c.o + c.dels !== o || c.p + c.ins !== p) {
      c = { o, p, dels: 0, ins: 0 };
      changes.push(c);
    }
    if (r.kind === DELETE) {
      c.dels += r.count;
      o += r.count;
      deleted += r.count;
    } else {
      c.ins += r.count;
      p += r.count;
      inserted += r.count;
    }
  }

  // The hunks: change runs at most 2 * 3 kept lines apart share one.
  const hunks = [];
  for (const c of changes) {
    const h = hunks[hunks.length - 1];
    const prev = h !== undefined ? h[h.length - 1] : undefined;
    if (prev !== undefined && c.o - (prev.o + prev.dels) <= 6) h.push(c);
    else hunks.push([c]);
  }
  const out = [`makefun-diff/1 old=${n} new=${m} hunks=${hunks.length} deleted=${deleted} inserted=${inserted}\n`];
  for (const h of hunks) {
    const first = h[0];
    const last = h[h.length - 1];
    const oldStart = Math.max(0, first.o - 3);
    const newStart = first.p - (first.o - oldStart);
    const after = Math.min(3, n - (last.o + last.dels));
    const oldEnd = last.o + last.dels + after;
    const newEnd = last.p + last.ins + after;
    out.push(`@ ${oldStart + 1} ${oldEnd - oldStart} ${newStart + 1} ${newEnd - newStart}\n`);
    let at = oldStart;
    for (const c of h) {
      for (; at < c.o; at++) out.push(written('=', a[at]));
      for (let i = 0; i < c.dels; i++) out.push(written('-', a[c.o + i]));
      for (let i = 0; i < c.ins; i++) out.push(written('+', b[c.p + i]));
      at = c.o + c.dels;
    }
    for (; at < oldEnd; at++) out.push(written('=', a[at]));
  }
  return out.join('');
}
