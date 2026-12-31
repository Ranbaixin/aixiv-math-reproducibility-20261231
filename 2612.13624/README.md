# A small-deficit inequality for inscribed triangles

Supplement to Xiao Yichen, [A support bound for inscribed triangles and two sharp stability exponents](https://aixiv.online/abs/2612.13624).

**Scope limited to Theorem 1 of the earlier short note.** The declaration `MX0017.Paper.free` in [FreePaper.lean](FreePaper.lean) takes a compact convex body with nonempty interior, normalized first and second moments and a unit direction. Its support deficit δ must satisfy 0 ≤ δ ≤ 1/1000. The conclusion gives a bound on the area loss of a largest inscribed triangle and two bounds on a covering ratio.

The file does not establish the sharp curve of the longer article, the equality classification, subsequent expansion terms or either stability exponent. The arguments for those results are in the article. The name of the declaration is retained to make comparison with the original source possible.

## Checking the file

Use Lean 4.36.0 and a prepared [Mathlib checkout](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) at commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` with the dependencies pinned by that checkout and its imports built. In a clean, isolated copy of that environment, put the unchanged file in the Mathlib root and run

```sh
set -e
printf '%s  FreePaper.lean\n' 084b2f929c8533ac8240fcd2563e3386efd85ada0a6feda75100e603ef83ed0d | sha256sum --check
lake env lean --version
lake env lean FreePaper.lean
```

Inspect the assumptions and the complete conclusion of the final declaration. Elaboration alone cannot verify the correspondence with a paper or substitute for a separate kernel and axiom audit. This directory contains the source only.
