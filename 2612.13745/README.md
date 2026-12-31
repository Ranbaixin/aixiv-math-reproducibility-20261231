# Extending pairs of cells in Latin squares of order eleven

Finite computations for [aiXiv 2612.13745](https://aixiv.online/abs/2612.13745).
Fix a subsquare of order five and a transversal meeting it in five cells.
Among the 100 legal pairs in that subsquare, E counts distinct pairs covered
by at least one transversal disjoint from the marked one. A pair counts once
even when several transversals cover it.

## Reproduction

Use Python 3.10 or later and a recent Node.js with CommonJS support.
The reference versions are CPython 3.14.10 and Node.js 26.13.1. Only standard
libraries are needed. Copy the seven `.py` and seven `.cjs` files together
into a fresh writable directory. Run the commands there in a POSIX shell.
No network, downloaded datasets or precomputed results are needed.

Keep LF line endings and Python assertions enabled. Some stages check the
SHA-256 of earlier files, including `cut_boards.py`. Preserve the output names
and bytes exactly. If a command fails, stop and check its inputs. The last
search is CPU intensive. Allow time for a full enumeration.

The two short examples can also run on their own.

```sh
set -e
python3 -IBS example34.py > example34-01.json
node square.cjs > square-01.json
```

Expect `extends = 34` and `disjoint = 1864` in the first file and
`extend = 55` and `total = 1240` in the second.

Run the common-partition checks and the cyclic calculation in this order.

```sh
set -e
python3 -IBS signed_five.py > five-01.json
python3 -IBS cut_boards.py > cut-boards-01.json
python3 -IBS layer_four.py > layer-four-01.json
python3 -IBS equality34.py > equality34-01.json
python3 -IBS canonical34.py > canonical-01.json
python3 -IBS check_translation.py > translation.json
```

Run the search without a common partition and the spectrum checks as follows.
`spectrum.cjs` can also run independently.

```sh
set -e
node front.cjs > front-01.json
node filter-02.cjs > filter-02.json
node finish-02.cjs > finish-02.json
node markings.cjs > markings-01.json
node spectrum.cjs > spectrum-01.json
node alternate.cjs > alternate-01.json
```

## Expected checks

| Outside permutations | Minimum E | Marked isotopy classes at equality | Marked main classes at equality | Attained E, inclusive |
|---|---:|---:|---:|---|
| Cyclic | 31 | 12 | 2 | 31–68 and 73–82 |
| Noncyclic with a common partition | 34 | 2,340 | 390 | 34–68, 72 and 74–82 |
| No common partition | 55 | 9 | 3 | 55–100 |

- `translation.json` gives eight normalized equality assignments. Four
  have 1,644 disjoint transversals and four have 1,764. The paper explains
  the conversion to marked classes.
- Compare `result.markedIsotopy` and `result.markedMain` in
  `equality34-01.json` with `computed.isotopy` and `computed.main` in
  `canonical-01.json`.
- In `front-01.json`, expect 9,408 boards and 9,412 pair classes.
  In `filter-02.json`, expect `total = 4490452` and `left = 115`.
  In `finish-02.json`, the 38 groups give a maximum of 45 failures,
  hence E = 55. The 16 arrays in `markings-01.json` give nine oriented
  classes and three main classes.
- `alternate.cjs` performs its search before reading `markings-01.json`.
  It compares the canonical words from its 132 arrays with those from
  the first search. Both lists of distinct words must agree.
- `spectrum-01.json` contains 48, 45 and 46 witness records in `checks`,
  in table order. Each record includes E, parameters, rows, a transversal
  count, a subsquare count and a multiplicity profile. The 139 records
  illustrate attainability. With a unique subsquare the combined range is
  31–100. With three subsquares it is 72–82.

These programs reproduce the finite tests. The mathematical reductions,
coverage arguments and interpretation of class counts are in the paper.
The examples alone cannot establish exclusions. No formal proof certificate
is supplied.
