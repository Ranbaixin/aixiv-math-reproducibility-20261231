# Mathematical reproducibility files

Xiao Yichen · [ORCID 0009-0004-8474-7298](https://orcid.org/0009-0004-8474-7298)

This read-only snapshot accompanies five preprints. Each directory has a guide to the inputs, processing steps, expected results and limits of the checks. The papers describe the mathematical reductions. OpenAI Codex assisted with the code and documentation. The linked records describe AI contributions to each paper.

| Paper | Files and coverage |
| --- | --- |
| [Inscribed triangles](https://aixiv.online/abs/2612.13624) | [Lean source](2612.13624/) for Theorem 1 of the earlier short note only |
| [Flow coefficients with one exceptional vertex](https://aixiv.online/abs/2612.13750) | [Finite comparisons](2612.13750/) for 665,942 length lists and 1,696 allocations |
| [Pairs of cells in Latin squares](https://aixiv.online/abs/2612.13745) | [Enumeration, examples and spectrum](2612.13745/) |
| [Disjoint transversals](https://aixiv.online/abs/2612.13744) | [Two computations and comparison](2612.13744/) for 59,475 main classes, as discussed in version 2 |
| [Pairs in overlapping subsquares](https://aixiv.online/abs/2612.13747) | [Local checks and distribution](2612.13747/) over 576³ normalized parameter triples |

## Using the snapshot

From the root of a checkout with LF line endings, verify the files with `sha256sum --check SHA256SUMS`. The list covers all the other tracked files. Read the relevant guide before running any code. Use a separate clean working directory per reproduction, keep assertions enabled and allow for the cost of the full enumerations. The programs use their own generated intermediate files. The source for each paper can be used independently of the other four directories.

The CC BY 4.0 notices on the papers concern the manuscripts. This snapshot grants no separate software license.
