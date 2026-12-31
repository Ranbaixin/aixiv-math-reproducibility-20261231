# Disjoint transversals in Latin squares of order eleven

Reproduction code for Xiao Yichen, [Disjoint transversals in Latin squares of order eleven with two subsquares of order five](https://aixiv.online/abs/2612.13744).

The census covers squares containing **at least two distinct subsquares of order five**. Each implementation starts from the normal form in the paper. Neither uses a downloaded catalogue or a precomputed table as input.

## Requirements

Use a fresh writable copy of this directory, a 64-bit Linux system with 64-bit `long`, GCC with C++20 support and Python 3.10 or later. The Python programs use only the standard library. The commands assume Bash, LF line endings and the indicated file names. Do not pass `-DNDEBUG` or Python's `-O`. The enumerators rely on assertions. The graph passes can take several minutes or longer.

## Reproduce both computations

Start in the directory containing this README. The two subshells use different directories. Run each once in a clean copy. Some output files are opened exclusively, so a second run in the same directory can fail.

```bash
set -euo pipefail
(
  cd primary
  python3 -IBS classes.py > class-01.txt
  python3 -IBS burnside.py > burnside-01.json
  g++ -std=c++17 -O3 count.cpp -o count
  ./count < class-01.txt > census-01.txt
  python3 -IBS summary.py > summary-01.json
  python3 -IBS check_examples.py census-01.txt \
    3011 3012 3890 12890 27383 53803 58011 58012 > checked-02.json
  python3 -IBS markings.py > markings-01.json
)
(
  cd independent
  g++ -std=c++20 -O3 orbitonly.cpp -o orbitonly
  g++ -std=c++20 -O3 graph.cpp -o graph
  g++ -std=c++20 -O3 fixed.cpp -o fixed
  ./orbitonly
  ./fixed > fixed.txt
  ./graph 0 59475 independent-graphs.tsv
  python3 -IBS verify.py
)
python3 -IBS compare.py
```

The primary generator groups the sign and slope parameters, then reduces the constants by translations. The second generator applies all 972 normalized transformations to each lexicographic representative. Its graph program regenerates the representatives internally. Its separate fixed-point count enumerates 31,104 group elements. The two implementations share the mathematical group action and the split into five and six rows for enumerating transversals.

The primary Python check traverses rows in reverse order for eight selected examples. For an additional direct pairwise check of all degrees at index 58012, run `./graph 58012 58012 sample.tsv` from `independent` after compilation. Equal endpoints select this single-example mode. The full command above uses the half-open interval [0, 59475).

## Expected results

The programs should find 47,775,744 normalized tuples, 59,475 main classes, 351,306 isotopy classes and 1,186 distinct numbers of transversals. Indices start at zero. Vertices of the disjointness graph are transversals, and edges are unordered disjoint pairs.

| Statistic | Minimum | Index | Maximum | Index |
| --- | ---: | ---: | ---: | ---: |
| Transversals | 5,901 | 58012 | 8,514 | 27383 |
| Disjoint pairs | 6,426,978 | 58012 | 13,404,021 | 27383 |
| Minimum vertex degree | 1,668 | 58012 | 2,855 | 27383 |
| Maximum vertex degree | 3,662 | 12890 | 5,446 | 27383 |

Three transversals of square 58012 attain degree 1,668. One transversal of square 27383 attains degree 5,446. The endpoint checks use a memoized avoidance count and the actions on the marked squares. The weighted totals are 341,700,083,712 transversals and 457,915,013,462,016 disjoint pairs.

`compare.py` compares all 17 fields of every representative and all 18 fields of every graph row, including the packed witnesses and nine ancillary counts. After replacing tabs in the second implementation's rows with single spaces, it expects these SHA-256 values.

| Table | SHA-256 |
| --- | --- |
| Representatives | `3256acb6db8f96e8a74f306accaba8f5d09aaa36bc71ff417261ebcbac3c5ea6` |
| Graphs | `d460f3c9efc80b00c91209eabe673711904f6d8ac3c137c7d6a64fc09d598c6d` |

The comparison also checks the fixed-point sums, weighted totals and extrema. The reference histogram in `summary.py` is used only as a consistency check. The main classes and graph statistics are computed before that check. Agreement tests the finite calculations. The mathematical reduction to the normal form and the equivalence of marked squares still rely on the paper's arguments. These programs provide no formal proof certificate.
