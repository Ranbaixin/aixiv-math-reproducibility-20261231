# Rank-four flow coefficient comparisons

This directory contains the projected-coefficient verification program for [Sharp flow coefficient bounds for graphs with one exceptional vertex](https://aixiv.online/abs/2612.13750), by Xiao Yichen. It reproduces the finite comparisons in the section “Small orders and the tie” and checks the finite starting values used for larger orders.

## Run

Use a recent Node.js runtime with ES2022 support. The reference runtime is Node.js 26.13.1. The program requires no packages, network connection or input files. From this directory, choose a fresh output filename and run

```sh
node projected.cjs > result.json
```

A failed check throws an error and gives a nonzero exit status. On success, the script prints a single JSON object. To compare the entire output, use the following optional command on systems with GNU coreutils.

```sh
printf '%s  result.json\n' ccd3f222a2260be486162ecf8d1e3e0992997348fd408e91f94a839ab12ef346 | sha256sum --check
```

The digest includes a final line feed. The public entry point adds aggregate assertions and prints the original result object.

## Expected results

| Check | Range of N | Expected count |
|---|---|---:|
| Admissible labeled length lists across K, P, A, B and D | 11–20 | 665,942 |
| Handled by the short-cycle bound | 11–20 | 493,903 |
| Remaining lists evaluated by polynomial expansion | 11–20 | 172,039 |
| Ties on K, including the reference placements | 11–20 | 130 |
| Ties on P, all at N = 11 | 11–20 | 6 |
| Ordered allocations for separated components | 11–25 | 1,696 |

The first three counts appear as `enumerated`, `shorter` and `full`. Each row of `tight` gives the order parameter N, kernel, admissible count, expanded count, tie count and least strictly positive constant difference among expanded cases. A null minimum means no such case occurred. For every tie the code also compares the full polynomials. A, B and D have no ties.

For each N, `separation` lists the rank patterns 13, 22, 112 and 1111. Each entry gives the pattern, allocation count and least difference at x = 1 before projection, or null for an empty group. Summing the counts over all orders and patterns gives 1,696. The script checks nonnegative projected coefficients, a positive projected constant and strict inequality at x = 1 for every allocation.

## Scope

The program constructs the five labeled kernels and compares point recursion with edge-subset enumeration for each nonempty deletion mask. It computes the path expansion, enumerates positive edge lengths, and excludes a parallel pair with both lengths one. Polynomial arrays start at the constant coefficient. The comparison discards the three lowest coefficients and shifts down by three powers **before** substituting x = 1 + z. The script uses JavaScript integer-valued numbers and checks coefficient arrays for safe integers during normalization.

The mathematical reduction to these cases and the arguments for general orders remain in the paper. This program covers the projected checks for the fourth bound only. The separate rank-four diagnostic at x = 1 through N = 23, other auxiliary experiments and formal proof checking are outside its scope.
