# Extending pairs in overlapping Latin subsquares of order five

Computational checks for Xiao Yichen's [aiXiv 2612.13747](https://aixiv.online/abs/2612.13747).

The square has order 11 and at least two subsquares of order 5. Mark one subsquare and a transversal meeting it in five cells. The statistic `E` counts unordered compatible pairs of unmarked cells in that subsquare which extend to at least one transversal disjoint from the marked one. Each pair contributes at most once.

## Run the checks

Use CPython 3.10 or newer with the standard library. The commands below use a POSIX shell and LF line endings. Run them from this directory. They copy just the six programs into a fresh directory and generate all intermediate files there. No downloads or input datasets are needed. Keep assertions enabled. The scripts use isolated mode, and two check the exact bytes of the first JSON file.

```sh
(
    set -eu
    work=$(mktemp -d)
    cp all_relations.py boxes.py exceptions.py spectrum.py compressed.py uniform_short.py "$work/"
    cd "$work"
    printf 'Results in %s\n' "$PWD"
    python3 -IBS all_relations.py > relations-01.json
    python3 -IBS exceptions.py
    python3 -IBS boxes.py > boxes-01.json
    python3 -IBS spectrum.py > spectrum-01.json
    python3 -IBS compressed.py > compressed-01.json
    python3 -IBS uniform_short.py > uniform-short-01.json
    python3 -IBS - <<'PY'
import json
from pathlib import Path
def read(name):
    return json.loads(Path(name + '-01.json').read_bytes())
local, direct, grouped, short = map(read, ('boxes', 'spectrum', 'compressed', 'uniform-short'))
for key, checks, failures in [('QY', 1990656, 2304), ('YY', 124416, 144),
                              ('SS', 373248, 0), ('XZ', 5971968, 60)]:
    row = local['cases'][key]
    assert (row['cases'], row['failure']) == (checks, failures)
counts = direct['counts']
assert grouped['agrees'] and grouped['counts'] == counts
assert direct['checks'] == sum(counts.values()) == 576**3
assert set(map(int, counts)) == set(range(72, 83))
assert counts['72'] == 31104 and counts['73'] == 48
assert direct['always'] == 56 and len(short['signs']) == 16
assert short['equal73'] == grouped['equal']['73'] == 24
print('Normalized parameter triples by E', counts)
PY
)
```

An assertion failure or a nonzero exit status interrupts the run. The first file, `relations-01.json`, has expected SHA-256 `f36bc0d42d8ad50a056e29a2e53e0909e3846bcd45e62bb809600a34ad190eb5`. Keep stdout separate from stderr when redirecting JSON.

## What the programs count

Section 3 has 72, 288 and 24 possible records on a link with one, two and three surviving noncore labels, respectively. The program `all_relations.py` represents each local relation by 20 bit masks. It detects a failure when the three relations have no closed walk of length three in the prescribed order. The tests in `exceptions.py` compare the full failure lists with the formulas from Sections 4–6. The inverse permutations in `boxes.py` give a second way to enumerate the failures.

| Key | Link types | Local triples | Failures |
| --- | --- | ---: | ---: |
| QY | 232 | 1,990,656 | 2,304 |
| YY | 131 | 124,416 | 144 |
| SS | 111 | 373,248 | 0 |
| XZ | 212 | 5,971,968 | 60 |

The next two programs count normalized triples. `spectrum.py` lifts the local failures to parameter choices for the full square. `compressed.py` groups cases by slope patterns and checks the resulting distribution against that lift. In Section 8, `uniform_short.py` checks the 16 sign rows and the last choices for equal slopes. Its 24 choices giving 73 refer to a single constant slope string.

Across all 576³ = 191,102,976 normalized triples, the expected counts at 72 and 73 are 31,104 and 48. Both attain the proportions in Theorem 1 after applying the common labeling factor. The computation uses the paper's normal form and reduction to local tests. It does not enumerate every labelled Latin square directly, certify that reduction formally or cover the case of a unique subsquare of order 5.
