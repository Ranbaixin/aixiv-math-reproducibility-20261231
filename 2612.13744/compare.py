"""Compare both generated tables and the checks reported for the two endpoints."""
import hashlib
import json
from pathlib import Path

if not __debug__:
    raise SystemExit("Run with assertions enabled.")

ROOT = Path(__file__).resolve().parent
PRIMARY = ROOT / "primary"
INDEPENDENT = ROOT / "independent"


def load(path):
    return json.loads(path.read_bytes())


def compare_table(first, second, width, expected):
    """Check exact row order and every field, including both witness codes."""
    checksum = hashlib.sha256()
    count = 0
    with (PRIMARY / first).open("rb") as left, (INDEPENDENT / second).open("rb") as right:
        for i, (x, y) in enumerate(zip(left, right, strict=True)):
            assert x == y.replace(b"\t", b" "), (first, i)
            fields = x.split()
            assert len(fields) == width and int(fields[0]) == i, (first, i)
            checksum.update(x)
            count += 1
    assert count == 59475 and checksum.hexdigest() == expected, first
    print(first, count, checksum.hexdigest())


def compare_fixed_points():
    burnside = load(PRIMARY / "burnside-01.json")
    assert (burnside["main"], burnside["isotopy"]) == (59475, 351306)
    rows = (INDEPENDENT / "fixed.txt").read_text().splitlines()
    assert rows[-1] == "total 59475 351306 31104"
    assert len(rows) == 37 == len(burnside["counts"]) + 1
    for (p, q, value), row in zip(burnside["counts"], rows[:-1], strict=True):
        left, right, n = row.split()
        assert p == list(map(int, left)) and q == list(map(int, right))
        assert value == int(n), (p, q)


def check_graph_statistics():
    first = load(PRIMARY / "summary-01.json")
    second = load(INDEPENDENT / "fresh.json")
    assert len(first["distribution"]) == second["nDistinct"] == 1186
    assert first["marked"] == second["marked"]
    assert first["classTable"] == second["classes"]
    assert first["census"] == second["census"]
    for key, other, expected in (
        ("iso", "iso", 351306),
        ("weight", "normal", 47775744),
        ("transversals", "weightedN", 341700083712),
        ("disjointPairs", "weightedE", 457915013462016),
    ):
        assert first["totals"][key] == second["weighted"][other] == expected, key
    assert first["totals"]["main"] == second["total"] == 59475
    for key, other, i, j, low, high in (
        ("transversals", "n", 58012, 27383, 5901, 8514),
        ("pairs", "e", 58012, 27383, 6426978, 13404021),
        ("minDegree", "low", 58012, 27383, 1668, 2855),
        ("maxDegree", "high", 12890, 27383, 3662, 5446),
    ):
        assert first["extrema"][key + "_low"] == {"ids": [i], "value": str(low)}
        assert first["extrema"][key + "_high"] == {"ids": [j], "value": str(high)}
        assert second["summary"][other] == [i, j, low, high]
    sample = load(PRIMARY / "checked-02.json")
    assert [r["id"] for r in sample] == first["check"] == [
        3011, 3012, 3890, 12890, 27383, 53803, 58011, 58012
    ]
    for r in sample:
        assert r["stats"] == first["selected"][str(r["id"])][:6]
    markings = load(PRIMARY / "markings-01.json")
    assert sorted(r["id"] for r in markings) == [27383, 58012]
    endpoints = {r["row"]: r for r in second["endpoints"]}
    for r in markings:
        end = endpoints[r["id"]]
        assert len(r["orbit"]) == r["multiplicity"] == end["stabilizers"]
        assert [r["degree"]] * r["multiplicity"] == end["avoidance"]
        assert end["markedStabilizers"] == 1 and end["markedIsotopyClasses"] == 6


if __name__ == "__main__":
    compare_table(
        "class-01.txt", "independent-orbits.tsv", 17,
        "3256acb6db8f96e8a74f306accaba8f5d09aaa36bc71ff417261ebcbac3c5ea6",
    )
    compare_table(
        "census-01.txt", "independent-graphs.tsv", 18,
        "d460f3c9efc80b00c91209eabe673711904f6d8ac3c137c7d6a64fc09d598c6d",
    )
    compare_fixed_points()
    check_graph_statistics()
    print("Both censuses, fixed-point counts and endpoint checks agree.")
