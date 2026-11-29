"""Compare the executable Lean algorithm against direct, per-seed replay."""
from collections import Counter
from pathlib import Path
import random
import subprocess

ROOT = Path(__file__).resolve().parents[1]
RNG = random.Random(1129102)


def traces(rows, lo, hi, horizon):
    modulus = len(rows)
    result = []
    for x in range(lo, hi + 1):
        orbit = [x]
        for _ in range(horizon):
            quotient, residue = divmod(x, modulus)
            row = rows[residue]
            if row is None:
                break
            coefficient, offset = row
            x = coefficient * quotient + offset
            orbit.append(x)
        result.append(orbit)
    return result


def brute(orbits, horizon, lower, upper):
    exact = sum(horizon < len(xs) and lower <= xs[horizon] <= upper for xs in orbits)
    by_time = sum(any(lower <= x <= upper for x in xs) for xs in orbits)
    return exact, by_time


def random_rows(family):
    if family == "reciprocal":
        modulus = RNG.choice([2, 3, 4, 5, 6, 8, 9, 10, 12])
        live = [modulus // d for d in (1, 2, 3, 5) if modulus % d == 0]
    elif family in {"base 2", "base 3"}:
        base = int(family[-1])
        modulus = RNG.choice([m for m in range(1, 13) if m % base == 0])
        live = [modulus * base**k for k in range(3)]
        live += [modulus // base**k for k in (1, 2) if modulus % base**k == 0]
    else:
        modulus = RNG.randint(1, 12)
        live = list(range(1, 2 * modulus + 1))
    return [None if draw == 0 else (0 if draw == 1 else RNG.choice(live), RNG.randrange(18))
            for draw in (RNG.randrange(10) for _ in range(modulus))]


def sample(family, require_nontrivial):
    while True:
        rows = random_rows(family)
        lo = RNG.randrange(24)
        hi = lo + RNG.randint(12, 75)
        horizon = RNG.randrange(11)
        orbits = traces(rows, lo, hi, horizon)
        final = [xs[-1] for xs in orbits if len(xs) == horizon + 1]
        if require_nontrivial and not final:
            continue
        a = max(0, RNG.choice(final) - RNG.randrange(4)) if final else RNG.randrange(50)
        b = a + RNG.randrange(18)
        exact, by_time = brute(orbits, horizon, a, b)
        if not require_nontrivial or (0 < exact < len(orbits) and 0 < by_time < len(orbits)):
            return family, rows, (lo, hi, horizon, a, b)


def encode(rows, query):
    fields = [len(rows), *query]
    for row in rows:
        fields.extend((0, 0, 0) if row is None else (1, *row))
    return " ".join(map(str, fields))


def main():
    cases = []
    for family, count in [("reciprocal", 240), ("base 2", 100), ("base 3", 100), ("general", 80)]:
        cases.extend(sample(family, i < 3 * count // 4) for i in range(count))

    six = [(3, 0), (6, 5), (3, 1), (2, 1), (3, 2), (6, 6)]
    cases.extend(("modified six-row", six, query) for query in [
        (0, 2000, 12, 10, 50), (500, 5000, 20, 1, 100), (1000, 8000, 15, 200, 600),
        (0, 3000, 18, 7, 19), (20, 500, 6, 23, 40), (27, 1300, 5, 44, 71),
    ])
    cases += [
        ("edge", [(0, 1), None], (0, 3, t, 1, 1)) for t in range(3)
    ] + [
        ("edge", [(1, 0)], (9, 8, 0, 0, 100)),
        ("edge", [(1, 0)], (0, 40, 4, 18, 16)),
        ("edge", [(1, 0)], (0, 2**70, 2, 2**69, 2**70)),
    ]
    input_text = "\n".join(encode(rows, query) for _, rows, query in cases) + "\n"
    result = subprocess.run(
        ["lake", "--no-cache", "env", "lean", "-j1", "--run", "tests/Crosscheck.lean"],
        cwd=ROOT, input=input_text, text=True, check=True, stdout=subprocess.PIPE,
    )
    lines = result.stdout.splitlines()
    assert len(lines) == len(cases), (len(cases), result.stdout)

    totals = Counter()
    nontrivial = Counter()
    peak = [0, 0]
    for (family, rows, query), line in zip(cases, lines, strict=True):
        lo, hi, t, a, b = query
        exact, by_time, peak_exact, peak_by_time = map(int, line.split())
        if hi > 2**64:
            expected = (2**69 + 1, 2**69 + 1)
        else:
            expected = brute(traces(rows, lo, hi, t), t, a, b)
        assert (exact, by_time) == expected, (family, rows, query, line, expected)
        totals[family] += 1
        if 0 < exact < hi - lo + 1 and 0 < by_time < hi - lo + 1:
            nontrivial[family] += 1
        if family == "modified six-row":
            peak[0] = max(peak[0], peak_exact)
            peak[1] = max(peak[1], peak_by_time)
            print(f"six-row {query}: counts {exact}, {by_time}; peak layers {peak_exact}, {peak_by_time}")
    required = ("reciprocal", "base 2", "base 3")
    random_total = sum(totals[name] for name in required)
    both = sum(nontrivial[name] for name in required)
    assert random_total >= 300 and 2 * both >= random_total
    print(f"All {len(cases)} comparisons passed.")
    for family in totals:
        print(f"{family}: {totals[family]} queries, {nontrivial[family]} nontrivial in both modes")
    print(f"Reciprocal and one-base queries: {both}/{random_total} nontrivial in both modes")
    print(f"Six-row peak exact/by-time layer sizes: {peak[0]}, {peak[1]}")


if __name__ == "__main__":
    main()
