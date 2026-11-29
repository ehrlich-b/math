"""Replay the finite survival matrices and compute their exact binary ranks."""

from math import comb


def run(value, credit, rounds):
    for _ in range(rounds):
        if value & 1:
            if credit == 0:
                return None
            credit -= 1
        else:
            credit += 2
        value = 3 * value // 2
    return value, credit


def binary_rank(rows):
    pivots = {}
    for row in rows:
        while row:
            pivot = row.bit_length() - 1
            if pivot not in pivots:
                pivots[pivot] = row
                break
            row ^= pivots[pivot]
    return len(pivots)


def ranks(k):
    h = 2 * k + 1
    width = 1 << h
    mask = width - 1
    stride = 3**k
    prefixes = [run(r, 0, k) for r in range(1 << k)]
    suffix = bytearray(run(x, k // 2, h) is not None for x in range(width))
    half = width // 2
    assert suffix[:half] != suffix[half:]

    selected = [prefix[0] for prefix in prefixes if prefix and prefix[1] == k // 2]
    # Each binary coefficient occupies one bit of its own byte. The remaining
    # seven bits are zero, so integer XOR is still binary row addition.
    selected_rows = [
        int.from_bytes(bytes(suffix[(shift + stride * q) & mask] for q in range(width)), "little")
        for shift in selected
    ]
    selected_rank = binary_rank(selected_rows)
    assert selected_rank == len(selected)
    assert k * selected_rank >= comb(k, k // 2)
    if k == 8:
        return selected_rank, len(selected), None

    horizon = k + h
    leading = 1 << horizon
    full_rows = [
        int.from_bytes(
            bytes(run(leading + r + (q << k), 0, horizon) is not None for q in range(width)),
            "little",
        )
        for r in range(1 << k)
    ]
    assert selected_rows == [
        row for row, prefix in zip(full_rows, prefixes) if prefix and prefix[1] == k // 2
    ]
    return selected_rank, len(selected), binary_rank(full_rows)


if __name__ == "__main__":
    print("k  selected rank/count  full rank")
    for k, expected in {2: (1, 1, 2), 4: (3, 3, 7), 6: (9, 9, 28), 8: (31, 31, None)}.items():
        observed = ranks(k)
        print(f"{k}  {observed[0]}/{observed[1]}                  {observed[2] or '—'}")
        assert observed == expected, (k, observed, expected)
