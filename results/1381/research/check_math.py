"""Reproduce the three displayed coefficients by counting perfect completions."""
from math import comb, factorial


def perfect(left, right):
    if min(left, right) < 0 or right < left or (right - left) % 2:
        return 0
    pairs = (right - left) // 2
    return factorial(right) // (2**pairs * factorial(pairs))


def by_uncovered_set(k):
    uncovered = 289 - 2 * k
    choices = comb(62, uncovered) * perfect(62 - uncovered, 227)
    if uncovered == 1:
        choices += 227 * perfect(62, 226)
    return choices


def main():
    c = perfect(57, 227)
    assert c > 0
    assert perfect(59, 227) == 170 * c
    assert perfect(61, 227) == 168 * 170 * c
    assert 227 * perfect(62, 226) == 166 * perfect(61, 227)

    raw_counts = [by_uncovered_set(k) for k in (142, 143, 144)]
    multipliers = [
        comb(62, 5),
        comb(62, 3) * 170,
        (62 + 166) * 168 * 170,
    ]
    assert raw_counts == [n * c for n in multipliers]
    assert multipliers == [6471002, 6429400, 6511680]
    assert raw_counts[0] > raw_counts[1] < raw_counts[2]
    for k, n in zip((142, 143, 144), multipliers):
        print(f"m_{k} / C = {n:,}")


if __name__ == "__main__":
    main()
