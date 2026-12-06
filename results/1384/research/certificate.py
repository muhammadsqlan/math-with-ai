"""Reproduce the two-cut certificate with the Python standard library."""
from itertools import product

A = "11111001111"
B = "00000000000"
C = "01111111111"
D = "00001110000"
QUARTERS = (A, B, C, D)
CUTS = ((A + B, C + D), (B + C, D + A))
WITNESSES = ("1111111110", "1111111111")


def positions(pattern, row):
    """Greedy match, returning positions through the first missing letter."""
    found = []
    for index, bit in enumerate(row):
        if len(found) == len(pattern):
            break
        if bit == pattern[len(found)]:
            found.append(index)
    return found


def fits(pattern, row):
    return len(positions(pattern, row)) == len(pattern)


def enumerate_halves(length, left, right):
    reverse_right = right[::-1]
    for letters in product("01", repeat=length):
        pattern = "".join(letters)
        if fits(pattern, left) and fits(pattern, reverse_right):
            yield pattern


def lcs_length(x, y):
    previous = [0] * (1 + len(y))
    for bit in x:
        current = [0]
        for j, other in enumerate(y, start=1):
            current.append(previous[j-1] + 1 if bit == other
                           else max(previous[j], current[-1]))
        previous = current
    return previous[-1]


def check():
    word = "".join(QUARTERS)
    assert all(len(s) == 11 for s in QUARTERS)
    assert word.count("0") == word.count("1") == 22
    for cut, (left, right) in enumerate(CUTS):
        ten = list(enumerate_halves(10, left, right))
        eleven = list(enumerate_halves(11, left, right))
        print(f"Cut {cut + 1}: {left} against {right[::-1]}")
        print("Length 10:", ten)
        print("Length 11:", eleven, "out of", 2**11)
        length = lcs_length(left, right[::-1])
        assert len(ten) == 3 and WITNESSES[cut] in ten and not eleven
        assert length == 10
        print("Exact aligned palindrome length:", 2 * length)


if __name__ == "__main__":
    check()
