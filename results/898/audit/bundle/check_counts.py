"""Independent finite checks using only the Python standard library."""
from itertools import product


def parity_counts(pattern, length):
    counts = [0, 0]
    for letters in product("01", repeat=length):
        word = "".join(letters)
        if pattern not in word:
            counts[word.count("1") % 2] += 1
    return tuple(counts)


def sign(word):
    return (-1) ** word.count("1")


def signed_coefficients(pattern, max_length):
    size = len(pattern)
    denominator = {
        j: sign(pattern[size - j :])
        for j in range(size + 1)
        if pattern[j:] == pattern[: size - j]
    }
    result = []
    for n in range(max_length + 1):
        numerator = denominator.get(n, 0) - (sign(pattern) if n == size else 0)
        past = sum(value * result[n - j] for j, value in denominator.items() if 0 < j <= n)
        result.append(numerator - past)
    return result


def main():
    checks = 0
    for size in range(1, 7):
        for letters in product("01", repeat=size):
            pattern = "".join(letters)
            predicted = signed_coefficients(pattern, 12)
            for n, signed_count in enumerate(predicted):
                even, odd = parity_counts(pattern, n)
                assert signed_count == even - odd, (pattern, n)
                checks += 1
    print(f"{checks} signed coefficients agree across all 126 patterns of lengths 1 through 6")
    expected = {11: (588, 590), 12: (1099, 1100), 13: (2053, 2052), 16: (13352, 13352)}
    for n, pair in expected.items():
        actual = parity_counts("0110", n)
        assert actual == pair
        print(f"0110 length {n}: even {actual[0]}, odd {actual[1]}, difference {actual[0]-actual[1]}")


if __name__ == "__main__":
    main()
