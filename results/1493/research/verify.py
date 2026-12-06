"""Recompute each count directly from the bit string. Uses only Python's standard library."""
from collections import Counter
from pathlib import Path

BASE = Path(__file__).resolve().parent
HEX = "".join((BASE / "word.hex").read_text().split())
assert len(HEX) == 64
WORD = "".join(f"{int(digit, 16):04b}" for digit in HEX)

def windows(block, order):
    return [
        "".join(block[(start + offset) % len(block)] for offset in range(order))
        for start in range(len(block))
    ]

def audit():
    rows = []
    for order in range(1, 7):
        block_length = 4 * 2**order
        blocks = [WORD[start:start + block_length] for start in range(0, len(WORD), block_length)]
        patterns = [format(value, f"0{order}b") for value in range(2**order)]
        counts = []
        for block in blocks:
            histogram = Counter(windows(block, order))
            counts.extend(histogram[pattern] for pattern in patterns)
        rows.append((order, block_length, len(blocks), len(patterns), min(counts), max(counts)))
    return rows

ROWS = audit()
PAIRS = windows(WORD[:16], 2)
SIX = windows(WORD, 6)
assert len(WORD) == 256
assert WORD[128:] == WORD[:128][::-1].translate(str.maketrans("01", "10"))
assert all(row[-2:] == (4, 4) for row in ROWS)
assert (sum(row[2] for row in ROWS), sum(row[2]*row[3] for row in ROWS)) == (63, 384)
assert [i + 1 for i, pattern in enumerate(SIX) if pattern == "000000"] == [94, 95, 221, 222]
assert windows("0110",2) == ["01","11","10","00"]
assert Counter(PAIRS) == {"00":4,"01":4,"10":4,"11":4}

if __name__ == "__main__":
    print("order  bits/block  blocks  patterns/block  smallest  largest")
    for row in ROWS[::-1]:
        print("".join(f"{x:10}" for x in row))
    print("First 16 bits:", WORD[:16])
    print("Pairs in order:", " ".join(PAIRS))
    print("63 blocks and 384 local pattern counts verified.")
