"""Validate only the movie's fixed illustrative example."""
from math import comb
from fractions import Fraction
host = "110000100011010010101110011110110"
n = 5
windows = [host[i:i+n] for i in range(len(host)-n+1)]
missing = {format(i,"05b") for i in range(32)} - set(windows)
assert len(host)==33 and len(windows)==len(set(windows))==29
assert missing == {"00000","01100","11111"}
assert (10*2**n-56, comb(32,3)) == (264,4960)
assert Fraction(264,4960)==Fraction(33,620)
print("33 bits, 29 distinct windows; omissions", *sorted(missing))
