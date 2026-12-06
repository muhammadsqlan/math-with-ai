# A forty-four-letter counterexample for balanced words

These mathematical notes accompany the original research record.

## Reproduce the certificate

Run `python certificate.py`. It uses only the Python standard library. The input consists of the four clockwise quarters

For each cut the program checks that a proposed half-word appears in the left side and in the reversal of the right side. Taking the earliest possible occurrence of each bit succeeds whenever an embedding exists. By induction on the matched prefix, the greedy matched position is no later than the corresponding position in any other embedding.

| Cut | Left row | Right row before reversal | Length-10 half-words that fit both | Length-11 half-words that fit both |
|---|---|---|---|---|
| First | AB | CD | 0011100000, 1110011110, 1111111110 | None out of 2,048 |
| Second | BC | DA | 0000000000, 0011111111, 1111111111 | None out of 2,048 |

Any longer half-word contains an 11-letter prefix. On each cut, a matching half of length 10 supplies exactly 20 letters after reflection. An independent longest-common-subsequence dynamic program checks both maxima too.
