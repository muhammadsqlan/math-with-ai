# Nine fixed weighings for an alternating coin

This exposition comes from the written explanation accompanying the research record.

The alternating coin: exactly 326 candidates in nine weighings

The alternating coin

How many coins can you test if one of them changes weight each time it goes on the scale? Every ordinary coin has the same weight. The special coin alternates between that weight and a lighter one. Leave it on the table, and its state stays put. Put it on a pan, and it switches state after that weighing. We label the coins and choose all nine weighings in advance. Each pan gets the same number of coins. Nobody tells us which state comes first. We only have to name the coin. The exact limit is 326.

One coin, two possible readings

A tilt tells us which pan is lighter. Write L for left, R for right, and a dash for balance. Here is coin 50 from the actual schedule. It goes on a pan in rounds 1, 3, 6, 7 and 9. Suppose it starts light. Its first, third and fifth appearances tip the scale. Watch rounds 1, 6 and 9. Start it at normal weight instead. Now its second and fourth appearances tilt the scale, in rounds 3 and 7. Notice how the two rows take turns. Between two tilts in one row there is exactly one tilt in the other.

Both strings have to point to coin 50. If a different coin could give either string, we could not tell them apart. How many readings are possible? After a tilt the special coin is normal. The next round balances whether the coin is on the scale or off it. That leaves just five readings for two rounds. One has no tilt. The other four have one tilt. To count a longer string, look at its end. A final balance can follow any allowed shorter string. A final tilt needs a balance just before it.

Attach that pair to a string two rounds shorter, choosing left or right. Repeat that count up to nine rounds. 341 end with balance. Twice 171 end with a tilt. That makes 683.

The first shortage

A nine-round reading with five tilts has just one possible pattern. It must tilt in every odd-numbered round. What can its partner look like? The coin must be weighed in each gap. The partner tilts in rounds 2, 4, 6 and 8. Each tilt can point left or right. Five tilts give 32 signed readings, but the four partner tilts give only 16. Every used reading needs its own partner. At least 16 of those 32 readings must therefore go unused.

A second, separate shortage

Now look for four tilts, including the very first and last rounds. This is a different family of readings. The middle two must lie between rounds 3 and 7, with a space between them. Here are all six choices. Each pattern has four left-or-right choices to make. Six patterns times sixteen directions gives 96 readings. Its partner needs exactly one tilt in each gap. That's three tilts, all strictly inside the two endpoints. There are ten ways to choose three non-neighboring interior rounds.

Watch the choices grouped by their first round. Three tilts have eight direction strings. So there are at most 80 partners for 96 readings. Another 16 go unused.

Why 327 cannot work

The missing readings in the first group have five tilts. Those in the second have four. We can add the losses. Of the 683 readings, at least 32 go unused. That leaves at most 651 for identifying coins. Every coin that touches a pan gives two different readings. The earliest appearance tips the scale in just one starting state. One coin can stay off for all nine rounds and use just one reading. A second such coin would give the very same answer. Even with that saving, 327 coins need at least 653 readings.

Only 651 are available. So 326 is the most we can hope for.

How a schedule reaches 326

Can we reach that ceiling? Look at coins 2 and 172. In round one they sit on opposite pans, then swap in round nine. If coin 2 is special, we see left lighter in round one, or right lighter in round nine. Coin 172 gives the reversed directions. To build the full schedule, pair each reading with its mirror, obtained by swapping left and right. Link two mirror pairs when their tilt positions take turns. Taking one reading from each makes a possible coin itinerary. The search links pairs in loops.

Each pair supplies one reading to the next link and its mirror to the previous link. Those two readings put a coin on opposite pans at every marked round. Over each loop the pan counts cancel. The loops supply 325 coins. A last coin stays off the scale. The editable source includes every row of the resulting schedule.

Check both starting states

Read down each column and count the coins on each side. Here are all nine counts. The pans match in every round. Play every row twice, once for each starting state. All 652 trials give 651 different readings. Only the coin that stays off repeats its own reading. Every reading points to exactly one label. That proves 326 is attainable.

Exactly 326 in nine weighings

Tanya Khovanova and Konstantin Knop studied these changing coins. Their upper bound gives 334 at nine weighings. The second shortage tightens the bound to 326. The explicit schedule reaches it, and both sides were checked in Lean. This settles nine fixed weighings in the unknown-start model. The exact capacity for an arbitrary number of weighings remains open.

Prior work

Tanya Khovanova and Konstantin Knop, Coins that Change Their Weights, section 4.3. https://arxiv.org/html/1611.09201v1#S4.SS3
