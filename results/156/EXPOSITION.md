# Real zeros of a Fibonacci-word generating function

This exposition comes from the written explanation accompanying the research record.

Can the sum land on zero? Imagine a number line. Start at zero, take one step to the right, then add a quarter. Now move an eighth to the left. In eighths, the total is eight plus two minus one. That leaves nine eighths. Those three moves came from a string of just two letters. The string keeps growing. Could all its later leftward moves erase that positive start?

Grow a word from two letters

Start with a single a. At each round, replace every a by a followed by b. Replace every b by just a. One a gives a, b. Watch the two branches. Each child belongs to the next round. In the next round, the first letter makes a, b, and the second makes a. Read the children from left to right. You get a, b, a. Replace all three letters together. Now there are five. Another round gives eight. Every old row, starting with that first a, is the beginning of the next. So the letter at each position eventually stays put. Read those settled letters forever. This infinite string is the Fibonacci word.

Let the letters choose the powers

Number the places starting at zero. Call the position k. At an a, keep x to the power k. At a b, add zero. Place zero contributes one. Place one contributes zero. The next two letters are both a, so they contribute x squared and x cubed. The fifth and seventh powers are also kept. Continue through every letter. We call this infinite sum C sub a of x. Try x equal to negative one half. The square is one quarter. The cube is negative one eighth. This explains our opening walk. More terms still follow.

We work between minus one and one, with both endpoints open. The absolute values fit under a convergent geometric series. For nonnegative x, the first one already guarantees a positive total. For a negative input, write x as minus t. The number t lies between zero and one. Even positions contribute rightward, odd positions leftward, and b positions still contribute nothing.

Cut the word into growing blocks

A short label will help us compare many rounds. Call the single b block W zero, and call the single a block W one. To make each new block, put the latest block first and the previous one second. For instance, a, b, a joined to a, b gives the five-letter block. Write q sub n for the length of block W sub n. Lengths add when blocks join. Starting with one and one, we get two, three, five, eight, thirteen, and so on. Let P sub n be the sum of the kept powers in one block alone. In W three, the a's sit at zero and two. So P three is one plus x squared.

Repeat one block forever

Lay copies of that three-letter block end to end. The second copy starts three places later. Each of its contributions is multiplied by x cubed. The third copy brings another factor of x cubed. Factor out one plus x squared. What remains is one plus x cubed plus x to the sixth, and so on. Multiply that geometric sum by one minus x cubed. Every term after the first cancels. So the repeated block has value one plus x squared, divided by one minus x cubed. We call a repeated block's value H sub n. For a block of length q sub n, each new copy shifts by that many places. The same calculation gives this fraction.

How close is a repeated block? Line up the infinite word with the repeated block. From W one onward, the first whole block matches exactly. Only the tail can change the answer. At a single tail position, the coefficients differ by at most one. So the absolute error is at most the sum of all the remaining absolute powers of x. That tail starts at the block length. Its sum is the first omitted power in absolute value, divided by one minus the absolute value of x. Keep x fixed inside our interval. Longer blocks push the first possible error farther away, so the bound tends to zero. The values H sub n converge to the series we want.

Watch every third approximation

Here is a second example, with x equal to minus zero point nine seven. Start at H zero. Its block contains only b, so its value is exactly zero. Mark H three, then H six, then H nine. The first jump goes right, the second goes left, and the third goes right again. Look at the first two jumps together. The left jump gives back less than the right jump gained. We need to prove that pattern for every pair and every negative input in the interval. What changes when two blocks join?

Choose any whole number n, starting at zero. Call block W sub n the block U, and the next block V. Write u and v for their lengths. Call their sums of kept powers P and Q. Put V first, then U. Every power from U slides v places to the right. That multiplies P by x to the v. The joined block therefore has sum Q plus x to the v times P. Its length is u plus v. Call that length c. Track the part that survives subtraction Put the repeated values of V and U over a common denominator. Name the top of their difference E sub n. We will follow just that numerator.

Advance one round. The new pair is V, then V joined to U. Replace the two sums and their lengths in the very same numerator. Collect the terms carrying Q. Their coefficient is x to the c minus x to the v. Since c equals u plus v, that is minus x to the v times one minus x to the u. The P term carries x to the v times one minus x to the v. Factor out minus x to the v from the whole expression. Inside the brackets is exactly the old numerator. At the start, the b block contributes zero and the a block contributes one. Both lengths are one. This makes E zero equal to one minus x.

Each round adds one minus sign and adds v to the exponent. The exponent starts at zero, which is the initial c minus two. In the next round c also grows by v. So the exponent stays c minus two. After n rounds we therefore have minus one to the n, times x to the c minus two, times one minus x. This holds for every block index. Take three block indices in one jump Return to the two blocks U and V. Three indices beyond U is V followed by U followed by V. The three pieces start at zero, v, and c.

The two copies of Q give one plus x to the c times Q. The middle piece gives x to the v times P. Call the total length d. It equals c plus v. Now subtract the repeated value for U from the repeated value for all three pieces. Bring them to a common denominator. Follow the coefficient of P. That coefficient expands into four powers. Pair the first two terms and the last two, as shown. Both groups contain x to the v minus one. Both the P and Q terms now share one plus x to the c. Pull it out. The remaining bracket is E sub n again. This is why the three-step jump simplifies.

Where does the sign come from? Return to the lengths. Odd plus odd is even. Odd plus even is odd. After three places we have the starting pair of odd lengths again. The cycle repeats forever. Take n equal to three times j, where j counts our jumps starting at zero. The four successive lengths u, v, c, d are odd, odd, even, odd. Substitute negative t for x in the jump formula. The even exponent c minus two leaves a positive power. The two odd lengths in the denominator turn both minus signs into plus signs.

The only remaining sign is minus one to the n. Three times j has the same parity as j. So the jumps alternate. Call their positive sizes B sub j.

Rewrite the size of one jump

Alternating directions are only half the story. We also need shrinking sizes. Pull out one plus t divided by t squared. For fixed t, that factor never changes. Absorb the remaining t to the c into the denominator by dividing that denominator by t to the c. This subtracts c from each exponent. The four exponents were zero, u, d, and u plus d. Since u equals c minus v and d equals c plus v, their new positions are minus c, minus v, v, and c. Pair equal distances from zero. For any whole number m, write S sub m for the pair t to the minus m plus t to the m. Our denominator is S sub c plus S sub v.

Why does each jump shrink? For a small example take t equal to one half. The first pair totals two plus a half. The second totals four plus a quarter. The pair has grown. For the general case, subtract one pair from the next. Gather the two reciprocal powers and the two ordinary powers. They share a factor of one minus t. The other factor is a reciprocal, minus t to the m. The reciprocal is 1 divided by t raised to the power m + 1. It exceeds one, while the power being subtracted is at most one. Both factors are positive.

As j grows, the lengths c and v grow. One plus t to the c gets smaller. The denominator, a sum of two growing pairs, gets bigger. Their positive ratio must decrease strictly. So the first jump is larger than the second, the second larger than the third, and so on. This comparison holds even when t is extremely close to one.

Pair a gain with a smaller loss

Begin again at H zero, worth zero. The first pair of jumps gains B zero, then loses B one. Their difference is strictly positive. That landing point is H six. Each later pair does the same. Gain the even-indexed jump size, then give back the smaller odd-indexed size. H zero, H six, H twelve and the rest climb strictly upward. These approximations converge to the original sum. Every landing from H six onward stays at least as high as H six. Their limit is therefore strictly above zero.

We now have the whole claim. The zero-based Fibonacci series is positive at every real x strictly between minus one and one. At zero it equals one. The endpoints are outside the statement. There is one final indexing detail. If the first letter is numbered one, every exponent rises by one. The resulting series is x times our series. Its only real zero in this interval is zero itself. This proves Conjecture five point twelve in Generating Functions of Substitutions, and disproves the earlier infinite-zero conjecture for the one-based series. The two papers and their problem numbers are shown here.
