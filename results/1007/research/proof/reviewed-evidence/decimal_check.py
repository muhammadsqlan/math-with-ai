"""Exact rational enclosures for Chat 1007, using only the standard library."""
from decimal import Decimal, localcontext
from fractions import Fraction as F
from math import factorial

def sin_sum(t, n):
    return sum(((-1)**k * t**(2*k + 1) / factorial(2*k + 1)
                for k in range(n + 1)), F(0))

def cos_sum(t, n):
    return sum(((-1)**k * t**(2*k) / factorial(2*k)
                for k in range(n + 1)), F(0))

def g_sum(t, n):
    return sum(((-1)**(k + 1) * 2*k * t**(2*k + 1) / factorial(2*k + 1)
                for k in range(1, n + 1)), F(0))

def down(t, scale):
    return F((t.numerator * scale) // t.denominator, scale)

def up(t, scale):
    return -down(-t, scale)

def display(t):
    with localcontext() as ctx:
        ctx.prec = 55
        return str(Decimal(t.numerator) / Decimal(t.denominator))

r, s, d = F(449,100), F(2247,500), F(43,2000)
five = [g_sum(r,8), g_sum(s,9), (1 + s**2)*(8*d+2)**2,
        s*d/2, 5*r**2*d**3/96*(1-F(1,8000))]
assert five[0] > F(1,100) and five[1] < -F(1,1000)
assert five[2] < 100 and five[3] < F(1,20) and five[4] > F(1,100000)
print("Five rational left sides")
for value in five:
    print(display(value))

# These denominators and signs suffice for the alternating-series remainders.
# For g, the magnitude ratio after term k is t**2/(2*k*(2*k+3)).
xl = F("4.49340945790906417530788092728032208221558387229")
xu = xl + F(1, 10**47)
assert r < xl < xu < s and s*s < 2*2*(2*2+3)
assert g_sum(xl,40) > 0 > g_sum(xu,41)

# cos is increasing between pi and 3*pi/2. Even last terms here give
# upper bounds for cos, and odd ones give lower bounds. Round outwards.
scale = 10**42
cl = down((-10*cos_sum(xu,40)-2)/8, scale)
cu = up((-10*cos_sum(xl,41)-2)/8, scale)
zl = down(xl*cl/2, scale)
zu = up(xu*cu/2, scale)
assert 0 < cl < cu and 0 < zl < zu < F(1,20)
# sin is increasing on this small interval.
el = F(5,4) * (cl - 2*sin_sum(zu,20)/xl)
eu = F(5,4) * (cu - 2*sin_sum(zl,21)/xu)
intervals = [
    ("x", xl, xu),
    ("c6", cl, cu),
    ("c6 + rational increment", cl+F(1,100000), cu+F(1,100000)),
    ("epsilon-star", el, eu),
    ("c6 + epsilon-star", cl+el, cu+eu),
    ("strong minimum-scope coefficient", 15/(1-cl-el), 15/(1-cu-eu)),
]
assert F("0.0215520352640270717603") < intervals[2][1] < intervals[2][2] < F("0.0215520352640270717604")
assert F("0.00001051138864159293815") < el < eu < F("0.00001051138864159293816")
assert F("0.0215525466526686646985") < cl+el < cu+eu < F("0.0215525466526686646986")
print("Exact enclosure assertions passed. Decimal renderings of endpoints follow.")
for name, lower, upper in intervals:
    print(name, display(lower), display(upper))
