# Source and proof notes for Inside a Radius

The lesson concerns the probability of being within a radius, F(b) = P(R ≤ b). For a ≥ 0 and real ν ≥ 1/2 the noncentral chi radius has 2ν degrees of freedom and shift a. Its square has noncentrality a². For positive u,v and 0<t<1, write w=(1−t)u+tv. The assertion is F(w) ≥ F(u)^(1−t) F(v)^t.

## Probability model

Let J have the Poisson law of mean a²/2. Conditional on J=j let X have a gamma law with shape ν+j and scale 2. Then F(b)=P(X≤b²)=1−Q_ν(a,b). This fixes the convention for the generalized Marcum Q function.

Write δ=ν−1/2. Take Z normal with mean a and variance 1, independent of G of gamma shape δ and scale 2. At δ=0 put G=0. The triangle drawn in the lesson represents R=√(Z²+G). To verify the law, put q=1+2s for s≥0. The Laplace transform from the mixture is q^(−ν) exp[(a²/2)(1/q−1)]. Completing the square gives E exp(−sZ²)=q^(−1/2) exp(−a²s/q). The factor from G is q^(−δ). The two transforms agree, so uniqueness gives X equal in distribution to Z²+G.

## A fully worked endpoint example

At ν=1/2 and a=1.5, R=|Z| and F(b)=Φ(b−1.5)−Φ(−b−1.5), where Φ is the standard normal CDF.

| Radius b | Standardized upper and lower limits | F(b) |
|---|---|---|
| 1 | −0.5 and −2.5 | 0.302327873400 |
| 2 | 0.5 and −3.5 | 0.691229832195 |
| 3 | 1.5 and −4.5 | 0.933189401058 |

For t=1/2 the endpoint geometric mean is 0.531158325833. The midpoint probability 0.691229832195 exceeds it. Arithmetic interpolation of squared thresholds would give (1+9)/2=5, corresponding to b=√5. Radius interpolation gives b=(1+3)/2=2.

## The two-dimensional argument

For δ>0 let Y=ln G. The substitution g=e^y gives the Jacobian e^y. Thus the joint log density of (Z,Y), up to a constant, is −(z−a)²/2+δy−e^y/2. All three summands are concave. The heatmap uses a=1.5 and ν=0.7, with lighter colors showing higher relative density. The axes show a bounded viewing window of an unbounded region.

Let A(b)={(z,y):z²+e^y≤b²}. F(b) is its probability. For b>0 membership is equivalent to both b−z>0 and b+z>0 and y≤ln(b−z)+ln(b+z). The right side is concave in (b,z). Its hypograph is convex in (b,z,y). Thus (1−t)A(u)+tA(v) is contained in A(w). Prékopa's measure inequality bounds the probability of the mixed set below by F(u)^(1−t) F(v)^t. Monotonicity under inclusion gives the result. For δ=0 the Gaussian density is log-concave and the mixed interval is exactly [−w,w], giving the same inequality.

The animated points are P=(−0.5,−0.5) at b=1 and Q=(2,1.5) at b=3. Their squared-radius expressions are 0.25+exp(−0.5)<1 and 4+exp(1.5)<9. Halfway the point is (0.75,0.5) at b=2: 0.5625+exp(0.5)<4. The proof establishes containment for all choices of the two points.

## Primary sources

- Yin Sun, Árpád Baricz and Shidong Zhou, *On the Monotonicity, Log-Concavity, and Tight Bounds of the Generalized Marcum and Nuttall Q-Functions* (2010), §IV-B, Conjecture 2, second assertion. Equations (7), (8) and (17) give the distribution conventions. https://arxiv.org/pdf/1003.2760#page=7
- H. Finner and M. Roters, *Log-concavity and inequalities for Chi-square, F and Beta distributions with applications in multiple comparisons* (1997), Theorem 3.4. The independent variable here is the squared threshold. https://www3.stat.sinica.edu.tw/statistica/oldpdf/A7n313.pdf#page=7
- Yaming Yu, *On Log-concavity of the Generalized Marcum Q Function* (2011), Corollary 1 and the first open case following Theorem 3. The range identified there is a>1 and 1/2≤ν<ν₀, where ν₀≈0.78449776. Theorem 1 concerns the upper tail. https://arxiv.org/pdf/1105.5762#page=1
- András Prékopa, *On logarithmic concave measures and functions* (1973), Theorem 2, p. 337. A log-concave density induces a log-concave measure. https://acta.bibl.u-szeged.hu/14411/1/math_034_335-343.pdf#page=3

## Reproduction and formal scope

The original discovery check used Lean 4.19.0 to type-check its series definition and verify convex combination closure of the log-roof region. The separate private audit's Audit822.lean and Verifier-report.md report a checked proof of the exact Poisson–gamma series inequality, including verification of the distribution identity and the needed integral inequality. Identification with Marcum's Bessel-integral notation uses the published identity. The present video reproduces the mathematical argument and the numerical illustration. No claim of historical priority is made.
