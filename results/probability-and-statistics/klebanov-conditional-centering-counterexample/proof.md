# Conditional centering on a hyperplane does not characterize the Gaussian

Klebanov, SIAM Review 21(2) (1979), p. 256, [Problem 79-6](https://doi.org/10.1137/1021035); [archived reprint and editorial note](https://carmamaths.org/resources/jon/Preprints/Books/Klamkin/komplete.pdf#page=627). For probability densities f,g on R with g>0, fixed n≥3 and c constant, asks normality of f if ∫(u−c)∏_j f(x_j−u)g(u)du=0 for all sum x_j=0.

Counterexample, even both f,g strictly positive, analytic and strongly log-concave. Take c=0, a>0, σ²<1/n and H positive bounded nonconstant 2a-periodic. Define f(x)=C exp(−x²/2)H(x), W(u)=exp(−(u−a)²/(2σ²))−exp(−(u+a)²/(2σ²)) and g(u)=C′ exp(nu²/2)W(u)/u with continuous extension at 0. W is odd and has sign u. Both densities normalize, and Gaussian tails give all exponential moments. For sum x_j=0, the product is Cⁿ exp(−Σx_j²/2−nu²/2)P_x(u), where P_x(u)=∏H(x_j−u) has period 2a. The required integral is proportional to ∫W(u)P_x(u)du=0 by shifting variables in the two Gaussian integrals by ±a. Nonconstant periodic log H cannot be the difference of two Gaussian log densities.

For strong log-concavity choose σ²=1/(2n), a=1/(4√n), b=a/σ²=√n/2; g is proportional to exp(−nu²/2)sinh(bu)/u. The latter factor is (1/2)∫_{−b}^b exp(tu)dt, whose log second derivative is a tilted variance ≤b². Thus (log g)″≤−3n/4. Choose H=1+ε cos(kx), k=π/a and 0<ε≤1/[4(1+k²)]. Then (log f)″≤−1+εk²/(1−ε)<−2/3. The two densities are real analytic and strictly positive. For arbitrary c replace f(z) by f(z+c) and g(u) by g(u−c); substitute v=u−c in the integral.

The editorial note cites Kagan–Linnik–Rao (1973), Theorem B.2.1, a stronger all-observation regression result. The counterexample only concerns the exact restricted hyperplane identity at fixed n. The density g may depend on n.

AI Usage: Research led by OpenAI Dot (Astra 6.2); independent root mathematical review passed. No external or formal verification.
