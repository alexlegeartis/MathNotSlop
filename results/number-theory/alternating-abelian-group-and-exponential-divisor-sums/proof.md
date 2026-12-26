# Alternating sums for abelian-group counts and exponential divisors

Original: László Tóth, *Alternating sums concerning multiplicative arithmetic functions*, Journal of Integer Sequences 20 (2017), Article 17.2.1, arXiv:1608.00795v2. Open Problem 38, journal p. 28, https://cs.uwaterloo.ca/journals/JIS/VOL20/Toth/toth25.pdf#page=28 asks for an estimate of sum (49), alternating reciprocal of the number a(n) of abelian groups of order n, up to isomorphism. Open Problem 55, journal p. 36, https://cs.uwaterloo.ca/journals/JIS/VOL20/Toth/toth25.pdf#page=36 asks to investigate both the ordinary and reciprocal alternating exponential divisor sums. The source gives the limiting main coefficient for the first two relevant cases (ordinary exponential divisor and reciprocal abelian count) but no quantitative alternating estimate. Here we give all three asymptotic formulas with explicit constants and error terms. This is separate from OP44 and the unitary-totient reciprocal conjecture.

Let P(a) be the partition number and τ(a) the ordinary divisor count. The multiplicative functions a(n) and τ^(e)(n) are determined by a(p^j)=P(j), τ^(e)(p^j)=τ(j), j≥1. All functions take value 1 at n=1. For a finite prime set Q write t_Q(n)=2·1_{gcd(n,∏Q)=1}−1. Alternating signs correspond to Q={2}.

**Theorem 1 (reciprocal sums).** For f=1/a or f=1/τ^(e), define
F_p(s)=1+Σ_{j≥1}f(p^j)p^{-js},
D_f=∏_p(1−p^{-1})F_p(1).
Then, for every fixed finite Q,
Σ_{n≤x} t_Q(n) f(n)=D_f(2∏_{q∈Q}F_q(1)^{-1}−1)x+O_Q(√x/√log(2x)).
In particular this estimates exactly the alternating sum in OP38 and the reciprocal sum in OP55. It matches the ordinary reciprocal abelian-group error cited by Tóth (De Koninck–Ivić 1980 Theorem 1.3), without assuming any estimate on inverse power-series coefficients.

Proof. Put h=f*μ, so f=1*h. For both functions we have f(p)=1, f(p²)=1/2 and 0<f(p^j)≤1 for all j. Consequently h(p)=0, h(p²)=−1/2, and |h(p^j)|≤1 for j≥3. The nonnegative multiplicative |h| has Dirichlet series
Σ_{n≥1}|h(n)|n^{-s}=ζ(2s)^{1/2}G(s),
where G(s)=∏_p (1−p^{-2s})^{1/2}(1+1/(2p^{2s})+Σ_{j≥3}|h(p^j)|p^{-js}).
The quadratic coefficients cancel, so the Dirichlet coefficients g(n) of G(s) satisfy Σ |g(n)|n^{-σ}<∞ for every σ>1/3. Indeed the absolute coefficient mass of each local factor other than its constant term is O_σ(p^{-3σ}), by multiplying the uniformly convergent binomial series and the bounded-coefficient geometric tail. This is an ordinary absolute Euler-product assertion.
Let d_{1/2}(m) denote the nonnegative coefficients of ζ(s)^{1/2}; the classical Selberg–Delange estimate gives Σ_{m≤y} d_{1/2}(m)≪y/√log(2y), e.g. Tenenbaum, Introduction to Analytic and Probabilistic Number Theory, 3rd ed. (2015), II.5, or Delange's positive-coefficient Tauberian theorem DOI 10.24033/asens.1023. Taking coefficients yields
Σ_{n≤x}|h(n)| ≤ Σ_{d≤x}|g(d)| Σ_{m≤√(x/d)} d_{1/2}(m).
For d≤√x, this is at most O(√x/√log(2x))Σ|g(d)|/√d, a convergent constant. For d>√x, bound the inner sum by O(√(x/d)) and use any fixed 1/3<σ<1/2:
Σ_{d>√x}|g(d)|/√d ≤ x^{-(1/2−σ)/2} Σ |g(d)|d^{-σ}.
Thus the entire sum of |h| is O(√x/√log(2x)). Partial summation gives Σ_{d>x}|h(d)|/d≪x^{-1/2}/√log(2x).

For fixed Q let P=∏Q. Elementary inclusion-exclusion gives for y≥1
#{m≤y:gcd(m,P)=1}=c_Q y+O_Q(1), c_Q=∏_{q∈Q}(1−1/q).
Convolve:
Σ_{n≤x,(n,P)=1} f(n)
=Σ_{d≤x,(d,P)=1} h(d) #{m≤x/d:(m,P)=1}
=c_Q x Σ_{(d,P)=1} h(d)/d+O_Q(√x/√log(2x)).
The infinite sum is absolutely convergent and the Euler factors satisfy Σ_{j≥0}h(p^j)p^{-j}=(1−1/p)F_p(1). Therefore the main coefficient c_Q times the product over p∉Q equals D_f∏_{q∈Q} F_q(1)^{-1}. Subtracting the unrestricted case from twice the coprime case gives the theorem. ∎

**Theorem 2 (direct exponential divisor sum).** Let F_p(s)=1+Σ_{j≥1}τ(j)p^{-js} and define
H(s)=∏_p (1−p^{-s})(1−p^{-2s})F_p(s),
A_1=ζ(2)H(1), A_2=ζ(1/2)H(1/2).
For every finite Q and ε>0,
Σ_{n≤x} t_Q(n) τ^(e)(n)=
A_1(2∏_{q∈Q} F_q(1)^{-1}−1)x
+A_2(2∏_{q∈Q} F_q(1/2)^{-1}−1)√x
+O_{Q,ε}(x^{θ+ε}), θ=1057/4785.
This gives a two-term asymptotic for the other sum in OP55, at the same error exponent as the ordinary asymptotic quoted in Tóth's source. No claim is made to a new asymmetric-divisor exponent.

Proof. Let d(1,2;n)=#{(u,v) positive integers:uv²=n}, whose Dirichlet series is ζ(s)ζ(2s). The local coefficients at p^j are floor(j/2)+1, matching τ(j) for j=1,2,3,4 (both 1 at j=0). Thus H(s) above is an absolutely convergent Euler-product Dirichlet series for Re s>1/5: the local coefficient difference starts at degree five and τ(j)≤j for j≥1. More explicitly multiplying by (1−t)(1−t²) cancels t through t⁴, and the remaining coefficients have polynomial growth independent of p. With finite Q, form
H_Q(s)=∏_{p∉Q}(1−p^{-s})(1−p^{-2s})F_p(s)∏_{q∈Q}(1−q^{-s})(1−q^{-2s}).
It has the same absolute convergence range. Then the coprime restriction of τ^(e) has Dirichlet series ζ(s)ζ(2s)H_Q(s). Let h_Q(n) be the coefficients of H_Q.
The classical estimate
Σ_{n≤y} d(1,2;n)=ζ(2)y+ζ(1/2)√y+O_ε(y^{θ+ε})
is the asymmetric divisor bound cited explicitly by Tóth (2017), pp35–36, attributed to S. W. Graham and G. Kolesnik, *On the difference between consecutive squarefree integers*, Acta Arithmetica 49 (1988), 435–447, Theorem 1, DOI 10.4064/aa-49-5-435-447. The ordinary exponential-divisor factorization and corresponding estimates are credited to J. Wu (1995), *Problème de diviseurs exponentiels et entiers exponentiellement sans facteur carré*, JTNB7, 133–141, reference [41] of Tóth. We only need the quoted exponent, not an optimal current one. 
Convolving with h_Q, the error is O_{Q,ε}(x^{θ+ε}) since θ>1/5 and Σ|h_Q(n)|n^{−(θ+ε)}<∞. Extending the two main coefficient sums from d≤x to infinity causes errors bounded by O(x^u) with any u∈(1/5,θ), using absolute convergence at u. Thus
Σ_{n≤x,(n,∏Q)=1} τ^(e)(n)=ζ(2)H_Q(1)x+ζ(1/2)H_Q(1/2)√x+O_{Q,ε}(x^{θ+ε}).
At both s=1 and s=1/2 the local F_q(s) are finite and positive; by definition H_Q(s)=H(s)∏_{q∈Q}F_q(s)^{-1}. Twice the coprime sum minus the unrestricted sum proves the theorem. ∎

**Prior and scope:** The whole questions OP38 and OP55 are explicitly about alternating sums, not the ordinary estimates that were already known or the classical d(1,2) error bound. Our proofs combine elementary multiplicative convolution and known asymptotic tools; their novelty is the specific parity/coprime formulas and quantified alternating error terms, not new Selberg–Delange theory or new divisor bounds. Related Rimer Zurita, *Generalized Alternating Sums of Multiplicative Arithmetic Functions*, JIS23 (2020) Article20.10.4 is restricted to various named functions but does not treat the reciprocal abelian-group or exponential-divisor cases. OEIS A379359–A379360 (2024) records the ordinary abelian reciprocal estimate and the source citation; indexed exact OP38/55 searches reveal no explicit existing alternating formulas. Direct complete archive/main/LTS checks underway. No prize; if published, these are two source questions in one note, not three independent notes.

Priority completed: Current MathNotSlop main READMe 794,029 characters, exact source and topic filters empty. Complete Left to Solve feed 91,229 records; no exact source, exponential divisor function or reciprocal abelian alternating terms. Direct aiXiv and ProbXiv search results under all four exact topical phrases are unrelated. Earlier source-id query gives zero. Indexed literature search found ordinary abelian reciprocal estimate and ordinary exponential-divisor factorization (both credited), no direct alternating results. This is a conservative application of classical tools to exactly posed original questions, not a foundational improvement. If root approves a note, one note with two source keys, and no new count for previously established ordinary means or power-series estimates.

EulerSolve complete research catalogue directly checked: no exact source identifier or topical hits for the two questions. Independent root mathematical review checked both original questions, the absolute Euler factor and Selberg–Delange estimate, convolution tails, degree-four cancellation and asymmetric divisor transfer. The method is a classical-tool application to these particular questions, not a new error exponent.
