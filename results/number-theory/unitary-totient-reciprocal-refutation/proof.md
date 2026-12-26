# A reciprocal unitary-totient conjecture is false, but its intended error bound holds

Original: László Tóth, *Alternating sums concerning multiplicative arithmetic functions*, Journal of Integer Sequences 20 (2017), Article 17.2.1, arXiv:1608.00795v2. Primary https://cs.uwaterloo.ca/journals/JIS/VOL20/Toth/toth25.pdf#page=31, arXiv https://arxiv.org/pdf/1608.00795v2#page=27. Open Problem 44 p. 31 (journal) asks to prove b_ν=O(2^{-ν}) for the coefficients of the reciprocal of A(z)=1+Σ_{ν≥1} z^ν/(2^ν−1). If true, it would improve the alternating reciprocal unitary Euler function sum (53) to O(x^{-1}(log x)^{8/3}) error. We refute the coefficient conjecture by an exact asymptotic and independently establish a stronger intended error bound.

**Theorem 1.** There is a unique r∈(0,1) solving
1/(1+r)=Σ_{j≥1} r/(2^j+r).
If A(z)^{-1}=Σ_{ν≥0} b_ν z^ν, then for every R∈(r,1)
b_ν = C(-1/(2r))^ν + O_R((2R)^{-ν}),
where C=(r Σ_{j≥0}2^j/(2^j+r)^2)^{-1}>0. In particular b_ν is not O(2^{-ν}). Numerical illustrations only: r≈0.714253254, 1/(2r)≈0.700031813, C≈1.37928795.

Proof. Geometric expansion gives for |w|<1
F(w)=A(2w)=1+Σ_{ν≥1} w^ν/(1−2^{-ν}) = 1+Σ_{j≥0} w/(2^j−w)
=1/(1−w)+Σ_{j≥1} w/(2^j−w).
Normal convergence of the j-series holds on compact sets avoiding its positive poles, since the terms are O_K(2^{-j}) there. In particular the expression extends meromorphically to a neighborhood of the closed unit disk, with its only pole there at 1.
For w with Im w>0, the summand w/(a−w) with a=2^j has imaginary part a Im(w)/|a−w|²>0. Hence F cannot vanish off the real axis in the unit disk; similarly for the lower half-plane. For 0≤w<1, F(w)>0. On the negative real ray, let w=−t with 0≤t≤1:
F(−t)=1/(1+t)−Σ_{j≥1} t/(2^j+t).
This is strictly decreasing, continuous, equal to 1 at t=0, and at t=1 at most 1/2−1/3−1/5=−1/30<0. Hence the unique root is −r with 0<r<1; it is simple, since termwise differentiation gives F'(−r)=Σ_{j≥0}2^j/(2^j+r)^2>0. Thus
G(w)=1/F(w)−1/[F'(-r)(w+r)]
is holomorphic throughout |w|<1. For R∈(r,1) Cauchy's coefficient estimate gives [w^ν]G=O_R(R^{-ν}). Also [w^ν](w+r)^{-1}=r^{-1}(-r^{-1})^ν, whereas [w^ν]1/F=2^ν b_ν. Divide by 2^ν to obtain the displayed asymptotic, proving the refutation. ∎

**Theorem 2.** Let φ*(n) be the multiplicative unitary Euler function φ*(p^a)=p^a−1 (a≥1), φ*(1)=1. Then
Σ_{n≤x} (-1)^{n−1}/φ*(n)=T log x+U+O(x^{-1}(log(2x))²),
with explicit constants T,U below. This is stronger than the intended O(x^{-1}(log x)^{8/3}) error in Open Problem 44, despite its false coefficient hypothesis.

In fact the same bound holds for the sum-of-unitary-divisors function σ*(p^a)=p^a+1, and for every fixed finite set Q of primes with the sign t_Q(n)=1 if n is prime to P=∏_{q∈Q}q and −1 otherwise. The proof uses a direct Möbius convolution, not reciprocal local power series.

Proof. For either multiplicative function f(n)=1/φ*(n) or f(n)=1/σ*(n), set g(n)=nf(n), h=g*μ (Dirichlet convolution with the Möbius function). Thus g=1*h and f(n)=n^{-1}Σ_{d|n}h(d). For each prime p, h(p^a)=g(p^a)−g(p^{a−1}), and g(1)=1. In the φ* case, g(p)=p/(p−1)>1 and g(p^a) decreases to 1 as a grows. Hence Σ_{a≥1}|h(p^a)|=2/(p−1). In the σ* case, g(p)=p/(p+1)<1 and g(p^a) increases to 1, so that local sum is 2/(p+1). For either f, multiplicativity gives
H(x):=Σ_{d≤x}|h(d)| ≤ ∏_{p≤x}(1+2/(p−1)) = O(log²(2x))
by Mertens' product theorem, since 1+2/(p−1)=(1−p^{-2})(1−p^{-1})^{-2}. This also proves absolute convergence of Σ h(d)/d and Σ h(d)log d/d by partial summation.
For the alternating sum write
Σ_{n≤x} (-1)^{n−1}f(n)
=Σ_{d≤x} (h(d)/d) Σ_{m≤x/d} (-1)^{dm−1}/m.
For even d the inner sum is −(log(x/d)+γ)+O(d/x); for odd d it is log 2+O(d/x), valid uniformly for x/d≥1. Total remainder O(H(x)/x). Extending the resulting d sums to infinity gives the constants
T=−Σ_{2|d}h(d)/d,
U=Σ_{2|d}h(d)(log d−γ)/d +(log 2)Σ_{2∤d}h(d)/d.
The extension error is O(x^{-1}log²(2x)): from H(t)=O(log²(2t)), partial summation or dyadic blocks gives Σ_{d>x}|h(d)|/d (1+log(d/x))≪x^{-1}log²(2x). Note that the even-tail term uses the combined factor log(x/d)+γ, not separate log x and log d tails. This establishes the theorem.

For completeness let Q be any fixed finite set and P its product (P=1 for empty Q). Since t_Q=2·1_{(n,P)=1}−1, apply the same convolution to the ordinary sum and the coprime sum. The latter is
Σ_{d≤x,(d,P)=1}(h(d)/d) Σ_{m≤x/d,(m,P)=1}1/m.
The inner sum equals c_Q log y + d_Q + O_Q(1/y), y=x/d≥1, with c_Q=Σ_{e|P}μ(e)/e and d_Q=Σ_{e|P}μ(e)(γ−log e)/e: this follows from inclusion-exclusion and the harmonic estimate, with the finitely many e>y absorbed in O_Q(1/y). The identical H and tail bounds then give the claimed generalized expansion with explicit constants. ∎

**Prior and scope.** Tóth's OP41 on the analogous plus-denominator coefficients is already solved by Rimer Zurita, *Generalized Alternating Sums of Multiplicative Arithmetic Functions*, JIS23 (2020), Article 20.10.4, https://cs.uwaterloo.ca/journals/JIS/VOL23/Zurita/zur3.pdf pp13–15, Theorem 5 and its proof, explicitly credits the original OP41. It is not a new problem solved here. That paper also treats direct φ* alternating sums, not the reciprocal φ* case. The similar plus-series gives an independent elementary explanation (not claimed first): (1−w)A_+(2w) differs from 1 by coefficients of total ℓ¹=2/3, since a_0=1,a_1=2/3,a_n=2^n/(2^n+1) increases to1; hence the inverse extends beyond |w|=1. Our novel original-question claim is OP44 refuted; the intended error improvement is a separate companion, not another original question solved. The older source's ordinary harmonic-sum error exponent 5/3 can be better than our O(log²/x), but our alternating bound improves its target 8/3 and the stated older x^{-u} error. No prize. Exact main catalogue absent; indexed searches found OP41 prior and no OP44 solution. Additional archive/LTS/ProbXiv direct checks pending.
Priority completed: direct aiXiv paper API source identifier and reciprocal unitary totient return zero; generic terms return unrelated papers. ProbXiv API exact source/topic return zero; generic unitary Euler function returns three unrelated GUE/RH entries. Full public Left to Solve feed 91,229 records, all matching unitary-divisor/totient terms are unrelated OEIS or MO problems; no exact source or reciprocal coefficients. Current MathNotSlop main README no exact match. Indexed Zenodo, Hexagon and formal GitHub searches no exact claimed resolution. The OEIS A379519 (Dec 2024) records Tóth’s older error only, consistent with no located improvement. Zurita 2020 OP41 prior explicitly recorded. No known prior OP44 refutation found; priority remains qualified by searches.

EulerSolve complete research catalogue directly checked (482 headings, 688,262 bytes, no pagination); no unitary totient, source author or exponential divisor match. Independent root mathematical review checked the exact primary p. 31 conjecture, the simple pole and coefficient asymptotic, harmonic convolution, and combined logarithmic tail.
