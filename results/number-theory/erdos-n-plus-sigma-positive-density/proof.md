# Positive lower density of integers of the form n + σ(n)

Original: Paul Erdős, *Remarks on some problems in number theory*, Mathematica Balkanica 4 (1974), §III, printed p. 201. Primary https://www.renyi.hu/~p_erdos/1974-27.pdf#page=5. The author explicitly asks whether the set of numbers of the form n+φ(n), and of the form n+σ(n), has positive density. Gabdullin, Iudelevich and Luca, *Numbers of the form k+f(k)*, J. Number Theory 262 (2024), 58–85, DOI 10.1016/j.jnt.2024.03.010, arXiv:2306.16035, proved the positive lower density for φ and related τ,ω cases, not σ. Here we prove the σ case, even with positive lower density among even values. This uses and modifies Luca and Pomerance, *The range of the sum-of-proper-divisors function*, Acta Arithmetica 168 (2015), 187–199, DOI 10.4064/aa168-2-6, primary final version https://math.dartmouth.edu/~carlp/LucaPomeranceAA2.pdf (earlier preprint https://math.dartmouth.edu/~carlp/rangeofs7.pdf). Their result concerns σ(n)−n, not σ(n)+n. In particular we replace their deficiency condition by a linear-progression estimate and explicitly handle repeated prime-power roots in the medium/small gcd argument without requiring the separate squarefree-tail lemma used in their final version. No conditional assumptions.

**Theorem.** There is an absolute constant c>0 such that, for every sufficiently large x,
\[
\#\{v\le x:v=n+\sigma(n)\ \text{for some even positive integer }n,\quad v\equiv0\pmod2\}\ge cx.
\]
Thus the range of n+σ(n) has positive lower natural density, answering the 1974 question in the same lower-density sense used for n+φ(n) in 2024.

## Notation and standard inputs
Write T(n)=n+σ(n). For y≥2 let d_y(n) be the largest divisor of n supported on primes at most y. Throughout \(\log_2 X=\log\log X\), \(\log_3 X=\log\log\log X\), and set
\[
y=\tfrac12\log_2 X/\log_3 X,\qquad L=(\log_2 X)^2 .
\]
We use the following specific facts.
1. Luca–Pomerance (2015) Lemma 2.1, parts (2) and (3), with \(Y(t)=\log\log t/\log\log\log t\): outside a set of asymptotic density zero, \(P^+(\gcd(t,\sigma(t)))\le Y(t)\) and \(\sigma(t)/\gcd(t,\sigma(t))\) is divisible by every prime ≤Y(t). Consequently \(\gcd(t,\sigma(t))=d_{Y(t)}(t)\), and \(v_p(T(t))=v_p(t)\) for every \(p\le Y(t)\). Indeed the second property gives \(v_p\sigma(t)>v_pt\). See final primary pp. 3–5. This consequence is unchanged when the minus sign is replaced by plus.
2. Their Lemma 2.5, p. 6, gives \(\sum_{\pi|\sigma(t),\,\pi>(\log\log t)^2}1/\pi\le1\) outside a density-zero set.
3. Prime number theorem and Mertens estimates, Brun–Titchmarsh for primes in progressions, and the standard upper-bound sieve for two primitive nonproportional linear forms (the one employed in Luca–Pomerance eq. (3.7)). In particular, if a progression modulo H is coprime and \(H\le X^{\alpha-\epsilon}\), then \(\sum_{X^\alpha<q\le X^\beta,\ q\equiv a\bmod H}1/q\ll_{\alpha,\beta,\epsilon}1/\varphi(H)\); this follows by partial summation of Brun–Titchmarsh on dyadic intervals.

## 1. A dense set of inputs
Take X large. Consider integers
\[
n=pm=pqrk,\quad \ell=rk,\quad m=q\ell ,
\]
where \(k\) is even and \(X^{1/120}<k\le X^{1/60}\), the distinct primes q,r satisfy
\[
X^{7/20}<q\le X^{11/30},\qquad X^{1/15}<r\le X^{1/12},
\quad X/(2m)<p\le X/m.
\]
The three primes are uniquely determined by the separated ranges; \(\ell\le X^{1/10}\), \(m\le X^{7/15}\), \(p\gg X^{8/15}\), and every n lies in (X/2,X]. The prime number theorem uniformly gives a number of choices of p comparable to X/(m log X). The harmonic sums over q,r are bounded above and below by positive constants, and the harmonic sum over the allowed even k is comparable to log X. Thus there are \(\gg X\) distinct inputs n. Any family of choices whose harmonic weight in m is \(o(\log X)\) contributes \(o(X)\) inputs.

Retain only those n,m,ℓ,k for which the density-one assertions in items 1 and 2 hold. This removes o(X) inputs: a density-zero set of integers t≤X has harmonic mass \(o(\log X)\) by partial summation. A bad m contributes at most \(O(X/\log X)\sum_{\mathrm{bad}\ m}1/m=o(X)\); for bad ℓ or k, the other q or r prime harmonic weights are O(1), so the same holds. Bad n are simply o(X).

For every member of these tuples, \(X^{1/120}<t\le X\), hence \(y<Y(t)\le 2y\) for all sufficiently large X. Require that k have no prime factors in (y,2y]. Their reciprocal sum is o(1) by Mertens' theorem, so this also removes only o(X) inputs. Since p,q,r>2y, the four integers have the same y-smooth divisor \(d=d_y(k)=d_y(\ell)=d_y(m)=d_y(n)\); their \(Y(t)\)-smooth divisors are also d. By item 1,
\[
\gcd(t,\sigma(t))=d,\qquad d_y(T(t))=d,\qquad \gcd(t^2,T(t))=d
\tag{1}
\]
for each t=n,m,ℓ,k. The last identity follows primewise: for p≤y, \(v_pT=v_pt\); for p>y, no prime can divide t and σ(t). In addition \(T(t)/d\) has all prime factors greater than y.

We may restrict \(d\le y^C\) for a sufficiently large fixed C. Indeed
\[
\sum_{k\le X^{1/60}}\frac{\log d_y(k)}k
\le (1+\log X)\sum_{p\le y}\frac{\log p}{p-1}
\ll \log X\,\log y.
\]
The harmonic weight of k with \(\log d>C\log y\) is \(O(\log X/C)\); multiplying by p,q,r weights shows O(X/C) discarded inputs. Choose C large enough to retain positive proportion. Likewise retain \(\sigma(n)/n\le B\) for a sufficiently large fixed B, since \(\sum_{n\le X}\sigma(n)/n\le X\zeta(2)\), and the ratio is nondecreasing under divisibility, so every retained t has \(2t\le T(t)\le(B+1)t\).

Finally require
\[
\frac{T(m)/d}{\varphi(T(m)/d)}\ll1
\tag{2}
\]
uniformly by imposing \(\sum_{\pi|T(m)/d,\ y<\pi\le\log X}1/\pi\le1\).
This additional restriction removes only o(X) inputs. For fixed ℓ satisfying (1) and π>y, the identity \(T(q\ell)=qT(\ell)+\sigma(\ell)\) shows that the congruence \(T(q\ell)\equiv0\bmod\pi\) either has no solution or uniquely determines q mod π, because \(\gcd(T(\ell),\sigma(\ell))=d\) is y-smooth. If the class is zero there is no possible large prime q. By Brun–Titchmarsh the harmonic sum over q in a class is \(O(1/\varphi(\pi))\), since π≤log X. Hence the total harmonic weight of the reciprocal-prime sum is
\[
\ll \sum_{\ell}1/\ell\sum_{\pi>y}\frac1{\pi\varphi(\pi)}
\ll (\log X)/y=o(\log X).
\]
Markov's inequality and the p-count bound establish the pruning assertion. The contribution from prime factors greater than log X is \(O(1/\log_2 X)\), because \(T(m)\ll m\ll X\), so there are \(O(\log X/\log_2 X)\) such factors. All primes of \(T(m)/d\) exceed y, proving (2).

Call the remaining set A; \(|A|\gg X\). Each n is even, and its distinct large prime factors occur to exponent one, so n is neither a square nor twice a square; the parity criterion for σ(n) implies σ(n) even, hence T(n) even. All T(n)≤(B+1)X.

For each eligible d let \(A_d=\{n\in A:d_y(n)=d\}\), and \(M_d\) be the corresponding set of m. We have
\[
K_d:=\sum_{k\le X^{1/60},\,d_y(k)=d}\frac1k
\ll \frac{\log X}{d\log y},\qquad
\sum_{m\in M_d}1/m\ll K_d .
\tag{3}
\]
To see this, write k=dj with P^-(j)>y and majorize the harmonic sum over j by \(\prod_{y<p\le X}(1-1/p)^{-1}\ll \log X/\log y\). The prime r,q sums are O(1). Since d is the y-smooth part of T(n), the sets T(A_d) for distinct d are disjoint by (1).

We shall prove that the number \(E_d\) of ordered pairs in \(A_d^2\) with the same T-value satisfies
\[
E_d\ll X/(d\log y).
\tag{4}
\]
Then \(\sum_d E_d\ll X\), by Mertens' product \(\sum_{d:\,P^+(d)\le y}1/d\ll \log y\). Cauchy–Schwarz on the multiplicity function gives \(|T(A)|\ge |A|^2/\sum_d E_d\gg X\). This proves the claimed positive lower density after scaling x=(B+1)X.

## 2. Reduction of collisions to a sieve bound
Fix d. A collision \(n=pm,\ n'=p'm'\) implies
\[
pT(m)+\sigma(m)=p'T(m')+\sigma(m').
\tag{5}
\]
If m=m′ then p=p′, so the diagonal contributes \(|A_d|\ll X/(d\log y)\) by (3). Otherwise σ(m)≠σ(m′): equality would give \(pT(m)=p'T(m')\), yet p,p′ exceed both fixed coefficients T(m),T(m′), forcing p=p′, T(m)=T(m′), and m=m′.

Write \(\gcd(T(m),T(m'))=dh\), where h has all prime factors >y by (1). Need \(dh|\sigma(m)-\sigma(m')\). Put \(a_1=T(m)/(dh),a_2=T(m')/(dh),a_3=|\sigma(m)-\sigma(m')|/(dh)>0\).
The primitive integer line of solutions to (5), after dividing dh, parametrizes p and p′ as two linear functions of t with slopes a₂,a₁. Their parameter interval has length \(O(Xdh/(mm'))\). The upper scale is \(\gg X^{1/15}\) since \(m,m'\le X^{7/15}\). If either linear form has a fixed prime divisor there are no feasible p,p′, since they exceed the coefficients. Otherwise the standard two-linear-form sieve gives the bound
\[
\ll \frac{Xdh}{mm'(\log X)^2}\prod_{i=1}^3\frac{a_i}{\varphi(a_i)}.
\tag{6}
\]
Indeed the singular factor relative to the generic two distinct roots consists of primes dividing the slopes or determinant; its ratio to the displayed totient product is bounded by an absolute convergent product. Prime candidates exceed the sieve range. A parameter interval of actual smaller length can be enlarged to the displayed upper scale, so the bound remains valid. By (2) the a₁,a₂ factors are bounded. For a₃ we always have \(a_3/\varphi(a_3)\ll\log_2 X\) as \(a_3\ll X\).

## 3. Large common divisor h
Suppose \(h>X^{1/3}\). Write \(m=q\ell\), \(m'=q'\ell'\). Since \(h|T(m)=qT(\ell)+\sigma(\ell)\), and \(\gcd(T(\ell),\sigma(\ell))=d\) is y-smooth, a prime dividing both h and \(T(\ell)\) would have to divide \(\sigma(\ell)\), a contradiction. Thus \(T(\ell)\) is invertible modulo h and q is determined by \(\ell,h\). The class is coprime to h: if a prime π|h divides q then h|T(m) forces π|σ(ℓ), so π|m and π|σ(m), contradicting \(\gcd(m,\sigma(m))=d\). Similarly σ(ℓ) is invertible mod h and likewise for ℓ′.

Equation (5) gives \(\sigma(m)\equiv\sigma(m')\pmod h\), so \(m\equiv m'\pmod h\) since \(T(m),T(m')\equiv0\). Thus
\[
\frac{\ell\sigma(\ell)}{T(\ell)}\equiv
\frac{\ell'\sigma(\ell')}{T(\ell')}\pmod h.
\]
Cross-multiplying gives an integer multiple of h of absolute size \(O(\max(\ell,\ell')^3)=O(X^{3/10})<h\). The two rational values are therefore equal:
\[
\ell-\ell^2/T(\ell)=\ell'-\ell'^2/T(\ell').
\]
By (1), the reduced fractional denominators of \(\ell^2/T(\ell)\) and \(\ell'^2/T(\ell')\) are \(T(\ell)/d,T(\ell')/d\). Equality up to an integer forces these denominators equal (including denominator one), so \(T(\ell)=T(\ell')=T_0\). Since \(\ell,\ell'\le T_0/2\), the function \(u-u^2/T_0\) is strictly increasing on that interval of positive reals. Hence ℓ=ℓ′.

Then q≠q′, with both congruent modulo h. Assume q>q′ by symmetry. For fixed q′,ℓ,h, summing 1/q over integers congruent to q′ and larger gives \(O((\log X)/h)\). Summing (6), and using the general bound for a₃, yields a contribution at most a constant times
\[
\frac{Xd\log_2 X}{\log X}\sum_{q',\ell}\frac{\tau(T(q'\ell))}{q'\ell^2}.
\]
The divisor count is \(X^{o(1)}\) uniformly as \(T(q'\ell)\ll X\). We have \(\sum_{q'}1/q'\ll1\) and \(\sum_{\ell>X^{1/15}}\ell^{-2}\ll X^{-1/15}\). As \(d\le y^C=X^{o(1)}\), this contribution is \(X^{1-1/15+o(1)}\), hence bounded by the right side of (4).

## 4. Small and medium common divisors: root classes
Fix \(m'\in M_d\) and \(h|T(m')/d\) with \(h\le X^{1/3}\) and P^-(h)>y (h=1 allowed). A possible m=q r k satisfies
\[
qr k\equiv m'\pmod h,\qquad
(q+1)(r+1)\sigma(k)\equiv-\!m'\pmod h .
\tag{7}
\]
Indeed \(m\equiv m'\), \(\sigma(m)\equiv\sigma(m')\equiv-m'\) as above. Both m′ and σ(m′) are units mod h: otherwise a large prime divides both, contrary to (1). Thus k,σ(k),q,r are units mod h for any feasible tuple. For fixed k, (7) determines both qr≡U and q+r≡V modulo h. Consequently r is a root of a fixed monic quadratic \(r^2-Vr+U\bmod h\), and a given feasible r uniquely determines the residue of q modulo h.

The final Luca–Pomerance proof uses its Lemma 2.2 to ensure h is squarefree; here we avoid that additional restriction by handling arbitrary powers. Since h is odd for X large, completing the square gives \(z^2\equiv D\bmod h\), \(D=V^2-4U\). At each p^e||h, if p^e|D, all solutions have z≡0 mod p^{ceil(e/2)}. Otherwise if v_p(D) is odd there is no solution; if v_p(D)=2a<e, every solution has v_p(z)=a and the unit z/p^a satisfies a unit square congruence modulo p^{e-2a}, with at most two solutions by Hensel lifting at odd p. Therefore z belongs to at most two classes modulo p^{e-a}. By CRT, r belongs to at most \(2^{\omega(h)}\) classes modulo one divisor \(M|h\) with \(M\ge\sqrt h\). For h=1 use the single class modulo 1.

For each feasible r, the harmonic sum of q in its required unit class modulo h is \(O(1/\varphi(h))=O(1/h)\), by item 3 since q>X^{7/20}, \(h\le X^{1/3}\). The last equality in the bound holds by (2), as h|T(m′)/d. For each root class of r modulo M:
- If \(h\le X^{1/20}\), apply Brun–Titchmarsh as \(M\le h<X^{1/15}\), obtaining harmonic sum \(O(1/\varphi(M))=O(h^{-1/2})\).
- If \(X^{1/20}<h\le X^{1/3}\), count integers in the progression instead. The harmonic sum over \(r>X^{1/15}\) is \(O((\log X)/M+X^{-1/15})=O((\log X)/\sqrt h+X^{-1/15})\).

Summing over k using (3), we obtain, writing W for the sum of 1/m over all feasible m for this m′,h,
\[
W\ll \frac{K_d2^{\omega(h)}}{h} R(h),\qquad
R(h)=
\begin{cases}
h^{-1/2},&h\le X^{1/20},\\
(\log X)h^{-1/2}+X^{-1/15},&X^{1/20}<h\le X^{1/3}.
\end{cases}
\tag{8}
\]

## 5. Control of the sieve determinant factor
For the fixed m′,h and m, define the nonnegative weight
\[
e(m)=\sum_{\substack{L<\pi\le\log X\\
\pi\mid\sigma(m)-\sigma(m')\\
\pi\nmid h\sigma(m)}}1/\pi
\]
over primes π. We have
\[
a_3/\varphi(a_3)\ll \log y+(\log_2 X)e(m).
\tag{9}
\]
For primes ≤L the product of p/(p−1) is \(O(\log L)=O(\log y)\). Primes >log X contribute a bounded factor. Among remaining primes those dividing σ(m) have bounded reciprocal sum by item 2, and those dividing h have bounded totient ratio by (2). The others contribute ≤exp(O(e(m))), which is O(1) if e≤1. If e>1, the entire intermediate prime product is \(O(\log_2 X/\log L)\) by Mertens, giving \(O(\log_2 X)\) overall. This proves (9).

We also have
\[
\sum_m e(m)/m\ll \frac{K_d2^{\omega(h)}}{hL} R(h).
\tag{10}
\]
For fixed k,r,π counted in e, \(\pi\nmid\sigma(m)=(q+1)\sigma(rk)\) implies \(\sigma(rk)\) invertible mod π. Thus the congruence \((q+1)\sigma(rk)\equiv\sigma(m')\pmod\pi\) puts q in one residue class modulo π. Since π does not divide h, it combines with the q class modulo h to a single residue class modulo πh. The q's are larger than πh, so a feasible class is a unit. Brun–Titchmarsh applies uniformly since \(\pi h\le X^{1/3}\log X<X^{7/20-\epsilon}\) for some fixed ε>0. Its harmonic bound is \(O(1/(h\pi))\), giving one extra factor 1/π beyond (8). Finally sum the weight 1/π over π>L, using \(\sum_{\pi>L}1/\pi^2\ll1/L\). The r and k sums are unchanged, proving (10).

Combining (6),(8),(9),(10), and noting \((\log_2 X)/(L\log y)=o(1)\), the contribution of h≤X^{1/3} is
\[
\ll \frac{Xd\log y}{(\log X)^2} K_d
\sum_{m'\in M_d}\frac1{m'}
\sum_{\substack{h\mid T(m')/d\\h\le X^{1/3}}}2^{\omega(h)}R(h)
\ll \frac X{\log X}
\sum_{m'\in M_d}\frac1{m'}
\sum_{\substack{h\mid T(m')/d\\h\le X^{1/3}}}2^{\omega(h)}R(h).
\tag{11}
\]

## 6. Average over the other cofactor and conclude
For the medium range \(X^{1/20}<h\le X^{1/3}\), we have \(R(h)\ll(\log X)X^{-1/40}+X^{-1/15}\). Uniformly \(\sum_{h|T(m')/d}2^{\omega(h)}\le\tau(T(m'))^2=X^{o(1)}\). Thus the inner sum in (11) over this range is \(O(X^{-1/40+o(1)})\). By (3), the resulting contribution is \(O(X^{1-1/40+o(1)}/(d\log y))\).

For small h, instead of bounding the divisor sum separately for each m′, average over m′. For fixed h≤X^{1/20} with prime factors >y, if \(h|T(m')/d\) and \(m'=q'\ell'\), then \(h|q'T(\ell')+\sigma(\ell')\). Since \(\gcd(T(\ell'),\sigma(\ell'))=d\), any feasible class of q′ modulo h is unique and coprime (as in section 3). By Brun–Titchmarsh, summing over q′ then over r′,k′ gives
\[
\sum_{\substack{m'\in M_d\\h\mid T(m')/d}}1/m'\ll K_d/\varphi(h).
\]
Consequently the small-h double sum in (11) is at most
\[
\ll K_d \sum_{h\ge1}\frac{2^{\omega(h)}}{\sqrt h\,\varphi(h)}\ll K_d .
\]
The infinite series converges absolutely by its Euler product: local prime contribution is \(O(p^{-3/2})\). Thus this range contributes \(O((X/\log X)K_d)=O(X/(d\log y))\). Combined with sections 2 and 3, this proves (4), and Cauchy–Schwarz completes the theorem. \(\square\)

## Scope and related work
This is an adaptation with nontrivial changes of Luca–Pomerance's positive-density proof for σ(n)−n, sharing their three-prime decomposition and density-one lemmas. The plus-sign rational rigidity uses monotonicity on [0,T/2] and the deficiency hypothesis on the transformed cofactor is replaced by an explicit progression argument. We also employ residue classes modulo M≥√h for repeated prime-power roots and average across m′ in the small-h range; the argument does not require the separate rough-squarefreeness restriction of Luca–Pomerance's final Lemma 2.2. The earlier preliminary version omitted this restriction, but the final published argument includes it and is not criticized here. The proof uses standard sieve estimates but no unproved hypotheses. Gabdullin–Iudelevich–Luca 2024 covers n+φ(n), not n+σ(n). This proves the original σ range has positive lower density, not that its asymptotic density exists, nor its exact value. No claim about the full distribution of multiplicities.

Independent root mathematical review: PASS on all steps, exact primary and cited analytic inputs. The invertibility follows from feasibility of the congruence, not simply from the gcd identity.

Priority: primary 1974 p.201 verified; literature exact queries found the 2015 minus-function and 2024 φ-function results but no previous exact σ-plus theorem. aiXiv/ProbXiv and LTS direct checks ongoing. No prize claim.
Priority completed: Current MathNotSlop main README no exact result (1974-27, n+σ, positive density plus divisors, 2306.16035, Iudelevich filters). Complete Left to Solve feed 91,248 records; only incidental unrelated OEIS formula match, no exact source or plus-range proof. Direct aiXiv exact author and topic searches found no candidate (generic sigma matches included unrelated powerfree proper-divisor sums and σ(n)−1 iteration). ProbXiv precise sum-of-divisors positive density search yielded four unrelated problems; direct details establish EGPS and powerfree are σ(n)−n, the inhomogeneous shift problem is another question. Exact Gabdullin–Iudelevich–Luca and Erdős 1974 terms zero. The public EulerSolve complete research catalogue was downloaded directly, 688,262 bytes and 482 headings without pagination; no n+σ/σ(n), source IDs 1974-27/2306.16035, EP-822, sum of divisors, or author hits. Indexed literature confirms GIL24 handles only φ,τ,ω; no exact earlier plus-range theorem identified. These are priority searches, not certainty of first proof.
