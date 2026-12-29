# Integer polynomial approximation at the Hardy and Bergman endpoints

Alexey Kravatskiy

Research led by OpenAI Dot; independently reviewed.

Approximation by integer-coefficient polynomials in the radial Hardy geometric mean forces exact eventual equality with an integer polynomial. The same rigidity holds for the boundary geometric mean on the analytic Nevanlinna class. In contrast, in every Bergman space with $0<p\leq1$, and in the area logarithmic class equipped with its geometric mean, integer coefficients in the Taylor series are necessary and sufficient for approximation by integer polynomials. These statements settle the endpoint questions posed by Pritsker (2008).

## Historical questions and conventions

Pritsker asks these two endpoint questions in [Polynomial inequalities, Mahler's measure, and multipliers (2008), pp. 264–265](https://math.okstate.edu/people/igor/multineq.pdf#page=10), [DOI:10.1017/CBO9780511721274.017](https://doi.org/10.1017/CBO9780511721274.017), and repeats them in [An areal analog of Mahler's measure, §4, arXiv:1307.5453v1](https://arxiv.org/pdf/1307.5453v1#page=7). He defines the Hardy geometric mean for polynomials by the boundary integral and the limit of positive Hardy powers; the two natural endpoint extensions treated below are distinguished. The original degree convention is $\deg P_n\le n$. After constructing approximants $S_N$ with error tending to zero, choose strictly increasing integers $n_N\ge\deg S_N$ and set $P_n=S_N$ when $n_N\le n<n_{N+1}$, with zero before the first threshold. This preserves convergence and gives the degree convention exactly.

## Theorems, proof

Write $\mathbb Z[z]$ for all finite-degree polynomials with integer (real) coefficients, $dm=d\theta/(2\pi)$, $d\mu=dx\,dy/\pi$.

### I. Hardy endpoint: integer polynomial rigidity, without a triangle inequality

**Theorem 1.** Suppose $f$ is holomorphic on the disk, and $P_n\in\mathbb Z[z]$. Define a radial geometric mean for holomorphic $g$ by


$$
M_{\mathrm{rad}}(g)=\lim_{r\uparrow1}\exp\left(\int_{\mathbb T}\log |g(r\zeta)|\,dm(\zeta)\right)
$$


(possibly infinite, $M_{\mathrm{rad}}(0)=0$); the limit exists by the Jensen formula/monotonicity of circular subharmonic means. If $M_{\mathrm{rad}}(f-P_n)\to0$, then $f\in\mathbb Z[z]$ and the $P_n$ are eventually equal to $f$. Moreover, if $f$ lies in the analytic Nevanlinna class (bounded characteristic), the same conclusion holds for the **boundary** geometric mean $M_{\partial}(g)=\exp(\int_{\mathbb T}\log|g^*|\,dm)$ where $g^*$ denotes radial boundary limits. This covers all positive $H^p$ and their ordinary geometric-mean endpoint, all analytic Nevanlinna functions, and handles possible singular inner denominator factors (where boundary and radial integrals need not coincide).

**Proof.** If $g(z)=z^k h(z)$, $h(0)\ne0$, Jensen gives


$$
M_{\mathrm{rad}}(g)=M_{\mathrm{rad}}(h)\ge |h(0)|.
 \tag{1}
$$


For $g$ in the Nevanlinna class a uniform variant suffices. Use the classical F. and R. Nevanlinna quotient characterization: a holomorphic function of bounded characteristic has $f=A/B$, $A,B\in H^\infty$, $B(0)\ne0$ and $B$ zero-free in the disk (see J. B. Conway, *Functions of One Complex Variable II*, §20.2, Theorem 2.10, [Functions of One Complex Variable II](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/conwaycx2.pdf#page=291)). For $g=f-P$ with an integer polynomial $P$, $B g=A-BP\in H^\infty$. If its first nonzero term is $b_k z^k$, Jensen and boundedness yield $M_{\partial}(A-BP)\ge |b_k|$: apply Jensen to the bounded holomorphic quotient by $z^k$, and use Fatou on the nonnegative function $C-\log|z^{-k}(A-BP)|$ where $C$ is a uniform upper bound for the logarithm. The a.e. radial limits exist by the classical Hardy theory, and for a nonzero bounded function the boundary log is integrable (same Jensen/Fatou bound together with bounded positive part). If the first nonzero term of $g$ is $c_k z^k$, then $b_k=B(0)c_k$; multiplication of boundary values and integrability of both logs now show


$$
M_{\partial}(f-P)
 =\frac{M_{\partial}(A-BP)}{M_{\partial}(B)}
 \ge \frac{|B(0)|}{M_{\partial}(B)}|c_k| .
 \tag{2}
$$


The positive factor is independent of $P$ (and k). No assumption that the boundary log equals its radial mean is used. If $f$ itself is a polynomial and equality occurs, use $M(0)=0$.

Write $f(z)=\sum_{j\ge0}a_j z^j$ and $P_n(z)=\sum_{j\ge0}a_{n,j} z^j$, with missing coefficients zero and each $a_{n,j}\in\mathbb Z$. Let $C>0$ denote the prefactor in (1) or (2) (in (1), $C=1$). Assume the corresponding means $m_n\to0$. For $k=0$, $|a_0-a_{n,0}|\le m_n/C$ whenever the constant differs, otherwise the inequality is trivial. Thus $a_0\in\mathbb Z$ and $a_{n,0}=a_0$ for all sufficiently large n. Inductively, for fixed k and sufficiently large n all coefficients of degrees less than k agree, so a nonzero difference in degree k is the first nonzero coefficient of $f-P_n$. Again $|a_k-a_{n,k}|\le m_n/C$ and the integer sequence must stabilize to $a_k\in\mathbb Z$. Every coefficient of $f$ is therefore an integer. Now **any** $P_n$ different from $f$ has first nonzero discrepancy an integer of absolute value at least one, and (1) or (2) gives $m_n\ge C$. Since $m_n\to0$, eventually $P_n=f$. Hence $f$ is a polynomial of finite degree with integer coefficients. This avoids altogether the missing triangle inequality mentioned in the source.

### II. Bergman $0<p\le1$: coefficient rounding with a uniform tail bound

**Theorem 2.** For every $0<p\le1$, let $f\in A^p$ be holomorphic. There is a sequence of integer-coefficient polynomials $P_n$ with $\|f-P_n\|_{A^p}\to0$ if and only if every Taylor coefficient of $f$ is an integer. In fact the rounding construction below works for $0<p<2$, although $1<p<\infty$ is already the original theorem.

Necessity follows exactly as Pritsker's original proof of Theorem 4.3 for p>1, since $|f-P_n|^p$ is subharmonic for every p>0, not just p>1. For a compact disk $|z|\le R<1$, the mean inequality over a disk of radius $\delta=(1-R)/2>0$ about z gives $|f(z)-P_n(z)|^p\le \delta^{-2}\|f-P_n\|_{A^p}^p$. Hence convergence is locally uniform; Cauchy's formula and integrality of each coefficient yield the necessity (original Proposition 4.1).

Sufficiency is different from the original p>1 Taylor partial-sum argument. Suppose now $f(z)=\sum_{j=0}^\infty a_j z^j$, $a_j\in\mathbb Z$. We first show that for every integer $N\ge1$ and $\epsilon>0$, there is a real-coefficient polynomial $Q$ with its first N coefficients exactly $a_0,\dots,a_{N-1}$, and $\|Q-f\|_{A^p}<\epsilon$.

For $0<s<1$, the dilation $f_s(z)=f(sz)$ tends to $f$ uniformly on every compact subdisk. Circular averages $L(r)=\int_{\mathbb T}|f(r\zeta)|^p\,dm$ are nondecreasing. Thus on the outer annulus $R<|z|<1$,


$$
\int |f_s-f|^p\,d\mu
 \le 2\int_{R}^1[L(sr)+L(r)]r\,dr
 \le4\int_R^1 L(r)r\,dr
$$


for $p\le1$, tending uniformly in s to zero as $R\uparrow1$. Together with compact convergence this proves $f_s\to f$ in $A^p$. The identical reasoning for $1<p<2$ inserts only the constant $2^{p-1}$ in the displayed bound. The Taylor partial sums of $f_s$ converge uniformly on the closed disk since $f_s$ is holomorphic on $|z|<1/s$. Correct the first N coefficients of a sufficiently long such partial sum by adding the polynomial $\sum_{j<N}(1-s^j)a_j z^j$, which is uniformly small as $s\uparrow1$ with N fixed. This gives $Q$ as claimed, with real coefficients because all original $a_j$ are integers and s is real.

Round each coefficient of $Q$ of degree $j\ge N$ to a nearest integer, leaving its first N coefficients unchanged. Let $P\in\mathbb Z[z]$ be the result. The rounding error $E=P-Q=\sum_{j=N}^d e_j z^j$ satisfies $|e_j|\le1/2$ regardless of its degree d. On a circle of radius r<1, orthogonality and the comparison of $L^p$ with $L^2$ on a probability space give, for every $0<p\le2$,


$$
\int_{\mathbb T}|E(r\zeta)|^p\,dm
 \le\left(\int_{\mathbb T}|E(r\zeta)|^2\,dm\right)^{p/2}
 \le 2^{-p}r^{Np}(1-r^2)^{-p/2}.
 \tag{3}
$$


Consequently


$$
\|P-Q\|_{A^p}^p\le 2^{1-p}\int_0^1 \frac{r^{Np+1}}{(1-r^2)^{p/2}}\,dr
 =:\eta_{N,p}.
 \tag{4}
$$


The majorant with $r^{Np}$ replaced by 1 is integrable for $p<2$, so $\eta_{N,p}\to0$ by dominated convergence. Crucially this is uniform over all high degrees and all coefficient rounding signs. Choose for each N such a $Q_N$ with error at most $1/N$, and round to $P_N$. Subadditivity of the pth powers for $0<p\le1$ gives $\|P_N-f\|_{A^p}^p\le N^{-p}+\eta_{N,p}\to0$. (For p>1 use Minkowski.) No assertion that the unmodified Taylor partial sums converge for small p. This proves the equivalence in the entire positive missing range.

### III. Bergman endpoint $p=0$: full logarithmic integrability class

**Theorem 3.** Let $f$ be holomorphic on $\mathbb D$ in the natural area logarithmic class


$$
A^{\log}=\{f:\int_{\mathbb D}\log(1+|f|)\,d\mu<\infty\}.
$$


Define $\mathcal A_0(g)=\exp(\int_{\mathbb D}\log|g|\,d\mu)$ for that class, with $\mathcal A_0(0)=0$. Then $f$ admits integer polynomial approximants $P_n$ with $\mathcal A_0(f-P_n)\to0$ if and only if every Taylor coefficient of $f$ is an integer. This class includes $\bigcup_{p>0} A^p$, so in particular the endpoint defined as a limit of positive $A^p$ quantities; it is also exactly the holomorphic class with finite (real) area integral of $\log|f|$ for nonzero f. Indeed $\log^+$ is integrable from the defining assumption and Jensen for $g=z^k h(z)$, $h(0)\ne0$, bounds the circular logarithmic mean below by $k\log r+\log|h(0)|$; this lower bound is area-integrable and therefore $\int\log^-|g|<\infty$. The converse for real finite signed log integral is immediate from $\log(1+|f|)\le\log 2+\log^+|f|$.

Necessity requires a different argument because small area geometric mean does not give the usual local $A^p$ estimate. If the first nonzero term of $g=z^k h$ has coefficient $c_k=h(0)$, integrating Jensen's bound over r with weight $2r\,dr$ gives


$$
\mathcal A_0(g)\ge e^{-k/2}|c_k|
 \tag{5}
$$


since $\int_{\mathbb D}\log|z|\,d\mu=-1/2$. Apply this to $g=f-P_n$; induction on fixed k as in Theorem 1, now with constant $C=e^{-k/2}$ for that k, proves that every $a_k\in\mathbb Z$ and all lower coefficients eventually agree. There is no uniform positive lower bound over k and no claim that approximants are eventually constant; high degree integer errors can indeed have small A0 norm.

For sufficiency, use the stronger (nonnegative) error functional


$$
\Delta(F,G)=\int_{\mathbb D}\log(1+|F-G|)\,d\mu .
$$


It satisfies the triangle inequality because $1+|F-H|\le(1+|F-G|)(1+|G-H|)$. The circular means $L_{\log}(r)=\int_{\mathbb T}\log(1+|f(r\zeta)|)\,dm$ are nondecreasing: the integrand is subharmonic (as $\log(1+e^u)$ is a convex increasing function of $u=\log|f|$, extended continuously at zeros). Thus for $f_s(z)=f(sz)$, on $R<|z|<1$,


$$
\int\log(1+|f_s-f|)\,d\mu
 \le 2\int_R^1[L_{\log}(sr)+L_{\log}(r)]r\,dr
 \le4\int_R^1 L_{\log}(r)r\,dr.
$$


Together with locally uniform convergence this proves $\Delta(f_s,f)\to0$. Uniform polynomial approximation of $f_s$ on the closed disk, with low-order correction exactly as above, gives for every N a real-coefficient polynomial $Q_N$ with exact first N coefficients and $\Delta(f,Q_N)<1/N$. Round high coefficients to obtain $P_N\in\mathbb Z[z]$. By (4) at p=1, $\int |P_N-Q_N|\,d\mu\le\eta_{N,1}\to0$, and $\log(1+u)\le u$ gives $\Delta(P_N,Q_N)\to0$. The triangle inequality yields $\Delta(P_N,f)\to0$.

Finally, if $\Delta(P_N,f)\to0$, write $g_N=f-P_N$. For any fixed $0<\epsilon<1$, Markov's inequality gives $\mu(|g_N|>\epsilon)\le\Delta(P_N,f)/\log(1+\epsilon)\to0$. Also $\int\log^+|g_N|\le\Delta(P_N,f)\to0$. Therefore


$$
\int\log|g_N|\,d\mu
 \le \log\epsilon\,\mu(|g_N|\le\epsilon)+\int\log^+|g_N|\,d\mu.
$$


The upper limit is at most $\log\epsilon$, for each $\epsilon\in(0,1)$; letting $\epsilon\downarrow0$ proves $\mathcal A_0(g_N)\to0$. If $g_N\equiv0$, the assertion is immediate. This closes the missing A0 endpoint with its actual geometric mean, not just a substitute topology, completing the entire Bergman question.


For unrestricted analytic functions with merely arbitrary radial boundary values, the boundary geometric mean rigidity is false if extended logarithms are allowed: [Lusin and Priwaloff (1925), §§33–34, p. 185](https://www.numdam.org/article/ASENS_1925_3_42__143_0.pdf#page=44) construct a nonzero holomorphic $h$ with zero radial limit almost everywhere. Then $f=1+h$ has boundary value 1 almost everywhere but is not a polynomial, with $M_\partial(f-1)=0$. This is why the boundary assertion uses the analytic Nevanlinna class; the radial assertion remains unrestricted.

## References and attribution

The positive Hardy and $p>1$ Bergman cases are established in Pritsker's work, where the classical integer approximation context is attributed to [Fekete (1923)](https://doi.org/10.1007/BF01504345) and [Ferguson (1980)](https://doi.org/10.1090/SURV/017), with [Duren–Schuster (2004), p. 31](https://doi.org/10.1090/surv/100) for Taylor partial sums. The bounded quotient characterization of the Nevanlinna class is classical; see [Conway (1995), §20.2, Theorem 2.10](https://doi.org/10.1007/978-1-4612-0817-4). The new result concerns the missing endpoint questions, not these classical tools.

## AI Usage

OpenAI Dot developed the arguments and prepared the exposition.

## AI Reviewers

An independent OpenAI Dot review checked the exact historical statements, mathematical proof, endpoint conventions and relevant prior literature. The degree indexing and pathological unrestricted-boundary distinction were clarified during review.
