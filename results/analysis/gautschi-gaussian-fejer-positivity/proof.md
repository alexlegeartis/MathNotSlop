# Positive Gaussian-weight Fejér quadratures at all orders (1997)

Alexey Kravatskiy

Research led by OpenAI Dot

Interpolatory quadrature for the Gaussian weight on $[0,c]$ has strictly positive weights at every order when the nodes are the affine images of the zeros of $T_n$ and $0<c\le\sqrt{101/100}$, or of $U_n$ and $0<c\le\sqrt{401/100}$. These ranges answer the two existence conjectures posed by Gautschi in 1997. The proof combines uniform analytic bounds for large orders with a finite exact Bernstein-polynomial certificate covering every parameter in the remaining orders.

## Original question

Gautschi ([1997, §3.3, p. 112](https://www.cs.purdue.edu/homes/wxg/selected_works/section_07/152.pdf#page=8)) conjectured that there exists $\bar c\in(1,2)$ such that Gaussian-weight interpolatory quadrature on $[0,c]$ at Chebyshev points of the first kind has positive weights for every order and every $0<c<\bar c$. For points of the second kind he conjectured the same with $\bar c\in(2,3)$. Here second-kind points are the zeros of $U_n$, not the extrema of $T_n$. We prove both existence statements with explicit, nonoptimal thresholds. No assertion concerning the different conjectures in his Section 4 is made.

**Theorem.**
For every $n\ge1$, all interpolatory weights of $e^{-x^2}\,dx$ on $[0,c]$ are positive at the affine images of the zeros of $T_n$ if $0<c\le\sqrt{101/100}$, and at those of $U_n$ if $0<c\le\sqrt{401/100}$.


## Uniform bounds at large orders

Write $t=(1+x)/2$, $s=c^2$, and $w_s(x)=e^{-st^2}$ on $[-1,1]$. The change of interval multiplies each weight by $c/2$. Let $P_n=T_n$ or $U_n$, with zeros $x_j=\cos\theta_j$, where $\theta_j=(2j-1)\pi/(2n)$ or $j\pi/(n+1)$ respectively. Put
$$
 L_j(x)=\frac{P_n(x)}{(x-x_j)P_n'(x_j)},\qquad
 W_j(w)=\int_{-1}^1L_j(x)w(x)\,dx .
$$
The following bounds follow from the classical Fejér formulas ([Fejér 1933](https://geodesic.mathdoc.fr/item/MZ_1933__37_168447/); [Sommariva 2013](https://doi.org/10.1016/j.camwa.2012.12.004)):
$$
 W_j(1)>\frac{\sin\theta_j}{n}\quad(T_n),\qquad
 W_j(1)>\frac{\sin\theta_j}{n+1}\quad(U_n).
$$
Indeed, discrete cosine orthogonality gives
$$
 W_j(1)=\frac2n\left(1-2\sum_{k=1}^{\lfloor n/2\rfloor}
 \frac{\cos(2k\theta_j)}{4k^2-1}\right).
$$
For even $n$ the last cosine vanishes. The infinite bracket is $(\pi/2)\sin\theta_j$ by the cosine series of $\sin\theta$. The absolute tail is at most $1/(2\lfloor n/2\rfloor+1)\le1/n$ by telescoping. Since $\sin\theta_j\ge1/n$, the bracket is at least $(\pi/2-1)\sin\theta_j$. For $U_n$ put $m=n+1$. Discrete sine orthogonality gives
$$
 W_j(1)=\frac{4\sin\theta_j}{m}
 \sum_{\substack{1\le k\le n\\k\ \mathrm{odd}}}\frac{\sin(k\theta_j)}{k}.
$$
The infinite odd sine series equals $\pi/4$. The geometric partial sums over odd $k$ have modulus at most $1/\sin\theta_j$. By summation by parts the omitted tail is at most $1/(k_0\sin\theta_j)\le1/2$, where $k_0$ is the first odd integer at least $m$ and $\sin\theta_j\ge2/m$. This proves the bounds.

For any $C^2$ weight $w$ define
$$
 H_j(x)=\frac{w(x)-w(x_j)}{x-x_j}
       =\int_0^1w'(x_j+u(x-x_j))\,du .
$$
The continuous diagonal extension satisfies $\|H_j\|_\infty\le\|w'\|_\infty$ and $\|H'_j\|_\infty\le\|w''\|_\infty/2$. Splitting the weight gives the exact identity
$$
 W_j(w)=w(x_j)W_j(1)+\frac{1}{P_n'(x_j)}
 \int_{-1}^1 P_n(x)H_j(x)\,dx .
$$
For $w_s$, $\|w_s'\|_\infty\le\sqrt{s/(2e)}\le1$ if $0\le s\le4.01$ and $\|w_s''\|_\infty\le s/2$, since $w_s'=-st e^{-st^2}$ and $w_s''=(s/2)(2st^2-1)e^{-st^2}$. Here $|2z-1|e^{-z}\le1$ for $z\ge0$.

For $T_n$ and $0\le s\le1.01$, substituting $x=\cos\theta$ and integrating by parts gives
$$
 \left|\int_{-1}^1 T_nH_j\right|
 \le\frac{2\|H_j\|_\infty+(\pi/2)\|H'_j\|_\infty}{n}<\frac3n .
$$
The boundary term vanishes. Since $|T_n'(x_j)|=n/\sin\theta_j$ and $w_s(x_j)>1/3$, all weights are positive for $n\ge16$.

For $U_n$ and $0\le s\le S=4.01$ the same substitution followed by integration by parts gives
$$
 \left|\int_{-1}^1 U_nH_j\right|
 =\left|\int_0^\pi\sin(m\theta)H_j(\cos\theta)\,d\theta\right|
 \le\frac{2\|H_j\|_\infty+2\|H'_j\|_\infty}{m}<\frac{4.1}{m}.
$$
The boundary term is bounded by $2\|H_j\|_\infty$. Moreover,
$$
 \frac{\sin\theta}{w_s(\cos\theta)}
 \le2e^S\sqrt{u}\,e^{-Su}\le\frac{2e^S}{\sqrt{2Se}}<30,
 \qquad u=1-t.
$$
This follows from $t^2\le t$ and $\sin\theta=2\sqrt{tu}$. As $|U_n'(x_j)|=m/\sin^2\theta_j$,
$$
 W_j(w_s)>\frac{\sin\theta_j}{m}
 \left(w_s(x_j)-\frac{4.1\sin\theta_j}{m}\right)>0
 \quad(n\ge128).
$$
The elementary numerical bounds follow from $2<e<11/4$ and $e^{1/100}\le100/99$: thus $e^{1.01}<3$, $e^{4.01}<60$, and $2Se>16$.

## A finite exact certificate for the remaining orders

The ranges are $1\le n\le15$ with $S=101/100$ and $1\le n\le127$ with $S=401/100$. We certify positivity on the entire interval $0\le s\le S$; no sampling of the parameter is needed.

Set $d=30$ and
$$
 E_d(s,t)=\sum_{r=0}^d\frac{(-s)^rt^{2r}}{r!}.
$$
For $0\le t\le1$ the Taylor remainder is bounded by $S^{31}/31!<10^{-12}$, since $5^{31}10^{12}<31!$. Define the Bernstein basis $\mathcal B_i(v)=\binom di v^i(1-v)^{d-i}$. The coefficient functions in the representation $E_d(s,t)=\sum_{i=0}^d\mathcal B_i(s/S)b_i(t)$ are
$$
 b_i(t)=\sum_{r=0}^{i}\frac{(-S)^r\binom ir}{r!\binom dr}\,t^{2r}.
$$
This is the identity $v^r=\sum_{i=r}^d\binom ir\mathcal B_i(v)/\binom dr$.

Put $Q_k(t)=T_k(2t-1)$ or $U_k(2t-1)$, according to the family. The rational moments and coefficients are
$$
 M_{kr}=\int_0^1Q_k(t)t^{2r}\,dt
       =\sum_h\frac{[t^h]Q_k(t)}{h+2r+1},\qquad
 C_{ik}=\sum_{r=0}^i\frac{(-S)^r\binom ir}{r!\binom dr}M_{kr}.
$$
The polynomial recurrence is $Q_0=1$, $Q_1=2t-1$ or $4t-2$, and $Q_{k+1}=(4t-2)Q_k-Q_{k-1}$. These quantities are rational.

The modified-moment quadrature formulas ([Sommariva 2013, §§2–3](https://www.math.unipd.it/~alvise/PAPERS/fejer_v2.pdf)) follow from the same discrete orthogonalities. For the normalized integrals on $[0,1]$, the Taylor-polynomial weights are positive prefactors times $\sum_i\mathcal B_i(s/S) F_{nji}$, where
$$
 F_{nji}=
 \begin{cases}
 C_{i0}+2\displaystyle\sum_{k=1}^{n-1}C_{ik}T_k(x_j),& T_n,\\
 \displaystyle\sum_{k=0}^{n-1}C_{ik}U_k(x_j),& U_n .
 \end{cases}
$$
The prefactors are $1/n$ and $2\sin^2\theta_j/(n+1)$, respectively. Replacing the Taylor polynomial by the exact weight changes the corresponding numerator by at most $(2n-1)10^{-12}$ or $n(n+1)10^{-12}/2$, since $|T_k(x)|\le1$ and $|U_k(x)|\le k+1$ on $[-1,1]$. Both are below $10^{-8}$.

### Integer recurrences and bounds

Use $D=10^{140}$. Define the rational Machin approximation
$$
 P=\left\lfloor D\left(
 16\sum_{k=0}^{109}\frac{(-1)^k}{(2k+1)5^{2k+1}}
 -4\sum_{k=0}^{109}\frac{(-1)^k}{(2k+1)239^{2k+1}}
 \right)\right\rfloor.
$$
The alternating-series remainders give $|P/D-\pi|<2/D$. For each node take $A=\lfloor P(2j-1)/(2n)\rfloor$ or $\lfloor Pj/(n+1)\rfloor$, respectively. Set
$$
 Z=\lfloor A^2/D\rfloor,\quad R_0=D,\quad
 R_k=\left\lfloor\frac{R_{k-1}Z}{D(2k-1)(2k)}\right\rfloor
 \quad(1\le k\le100),\quad X=\sum_{k=0}^{100}(-1)^kR_k.
$$
Set $V_0=D$, $V_1=X$ or $2X$, and $V_k=\lfloor2XV_{k-1}/D\rfloor-V_{k-2}$ for $k\ge2$. Finally let $B_{ik}=\lfloor DC_{ik}\rfloor$, multiplying this integer by two after flooring when the family is $T_n$ and $k>0$. The exact integers
$$
 J_{nji}=\sum_{k=0}^{n-1}B_{ik}V_k
$$
satisfy the following finite bounds. Each row ranges over $1\le j\le n$ and $0\le i\le30$.
$$
\begin{array}{c|r|r|r|c}
 & n\text{ range}&\text{triples}&
 \lfloor10^{12}\min J_{nji}/D^2\rfloor&(n,j,i)\\\hline
 T_n&1\!:\!15&3720&52431058499&(15,1,30)\\
 U_n&1\!:\!127&251968&27987966952&(4,1,30)
\end{array}
$$
The last column gives an attaining triple. The table is a finite integer-arithmetic certificate: compute $M_{kr}$ from the displayed polynomial recurrence, $C_{ik}$ from the rational sum, and $B_{ik},V_k,J_{nji}$ from their floor recurrences. In particular every $J_{nji}>D^2/10000$.

To bound rounding, first $|A/D-\theta_j|<3/D$ and $|Z/D-\theta_j^2|<21/D$, using $\pi<22/7$. Since $0\le Z/D<10$, we have $0\le R_k/D\le5$. Comparing the recurrence with the exact Taylor terms $\theta_j^{2k}/(2k)!$, the first error is below $12/D$. For subsequent terms the exact multiplier is at most $10/12<1$, the error from $Z/D$ is at most $5\cdot21/(12D)$, and each floor costs less than $1/D$. Thus each error increases by less than $10/D$ per step. Summing and bounding the cosine Taylor remainder by $4^{202}/202!<1/D$ gives $|X/D-x_j|<10^6/D$.

Let $E_k$ be the absolute error between $V_k/D$ and $T_k(x_j)$ or $U_k(x_j)$. For $k\le126$, using $|X/D|<1.5$ and the polynomial bounds above,
$$
 E_k\le3E_{k-1}+E_{k-2}+\frac{256\cdot10^6+1}{D}.
$$
As $E_0=0$ and $E_1\le2\cdot10^6/D$, induction yields $E_k\le10^9 5^k/D<10^{-40}$. Also $|C_{ik}|\le (k+1)e^S<60(k+1)$, as $\binom ir/\binom dr\le1$. The rounding error in each normalized coefficient $B_{ik}/D$ is less than $2/D$. Consequently each of the at most 127 terms in $J_{nji}/D^2-F_{nji}$ is bounded in absolute value by $20000\cdot10^{-40}+256/D$. Hence
$$
 |J_{nji}/D^2-F_{nji}|<10^{-30},\qquad
 F_{nji}>10^{-4}-10^{-30}.
$$
The Bernstein basis is nonnegative and sums to 1, so subtracting the Taylor-numerator error $10^{-8}$ leaves a strictly positive numerator throughout $0\le s\le S$. All prefactors are positive, proving the theorem for the remaining orders.

## Related results and stability

The unweighted positivity and trigonometric quadrature formulas are classical ([1933](https://geodesic.mathdoc.fr/item/MZ_1933__37_168447/)). Sommariva ([2013](https://doi.org/10.1016/j.camwa.2012.12.004)) derives weighted modified-moment formulas for general weight functions; these identities are not new here. Sloan and Smith ([1980](https://doi.org/10.1137/0717001); [1982](https://doi.org/10.1137/0719027)) study convergence and asymptotic positivity of product-integration rules. In fact, the large-order estimates above apply with weight-dependent constants to every fixed strictly positive $C^2$ weight: replace the explicit Gaussian derivative bounds by $\|w'\|_\infty,\|w''\|_\infty$ and use $\min w>0$. Consequently the ratio of the sum of absolute weights to the total mass is eventually exactly one for every fixed finite Gaussian interval. This does not claim that the ratio decreases monotonically. The point of the theorem is the simultaneous control of every order over the two explicit Gaussian parameter intervals, not a new general asymptotic convergence theorem.


## AI Usage

OpenAI Dot developed the proof and exposition.

## AI Reviewers

A separate OpenAI Dot research agent independently checked the original question, the analytic estimates, the exact finite certificate, and related literature.
