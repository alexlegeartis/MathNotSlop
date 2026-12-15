# Trigonometric Determinantal Processes That Are Not Block Factors

Alexey Kravatskiy · OpenSmallProblems · 15 December 2026

## Abstract

We answer Question 9.5 of Lyons and Steif and Question 5.4 of Lyons negatively. For each degree $m\ge2$ we give a real, even trigonometric symbol whose stationary determinantal process is not a block factor of any finite length. The simplest example is $f(z)=|z^2-(6/5)z+1|^2/16$. Its probabilities of consecutive ones contain an irrational oscillation at the exponential rate of the whole sequence. A fixed window of independent inputs would force this oscillation to have finite order.

## 1. The question and the examples

On the unit circle $\mathbb T$ with normalized Haar measure, let $f:\mathbb T\to[0,1]$ be measurable. The stationary determinantal process with symbol $f$ is the binary process on $\mathbb Z$ specified by

$$
\Pr(X_i=1\text{ for all }i\in A)=\det[\widehat f(i-j)]_{i,j\in A}
 \qquad(A\subseteq\mathbb Z\text{ finite}).
$$

For a trigonometric polynomial of degree $m$, this kernel vanishes at distances greater than $m$, so the process is $m$-dependent by factorization of determinants. Lyons and Steif [1, Question 9.5] and Lyons [2, Question 5.4] ask whether it has the law of $X_i=g(U_i,\ldots,U_{i+m})$ for a measurable $g$ and i.i.d. inputs. Broman [3] proved this for $m=1$.

**Theorem 1.** For each $m\ge2$, put

$$
p_2(z)=z^2-\tfrac65 z+1,\qquad
 p_m(z)=p_2(z)(z^{m-2}-1)\quad(m>2),\qquad
 f_m(z)=4^{-m}|p_m(z)|^2.
$$

The process with symbol $f_m$ is not a block factor of i.i.d. inputs of any finite window length, regardless of the input alphabet.

Indeed the roots of $p_2$ are $w=(3+4i)/5$ and $\bar w$. The number $w$ is not a root of unity: otherwise $w+\bar w=6/5$ would be a rational algebraic integer. Thus all $m$ roots of $p_m$ are distinct and on the unit circle. Each linear factor has modulus at most two there, so $0\le f_m\le1$. The constant and leading coefficients of $p_m$ are nonzero, giving degree exactly $m$ for $f_m$.

The obstruction concerns a fixed finite window. It does not contradict the Bernoulli isomorphism theorem in [1, Section 3]. General separations of finite dependence from block factors include [4] and [5]; here the issue is the special class of Hermitian Toeplitz kernels.

## 2. A necessary condition on run probabilities

For a binary process write $a_N=\Pr(X_0=\cdots=X_{N-1}=1)$ with $a_0=1$. A finite window can be shifted to start at index zero, by stationarity of the inputs.

**Lemma 2.** Suppose $X_i=g(U_i,\ldots,U_{i+s-1})$ for some $s\ge1$ and i.i.d. inputs. Assume $a_{sn}^{1/n}\to r>0$. If the generating function

$$
G_s(z)=\sum_{n\ge0}a_{sn}z^n
$$

has a pole at $z=(r\zeta)^{-1}$ with $|\zeta|=1$, then $\zeta$ is a root of unity.

*Proof.* Group the inputs into independent consecutive blocks $Y_j$ of length $s$, of common law $\nu$. The event that the $s$ outputs starting at $js$ are all one is a function $W(Y_j,Y_{j+1})$ with values zero and one. Define on complex $L^2(\nu)$

$$
(Tg)(x)=\int W(x,y)g(y)\,d\nu(y).
$$

The operator is positive in the order sense and compact since the kernel is square integrable. Independence gives $a_{sn}=\int T^n\mathbf1\,d\nu$. Since $|Tg|\le\|g\|_2\mathbf1$ and likewise for the adjoint, we have

$$
\|T^{n+2}\|\le a_{sn}\le\|T^n\|.
$$

Indeed, bound both outer factors in the pairing of $T^{n+2}g$ with a unit vector. Thus the spectral radius of $T$ is $r$. Inside $|z|<1/r$, the function $G_s(z)$ equals $\int(I-zT)^{-1}\mathbf1\,d\nu$. The pole implies $r\zeta$ belongs to the spectrum; otherwise the resolvent would extend the function analytically there. By compactness, $r\zeta$ is an eigenvalue.

The cyclicity of the peripheral spectrum of a positive compact operator now suffices [6, pp. 1–2]. We include the argument for this kernel, without an irreducibility assumption. Take $Tu=r\zeta u$, $u\ne0$, let $S=\{|u|>0\}$, and let $B$ be the integral operator restricted to $S\times S$. Then $B|u|\ge r|u|$, and the spectral radius of $B$ is $r$: the lower bound follows by iteration, the upper bound from domination of every power by the corresponding power of $T$.

For $t>r$, let $v_t=(tI-B^*)^{-1}\mathbf1$ on $S$. The Neumann series is nonnegative, and pairing with $|u|$ gives

$$
\|v_t\|_2\|u\|_2\ge\frac{\|u\|_1}{t-r}.
$$

The unit vectors $h_t=v_t/\|v_t\|_2$ satisfy $(tI-B^*)h_t\to0$ as $t\downarrow r$. Compactness of $B^*$ and $r>0$ yield a norm-convergent subsequence, with nonnegative unit limit $h$ satisfying $B^*h=rh$.

On $A=\{h>0\}$, we have $B|u|=r|u|$ almost everywhere by pairing the nonnegative difference with $h$. Also $B\mathbf1_{S\setminus A}=0$ there by the same pairing. For almost every $x\in A$, equality in the triangle inequality for $Bu(x)$ therefore implies

$$
\frac{u(y)}{|u(y)|}=\zeta\,\frac{u(x)}{|u(x)|}
 \quad\text{for }W(x,y)|u(y)|\,d\nu(y)\text{-almost every }y\in A .
$$

Consequently $|u|(u/|u|)^j$ on $A$ is a nonzero eigenvector of the restriction to $A\times A$ with eigenvalue $r\zeta^j$ for every $j\ge1$. This restriction is compact, so these eigenvalues cannot all be distinct. □

## 3. The Toeplitz determinant

**Lemma 3.** Let $p$ be a monic real polynomial of degree $m$ with distinct roots $r_1,\ldots,r_m$ on $\mathbb T$. For symbol $4^{-m}|p|^2$, put $L=N+m$ and $V_L=(r_j^a)_{0\le a<L,\,1\le j\le m}$. Then

$$
a_N=4^{-mN}\frac{\det(V_L^*V_L)}{|\det V_m|^2}.
$$

*Proof.* Let $C$ have $N$ rows of length $L$, the coefficients of $z^a p(z)$ in increasing order for $0\le a<N$. The Toeplitz matrix is $4^{-m}CC^*$ by Fourier orthogonality. We have $CV_L=0$. The last $N$ columns of $C$ are triangular with diagonal one, so write $C=[D\ E]$ with $|\det E|=1$. Put $M=E^{-1}D$. Then

$$
C=E[M\ I],\qquad V_L=\begin{pmatrix}I\\-M\end{pmatrix}V_m .
$$

Thus $\det(CC^*)=\det(I+MM^*)=\det(I+M^*M)=\det(V_L^*V_L)/|\det V_m|^2$. □

*Proof of Theorem 1.* Write $\xi=w^2$, also of infinite order. For $m=2$ Lemma 3 gives exactly

$$
a_N=16^{-N}\frac{(N+2)^2-|1+\xi+\cdots+\xi^{N+1}|^2}{|1-\xi|^2}.
$$

For all $m$ the same oscillation survives. The Gram matrix has diagonal $L$ and off-diagonal entries $\sum_{a=0}^{L-1}\eta_{ij}^a$ with $\eta_{ij}=\bar r_i r_j\ne1$ for $i\ne j$. The identity and the transpositions in its determinant give

$$
\det(V_L^*V_L)
 =L^m-L^{m-2}\sum_{i<j}\frac{2-\eta_{ij}^{L}-\bar\eta_{ij}^{L}}{|1-\eta_{ij}|^2}
 +R(L).
$$

Each remaining permutation moves at least three indices. Expanding its geometric sums, $R(L)$ is a finite sum of terms $L^k\alpha^L$ times constants with $k\le m-3$ and $|\alpha|=1$; for $m=2$ it vanishes.

Fix any $s\ge1$, and set $N=sn$. It follows that $a_{sn}^{1/n}\to r=4^{-ms}$. In $a_{sn}/r^n$ the pair $w,\bar w$ contributes a term with frequency $\xi^s$ whose polynomial coefficient has leading term

$$
\frac{s^{m-2}\xi^m}{|\det V_m|^2|1-\xi|^2}\,n^{m-2}.
$$

No other transposition contributes this frequency. All other ratios are roots of unity or roots of unity times $w^{\pm1}$, and even after taking $s$th powers none of these, nor $\bar\xi^s$, equals $\xi^s$. The lower-degree terms cannot cancel the leading coefficient.

Since $\sum_{n\ge0} n^k z^n=(z\,d/dz)^k(1-z)^{-1}$ has a pole of order $k+1$ at one, $G_s$ has a pole of order $m-1$ at $(r\xi^s)^{-1}$. Lemma 2 rules out a window of length $s$. □

### Higher dimensions

The second part of [1, Question 9.5] also has a negative answer. On $\mathbb T^d$ use the symbol $f_m(z_1)$ depending on the first coordinate alone. The process restricted to the first coordinate axis has the one-dimensional law above. A finite-window factor on $\mathbb Z^d$ would restrict to a finite-window factor on that axis: at each first coordinate group the finitely many transverse input positions used by the window into one i.i.d. vector. This contradicts Theorem 1.

**AI usage.** OpenAI Dot developed the argument and drafted this note.

## References

1. R. Lyons and J. E. Steif. [Stationary determinantal processes: phase multiplicity, Bernoullicity, entropy, and domination](https://rdlyons.pages.iu.edu/pdf/dyn.pdf#page=53). Duke Math. J. 120 (2003), 515–575, Question 9.5.

2. R. Lyons. [Determinantal probability: basic properties and conjectures](https://rdlyons.pages.iu.edu/pdf/icm-pub.pdf#page=21). Proc. ICM 2014, vol. IV, 137–161, p. 157, Question 5.4.

3. E. I. Broman. [One-dependent trigonometric determinantal processes are two-block-factors](https://doi.org/10.1214/009117904000000595). Ann. Probab. 33 (2005), 601–609.

4. R. M. Burton, M. Goulet and R. Meester. [On 1-dependent processes and $k$-block factors](https://doi.org/10.1214/aop/1176989014). Ann. Probab. 21 (1993), 2157–2168.

5. A. E. Holroyd and T. M. Liggett. [Finitely dependent coloring](https://doi.org/10.1017/fmp.2016.7). Forum Math. Pi 4 (2016), e9.

6. J. Glück. [Growth rates and the peripheral spectrum of positive operators](https://arxiv.org/pdf/1512.07483). arXiv:1512.07483, Introduction and Section 2.
