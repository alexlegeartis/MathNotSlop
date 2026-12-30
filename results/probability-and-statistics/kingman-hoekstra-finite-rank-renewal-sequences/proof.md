# Finite-Rank Markov Chains and the Realization of Renewal Sequences (1983)

Alexey Kravatskiy

Research led by OpenAI Dot

## Abstract

A countable-state discrete-time Markov chain whose transition matrix has finite ordinary algebraic rank admits a finite-state realization of each prescribed scalar diagonal renewal sequence. More precisely, such a sequence is realizable if and only if its possibly defective first-return law, conditioned on returning, is discrete phase-type, with the zero return law allowed. The equivalent rational generating-function criterion can be checked on finitely many decimations, using a single explicit period obtained from the phases of its poles. The proof combines a visibility lemma for positive finite-rank operators with peripheral spectral cyclicity and the classical characterization of discrete phase-type distributions. This answers the question attributed to Kingman (1973) and explicitly posed by Hoekstra (1983).


## 1. Original question

Let $S$ be a countable state space. A time-homogeneous Markov chain on $S$ is of finite rank if its transition kernel admits a finite decomposition
$$
 P(A\mid x)=\sum_{j=1}^r a_j(x)B_j(A).
$$
In [Hoekstra (1983), Definition 1.1.1 and Theorem 1.1.4](https://doi.org/10.6100/IR108664), the $B_j$ may be taken to be probability measures and the $a_j$ bounded real functions, not necessarily nonnegative. On a countable space this is precisely ordinary finite algebraic rank of the transition matrix. Indeed, use the column convention $P_{ij}=\mathbb P(X_1=i\mid X_0=j)$; all columns belong to the same finite-dimensional subspace of $\ell^1(S)$, which is closed, and $P$ is a bounded operator on that space. Conversely, if the columns span a finite-dimensional space, choose a basis of actual probability columns. Their coordinates are bounded, by norm equivalence in the finite-dimensional space and the fact that every column has $\ell^1$ norm one. The decomposition above follows.

In his doctoral thesis, [Section 3.5, pp. 91–92, Eq. (3.5.18)](https://pure.tue.nl/ws/files/2152330/108664.pdf#page=97), Hoekstra attributes the following question to [Kingman (1973), cited in his reference 19](https://pure.tue.nl/ws/files/2152330/108664.pdf#page=137). Let $(u_n)$ be a renewal sequence realized by some denumerable Markov chain, with $u_n=\mathbb P(X_n=x\mid X_0=x)$ for a fixed state $x$:
> For which sequences $(u_n)$ can the chain be taken of finite rank?
>
> [Hoekstra (1983), Section 3.5, p. 91.](https://pure.tue.nl/ws/files/2152330/108664.pdf#page=97)
We answer this precise formulation, attributed there to Kingman's 1973 chapter. Hoekstra already notes that when the renewal sequence of a finite-rank chain converges, its convergence is exponential. In particular his example $u_n=1/(n+1)$ is excluded.

Write $u_0=1$, and let $f_n$ be the first-return probabilities for $n\ge1$. They are nonnegative, $\sum_{n\ge1}f_n\le1$, and the renewal identity determines them uniquely:
$$
 u_n=\sum_{k=1}^n f_k u_{n-k}\quad(n\ge1).
$$
With $U(z)=\sum_{n\ge0}u_nz^n$ and $F(z)=\sum_{n\ge1}f_nz^n$, this is $U(z)=1/(1-F(z))$, initially for $|z|<1$, also as a formal power series. Conversely every such nonnegative subprobability $(f_n)$ gives a renewal sequence, realizable by an age chain using the conditional hazards of the return time. The mass missing at infinity corresponds to never returning. We do not restrict to recurrent or irreducible chains.

**Theorem 1.**
For a possibly defective renewal sequence $u$ with first-return generating function $F$, the following conditions are equivalent.

1. $u$ is realizable by a countable-state Markov chain of finite ordinary algebraic rank.
2. $u$ is realizable by a finite-state Markov chain.
3. The first-return law is zero, or, conditional on eventual return, the first-return time has a discrete phase-type law (the absorption time of a finite-state discrete-time Markov chain).
4. $F$ is rational and there exists a positive integer $H$ such that all the subsequential generating functions
$$
 F_j(w)=\sum_{k\ge0} f_{Hk+j}w^k,
 \qquad 0\le j<H,\qquad f_0=0,
$$
are polynomials (possibly zero), or have a unique pole of minimum modulus.

Moreover, in condition (4) it suffices to take $H$ equal to the least common multiple of the orders of the root-of-unity phases $\zeta/|\zeta|$ of all finite poles $\zeta$ of $F$, taking $H=1$ for an empty list. This includes polynomial $F$.


Thus the period is determined by the poles of the scalar rational function itself. The assertion concerns exact realization of the one renewal sequence, not simultaneous preservation of the original chain's other observables or its whole path law.

## 2. Visibility of the spectral radius

Let $T$ be a bounded positive finite-rank operator on $\ell^1(S)$, $a\in\ell^1(S)_+$ and $b\in\ell^\infty(S)_+$. Define
$$
 g_n=\langle b,T^na\rangle,\qquad G(z)=\sum_{n\ge0}g_nz^n .
$$
The function $G$ is rational: for $n\ge1$, the vectors $T^na$ evolve under the finite-dimensional restriction of $T$ to its range, while $g_0$ contributes only a constant term.

Call a state $i$ accessible if $(T^\ell a)_i>0$ for some $\ell\ge0$, and coaccessible if $\langle b,T^m e_i\rangle>0$ for some $m\ge0$. Let $D$ be the intersection of these two sets. Denote by $A$ the compression of $T$ to $\ell^1(D)$, and by $a_D,b_D$ the restrictions of the vectors. If $D$ is empty then $g_n=0$ for all $n$. Otherwise, $A$ is still bounded, positive and of finite rank, and
$$
 g_n=\langle b_D,A^na_D\rangle\quad(n\ge0).
$$
To see this, expand the scalar product as a sum over finite directed paths, with nonnegative weights. Every positive-weight contribution begins in the support of $a$ and ends in the support of $b$. Every state on that path is therefore in $D$. Conversely all contributions internal to $D$ are included. Tonelli's theorem justifies the expansion on a countable space. Accessibility and coaccessibility inside $D$ persist after compression, since a path into any such state and a path out of it concatenate to a path entirely in $D$.

**Lemma 1 (visibility).**
If $D$ is nonempty and $r=r(A)$ is the spectral radius of the compressed operator, then
$$
 \limsup_{n\to\infty} g_n^{1/n}=r.
$$
If $r=0$, the sequence has finite support.


**Proof.**
The operator norm spectral radius formula and the bounded vectors give the upper bound. If $r=0$, the restriction of $A$ to its finite-dimensional range is nilpotent, and one additional multiplication by $A$ shows that $A$ itself is nilpotent. Hence $g$ has finite support.

Suppose $r>0$. Positivity on the complex Banach lattice implies $r\in\sigma(A)$ [Schaefer (1974), Chapter V](https://doi.org/10.1007/978-3-642-65970-6). Since $A$ has finite rank, $r$ is a pole of its resolvent, of some order $k\ge1$. The nonzero leading Laurent coefficient
$$
 L=\lim_{s\downarrow r}(s-r)^k(sI-A)^{-1}
$$
exists in operator norm and is positive. In fact for real $s>r$ the series
$$
 (sI-A)^{-1}=\sum_{n\ge0}s^{-n-1}A^n
$$
converges in operator norm by the spectral radius formula, and its terms are positive. Positivity passes to the limit. Some $Le_j$ is nonzero, because the finite-support vectors are dense in $\ell^1(D)$; consequently some coordinate $L_{ij}>0$. Thus the scalar resolvent entry $\langle e_i^*,(sI-A)^{-1}e_j\rangle$ has a pole of order $k$ at $r$. The series $\sum_{n\ge0}(A^n)_{ij}z^n$ has radius exactly $1/r$: it converges for $|z|<1/r$ and has a pole at $z=1/r$. Therefore
$$
 \limsup_{n\to\infty}((A^n)_{ij})^{1/n}=r.
$$
By accessibility and coaccessibility after compression, there are finite $\ell,m\ge0$ such that $(A^\ell a_D)_j>0$ and $\langle b_D,A^me_i\rangle>0$. By nonnegativity,
$$
 \begin{split}
 g_{n+\ell+m}
 &=\langle b_D,A^m A^n A^\ell a_D\rangle\\
 &\ge\langle b_D,A^me_i\rangle (A^n)_{ij}(A^\ell a_D)_j .
 \end{split}
$$
Taking the limit superior of the shifted roots proves the lower bound.


The lemma ensures that a peripheral radius cannot be invisible to the scalar observation once the irrelevant states have been removed.

## 3. A single period for all decimations

We use the classical cyclicity theorem of [Lotz (1968), Theorems 4.9–4.10](https://doi.org/10.1007/BF01110453): if the positive spectral radius of a bounded positive operator on a complex Banach lattice is a resolvent pole, its peripheral spectrum is cyclic. See also [Schaefer (1974), Theorem V.4.9 and its corollary](https://doi.org/10.1007/978-3-642-65970-6) and [Glück (2016), Known Results 2.2(b)](https://arxiv.org/abs/1512.07483v2). A positive finite-rank operator with positive spectral radius meets these hypotheses. Its nonzero spectrum is finite, so every peripheral eigenvalue divided by the spectral radius is a root of unity.

Consider $g_n,G$ as above. If $G$ is a polynomial there is nothing to prove. Otherwise, write the associated exponential-polynomial expansion for all sufficiently large $n$:
$$
 g_n=\sum_{\lambda\in\Lambda}P_\lambda(n)\lambda^n ,
$$
where $\Lambda$ is the finite set of reciprocals of the poles of $G$, and each $P_\lambda$ is a nonzero polynomial. Let $H$ be the least common multiple of the orders of those $\lambda/|\lambda|$ which are roots of unity, with $H=1$ for the empty list.

Fix $0\le j<H$. Then
$$
 h_k=g_{Hk+j}=\langle b,(T^H)^kT^ja\rangle
$$
is again an observation of a positive finite-rank operator, with nonnegative input. If $h$ has finite support, its generating function is a polynomial. Otherwise, Lemma 1 applied to this observation shows that $\limsup h_k^{1/k}=s>0$ is the spectral radius of the corresponding compressed operator. Each reciprocal pole $\mu$ of $\sum_{k\ge0}h_kw^k$ is a nonzero eigenvalue of that operator, by the resolvent representation. Every reciprocal pole of maximum modulus has $|\mu|=s$, by the Cauchy–Hadamard formula. Cyclicity implies that $\mu/|\mu|$ is a root of unity.

On the other hand, substituting $n=Hk+j$ into the exponential-polynomial expansion proves $\mu=\lambda^H$ for some $\lambda\in\Lambda$: equal powers may combine or cancel, but no new roots can occur. Hence
$$
 (\lambda/|\lambda|)^H=\mu/|\mu|
$$
is a root of unity. It follows that $\lambda/|\lambda|$ is a root of unity, and its order divides $H$ by definition. Thus $\mu=|\lambda|^H$ is positive real. All maximum-modulus reciprocal poles must coincide at $s$, and there is exactly one distinct minimum-modulus pole. Its multiplicity need not be one.

Taking $H$ from the phases of the poles rather than their reciprocals gives the same period. This proves the claimed decimation property for every scalar observation of the specified form.

## 4. First returns and the finite realization

Assume (1) of Theorem 1. With the column convention, compress the transition matrix to $S\setminus\{x\}$ to obtain the substochastic matrix $Q$. Put $a_i=P_{i,x}$ and $b_i=P_{x,i}$ there. Then $Q$ is positive, bounded and finite rank on $\ell^1$, with $a\in\ell^1_+$, $b\in\ell^\infty_+$, and first returns are
$$
 f_1=P_{x,x},\qquad f_{n+2}=\langle b,Q^na\rangle,\quad n\ge0.
$$
In particular $F(z)=f_1z+z^2G(z)$ where $G$ is the scalar generating function above. This is rational, and the finite nonzero poles of $F$ and $G$ coincide. Both are analytic at zero. Each residue subsequence of $f$ differs from a residue subsequence of $g$ only by an index shift and finitely many initial terms. Such changes do not introduce or remove finite nonzero poles of a rational power series, as follows also from its eventual exponential-polynomial expansion. Thus Section 3 yields condition (4) with the explicit $H$ determined solely by $F$.

For the converse, [O'Cinneide's characterization (1990)](https://doi.org/10.1080/15326349908807134) states that a probability distribution on nonnegative integers is discrete phase-type precisely when some positive integer period makes each subsequential generating function polynomial or rational with a unique pole of minimum modulus. The exact discrete theorem is also stated in [Maier (1993), Theorem 2.1](https://doi.org/10.1016/0377-0427(93)90040-I) and [Maier–O'Cinneide (1992), Theorem 1.2](https://doi.org/10.1017/S0021900200106655). It can be obtained from Soittola's positive rational-series theorem [Soittola (1976)](https://doi.org/10.1016/0304-3975(76)90084-0) together with the fact that a summable nonnegative rational-realizable sequence is proportional to a discrete phase-type distribution [Maier–O'Cinneide (1992)](https://doi.org/10.1017/S0021900200106655).

Suppose (4) holds, and let $p=\sum_{n\ge1}f_n$. If $p=0$, take two states $x,c$, with transition from $x$ to the absorbing cemetery $c$ with probability one. If $p>0$, the probability law $f_n/p$ on positive integers has the same pole condition as $F$, hence is discrete phase-type. This proves (3).

For concreteness, use row-stochastic notation for the finite-chain construction. Write $\alpha$ for the initial probability row among transient phases, $T$ for their finite substochastic transition matrix, and $d=(I-T)\mathbf 1$ for the absorption probabilities. The normalized first-return law is supported on positive integers, so $\alpha\mathbf1=1$ and
$$
 f_n=p\,\alpha T^{n-1}d,\qquad n\ge1 .
$$
Construct a chain with distinguished state $x$, the transient phases and an absorbing cemetery $c$ (omit $c$ if $p=1$). The row at $x$ has self-loop probability $p\alpha d$, transitions to the phases given by $p\alpha T$, and probability $1-p$ of entering $c$. These sum to one because $d+T\mathbf 1=\mathbf 1$. The phase rows use $T$ for transitions among phases and their missing probabilities $d_i$ to return to $x$; the cemetery is absorbing. Thus the first-return probabilities at $x$ are
$$
 p\alpha d\quad(n=1),\qquad
 (p\alpha T)T^{n-2}d=p\alpha T^{n-1}d\quad(n\ge2).
$$
They agree with $f$, including the missing return mass $1-p$. By the renewal identity all diagonal probabilities $u_n$ agree. This proves (2). In the case $p=1$, every phase reachable from $x$ returns to $x$ almost surely, so removing inaccessible states leaves a finite recurrent class containing $x$. Finally (2) implies (1) immediately. If a countably infinite state space is required, add countably many inaccessible states all having the same existing transition column; the rank remains finite. This completes the proof of Theorem 1.

## 5. Why rationality alone is insufficient

The pole criterion is stronger than rationality. For $0<r<1$ and $\theta/(2\pi)$ irrational, let $f_n=C r^n(1+\cos n\theta)$ for $n\ge1$, with $C$ chosen to make the sum one. The generating function is rational, with reciprocal poles $r,re^{i\theta},re^{-i\theta}$, all distinct and of the same modulus. The latter two phases are not roots of unity, giving $H=1$. The pole condition fails, so the resulting renewal sequence has no finite-rank Markov realization. Irrational-rotation obstructions in positive realization theory are classical; see the discussion in [Vidyasagar (2011)](https://doi.org/10.1007/s00498-011-0066-7). Hoekstra's earlier nonrational example is also outside the realizable class.

## 6. Related Work

[Hoekstra (1983)](https://doi.org/10.6100/IR108664) obtained necessary asymptotic conditions on such renewal sequences from a finite matrix representation of the kernel. [Hoekstra and Steutel (1984)](https://doi.org/10.1016/0024-3795(84)90071-5) give ergodic, central-limit and extreme-value theorems for finite-rank chains, using spectral properties of finite matrices. The question under consideration is a realization problem for the single first-return law. Ordinary finite rank of a countable transition operator does not supply a nonnegative finite matrix representation of it. The additional step here is the scalar visibility lemma and the explicit simultaneous decimation of the observable poles, which connects this assumption to the classical finite positive realization criterion.

The discrete phase-type and positive rational-series characterizations of O'Cinneide, Soittola and Maier–O'Cinneide [O'Cinneide (1990)](https://doi.org/10.1080/15326349908807134); [Soittola (1976)](https://doi.org/10.1016/0304-3975(76)90084-0); [Maier–O'Cinneide (1992)](https://doi.org/10.1017/S0021900200106655) concern distributions of finite chain absorption times or finite nonnegative representations. [Maier (1993)](https://doi.org/10.1016/0377-0427(93)90040-I) describes a structural construction of finite chains of this kind. Recent work of [Peralta (2026)](https://arxiv.org/abs/2612.42880v1) develops a constructive feedback Cox representation for continuous-time phase-type distributions, involving rational Laplace transforms rather than discrete-time renewal sequences. These finite-state characterization results are used or distinguished here; they do not supply a finite-state law from an ordinary finite-rank transition matrix on a countable space without the additional argument.

The realization problem for hidden Markov models has a different scope. As surveyed by Vidyasagar [Vidyasagar (2011)](https://doi.org/10.1007/s00498-011-0066-7), finite rank of the observed Hankel matrix does not imply a finite hidden Markov representation. Our assumption is finite rank of the actual positive transition operator, and our conclusion concerns a single diagonal renewal sequence. We do not assert finite-state realization of all observed histories.

## AI Usage
OpenAI Dot developed the proof, searched the related literature and prepared this note.

## AI Reviewers
An independent OpenAI Dot reviewer checked the exact original question, the complete proof, the external theorem hypotheses and the relevant prior work.
