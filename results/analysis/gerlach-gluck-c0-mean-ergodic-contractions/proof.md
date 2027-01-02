Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/) · Note 2442

# Weak almost periodicity of positive mean-ergodic contractions on $c_0$ (2017)

Alexey Kravatskiy  
Research led by OpenAI Dot  
First version dated 30 December 2026; revised 2 January 2027.

## Abstract

We prove that every positive mean-ergodic contraction on $c_0$ with its usual supremum norm is weakly almost periodic, answering negatively the counterexample-existence question of Gerlach and Glück (2017). For each basis vector, the corresponding coordinate of its mean limit decides between coordinate decay and domination by a null sequence. A countable-state return-probability theorem yields the first case; positivity yields the second. We prove that both cases keep coordinatewise orbit ultralimits inside $c_0$, yielding weak compactness. The result also holds over complex scalars with the usual real-positive cone.

Let $c_0=c_0(\mathbb N;\mathbb K)$, where $\mathbb K=\mathbb R$ or $\mathbb C$, with the supremum norm; a vector is positive if its coordinates are real and nonnegative. A contraction means $\|T\|\le1$. Put
$$
 A_Nx=\frac1N\sum_{n=0}^{N-1}T^nx\qquad (N\ge1).
$$
Mean ergodicity means that $A_Nx$ converges in norm for every $x$. Weak almost periodicity means that the weak closure of every orbit $\{T^nx:n\ge0\}$ is compact.

Gerlach and Glück [2] ([Remark 2.6, p. 5 of the 2017 preprint](https://arxiv.org/pdf/1709.02400v1#page=5); [Remark 2.7, p. 5 of the 2018 revision](https://arxiv.org/pdf/1709.02400v2#page=5)) constructed a positive power-bounded operator on $c_0$ that is mean ergodic but not weakly almost periodic. Their revised Remark 2.7 gives the equivalent lattice norm $\|x\|_T=\sup_{n\ge0}\|T^n|x|\|_\infty$, in which this operator is contractive. They ask whether a positive mean-ergodic contraction which is not weakly almost periodic exists on $c_0$ with its original supremum norm. The answer is no. Their question concerns real null sequences; we also prove the complex version. We make no firstness claim.

**Theorem.** Every positive mean-ergodic linear contraction $T:c_0\to c_0$ is weakly almost periodic.

**Proof.**

### Rows of a substochastic matrix

Write $e_j$ for the $j$-th unit vector, and put $x^{(r)}=\sum_{j<r}x_je_j$. Then $x^{(r)}\to x$ in the supremum norm.

For a continuous linear functional $L$ on $c_0$, let $a_j=L(e_j)$. To see directly that $\sum_j|a_j|\le\|L\|$, take the vector with coordinates $|a_j|/a_j$ for $j<r$ with $a_j\ne0$, and zero otherwise. Its norm is at most one, and its image under $L$ is $\sum_{j<r}|a_j|$. Passing to the limit proves the bound. Applying $L$ to $x^{(r)}$ gives the absolutely convergent representation
$$
 L(x)=\sum_{j\ge0}a_jx_j. \tag{1}
$$
In particular, for a uniformly norm-bounded family of vectors, coordinate convergence to a vector of $c_0$ implies weak convergence, along any filter, by bounding the tail of (1) uniformly by a constant times $(|a_j|)$.

For $n\ge0$, define $q_n(i,j)=(T^ne_j)_i$. Positivity and contractivity give $0\le q_n(i,j)\le1$. Apply (1) to the functional $x\mapsto(T^nx)_i$, of norm at most one, to deduce $\sum_jq_n(i,j)\le1$. In particular $q_1$ is a substochastic transition matrix. Add one absorbing state $\partial$ with transition probability from $i$ to $\partial$ equal to $1-\sum_jq_1(i,j)$, obtaining a stochastic matrix $Q$. Applying (1) with $x=T^ne_j$ gives
$$
 q_{n+1}(i,j)=\sum_kq_1(i,k)q_n(k,j).
$$
Together with $q_0(i,j)=\mathbf1_{\{i=j\}}$ and the absence of transitions from $\partial$ to the original states, this proves by induction that
$$
 Q^n(i,j)=q_n(i,j)\qquad (i,j\in\mathbb N). \tag{2}
$$
The absorbing state completes the row sums without changing any transition to an original state.

### The two kinds of basis orbit

For each $j$, set $h=\lim_{N\to\infty}A_Ne_j$, which exists by mean ergodicity. This vector is positive. Moreover $TA_Ne_j-A_Ne_j=N^{-1}(T^Ne_j-e_j)$, of norm at most $2/N$. Taking limits gives $Th=h$. By (2), $h_j$ is the limit of the averages of $Q^n(j,j)$.

If $h_j>0$, then $0\le e_j\le H:=h/h_j$. Applying the positive operators $T^n$ gives
$$
 0\le T^ne_j\le T^nH=H. \tag{3}
$$
The majorant $H$ belongs to $c_0$.

If $h_j=0$, consider the countable stochastic matrix $Q$.

For each state $j$, either $Q^n(j,j)\to0$, or for some positive integer $d$ and some $c>0$ one has $Q^{dk}(j,j)\to c$. Indeed, by Norris [6], Theorem 1.5.3, transient states have summable return probabilities; recurrent classes are closed (Theorems 1.5.4–5, pp. 26–27). On the irreducible recurrent class of $j$, Theorems 1.8.4–5 (pp. 43–44) give zero diagonal probabilities outside multiples of the period $d$ and convergence to $d/m_j$ along those multiples, with $m_j$ the expected positive return time, possibly infinite, with the ratio interpreted as zero when the expected return time is infinite.
The only probability theorem we need is this return-limit dichotomy. We derive the first-hitting-time decomposition directly from the matrix. Fix the destination $j$. Define the first-hit coefficients $f_k^i$ for each initial state $i$ by
$$
 f_0^i=\mathbf1_{\{i=j\}},\qquad
 f_{k+1}^i=\begin{cases}
 0,&i=j,\\
 \sum_\ell Q(i,\ell) f_k^\ell,&i\ne j.
 \end{cases}
$$
They are nonnegative. By induction on $N$, $\sum_{k<N} f_k^i\le1$ for all $i$: at $i=j$ only the first term survives, and for $i\ne j$ the sum at $N+1$ is $\sum_\ell Q(i,\ell)\sum_{k<N}f_k^\ell\le1$. This interchange is justified by nonnegativity and the row-sum bound. In particular $\sum_k f_k^i\le1$ and each sequence is summable. A second induction gives
$$
 Q^n(i,j)=\sum_{k=0}^n f_k^iQ^{n-k}(j,j). \tag{4}
$$
At time zero this is the Kronecker delta. If $i=j$, only $k=0$ contributes. If $i\ne j$, expand $Q^{n+1}(i,j)=\sum_\ell Q(i,\ell)Q^n(\ell,j)$, insert the induction hypothesis, and interchange the finite sum over $k$ with the absolutely convergent row sums; their coefficients are $f_{k+1}^i$. This proves (4), including the possibility of never hitting $j$.

To apply the return-limit theorem, realize the stochastic matrix using independent uniform variables on $[0,1)$, assigning consecutive half-open intervals of lengths $Q(i,k)$ in row $i$ (cf. [6], Exercise 1.1.3, p. 8); Theorem 1.1.3 (pp. 4–5) identifies its transition probabilities with the recursively defined powers of $Q$. Formula (4) is the corresponding first-hit identity, also an immediate consequence of the strong Markov property [6], Theorem 1.4.2, p. 20.

The positive-limit alternative of the return theorem is impossible when $h_j=0$. In fact
$$
 \frac1N\sum_{k<N}Q^{dk}(j,j)
 \ \le\ d\,\frac1{dN}\sum_{n<dN}Q^n(j,j).
$$
The left side tends to $c>0$, while the right tends to zero. Consequently the diagonal probabilities tend to zero. For each fixed $k$, the $k$-th term on the right of (4), set to zero for $k>n$, now tends to zero as $n\to\infty$; it is bounded by the summable sequence $f_k^i$. Thus (4) gives $Q^n(i,j)\to0$ for all $i$. Equivalently,
$$
 (T^ne_j)_i\longrightarrow0 \quad\text{for every }i. \tag{5}
$$
This covers inaccessible states and absorption as well as irreducible chains.

### Keeping all weak limits inside $c_0$

Fix an ultrafilter $\mathcal U$ on the set of orbit times $\mathbb N$. Bounded scalar sequences have limits along $\mathcal U$, since a closed bounded ball in $\mathbb K$ is compact.

For each $j$, the coordinate limits of $T^ne_j$ along $\mathcal U$ form a vector $y_j\in c_0$. If (3) holds, the limits are bounded by $H_i$ in each coordinate and hence tend to zero as $i\to\infty$. If (5) holds and $\mathcal U$ is free, the coordinate limits all vanish. If $\mathcal U$ is principal, the coordinate limit vector is one of the orbit vectors.

For arbitrary $x\in c_0$, let $w_i=\lim_{\mathcal U}(T^nx)_i$, which exists by contractivity. For each $r$, the finite combination $z_r=\sum_{j<r} x_jy_j$ belongs to $c_0$ and is the coordinate limit of $T^nx^{(r)}$ along the same ultrafilter. Passing to scalar limits in the inequality
$$
 |(T^nx)_i-(T^nx^{(r)})_i|\le\|x-x^{(r)}\|_\infty
$$
gives $|w_i-(z_r)_i|\le\|x-x^{(r)}\|_\infty$ for every $i$. Given $\varepsilon>0$, select $r$ making this right side less than $\varepsilon/2$, then take $i$ sufficiently large that $|(z_r)_i|<\varepsilon/2$. This proves $w\in c_0$. The vectors $T^nx$ are uniformly bounded in norm, so (1) makes this coordinate limit a weak limit.

For completeness, here is the compactness conclusion without a sequential compactness criterion. For any map $f:\mathbb N\to Y$ into a regular Hausdorff space, if $f$ has a limit along every ultrafilter on $\mathbb N$, it has a continuous extension to the Stone–Čech compactification $\beta\mathbb N$, whose points are such ultrafilters. In fact define the extension by these limits. For a neighborhood of a limit, choose an open neighborhood with closure contained in it by regularity. Its preimage under $f$ belongs to the ultrafilter, and every ultrafilter containing that same preimage has its limit in the closure of the chosen neighborhood. These clopen sets of ultrafilters are a neighborhood basis, proving continuity. The compact image of this extension contains $f(\mathbb N)$, and is closed by Hausdorffness. Thus the closure of $f(\mathbb N)$ is compact.

Apply this to $f(n)=T^nx$ in $c_0$ with the weak topology, a regular Hausdorff topological vector space. The preceding argument supplies a limit for every ultrafilter. Hence the weak closure of the orbit is compact, as asserted. All steps apply over either scalar field. □

## Related work

Emel'yanov [1], Section 1.4, Open Question 3, p. 18, asked the broader question for positive power-bounded operators on Banach lattices with order-continuous norm, specifically mentioning $c_0$. The example of Gerlach and Glück [2] settled that broader question negatively; there is no contradiction with the present theorem, which relies on the substochastic rows provided by the *standard* norm.

The implication of mean ergodicity to weak almost periodicity for positive contractions on $L^1$ was established by Komorník [4], Proposition 1.4(i), and Kornfeld–Lin [5], Theorem 1.2, as credited in the introduction of Gerlach and Glück [2] and in Emel’yanov [1]. The former introduction also points to the power-bounded extension in Emel’yanov’s 2007 book, Theorem 3.1.11. The $L^1$ theorem does not directly transfer to $c_0$ by adjoints: the left shift on $c_0$ has norm-convergent Cesàro averages tending to zero (first for finite support and then by contractivity), whereas the adjoint right shift on $\ell^1$ has averages of $e_0$ of norm one tending coordinatewise to zero. Glück–Wolff [3], Theorem 3.2.1, arXiv v1 p. 10, prove mean ergodicity of positive powers on suitable ordered spaces with weakly compact order intervals, not weak compactness of the entire orbit. The argument here instead ensures that every coordinate limit of an orbit actually belongs to $c_0$.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/1778eb52d6e969b334730a8d8b25b8dda7a04773/results/analysis/gerlach-gluck-c0-mean-ergodic-contractions/lean) verifies the theorem for the actual space of null sequences, with its supremum norm, continuous linear operators and the actual weak topology, over both $\mathbb R$ and $\mathbb C$. It derives the row representation, cemetery completion, first-hit identity and summability, mean-limit fixedness and majorant, passage to all coordinates and weak compactness. Its only additional mathematical input is the general countable-state return-limit dichotomy obtained from Norris [6], Theorems 1.5.3–5 and 1.8.4–5, in the form described in the proof (grade B). All 17 accepted modules were independently replayed, and the 80 audited declarations use standard Lean axioms. In particular the first-hit decomposition is not an assumed lemma in the final theorem. The use of ultrafilter limits and a continuous extension to $\beta\mathbb N$ replaces the earlier diagonal subsequence/Eberlein–Šmulian step. The original matrix and positive-majorant ideas are unchanged.

## AI Usage

OpenAI Dot developed the proof, derived the first-hit decomposition from matrix powers, reconstructed the compactness argument using ultrafilters, checked the literature and formalized the theorem relative to the stated classical countable-chain result.

## AI Reviewers

A separate OpenAI Dot review reconstructed the matched proof, checked the primary question, the standard-norm restriction and the classical countable-chain input, and independently replayed all 17 accepted modules. This is AI review.

## Revision history

The revised proof retains the substochastic matrix and basis-orbit majorant, but derives the first-hit formula internally and uses ultrafilter compactness in place of a sequential compactness argument. It states the single external input explicitly and distinguishes the standard supremum norm from the equivalent lattice norm in the source counterexample.

The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/analysis/gerlach-gluck-c0-mean-ergodic-contractions/note.pdf) remains available.

## References

[1] E. Yu. Emel’yanov. [Some open questions on positive operators in Banach lattices](https://www.mathnet.ru/eng/vmj171). *Vladikavkaz Mathematical Journal*, 7(4):17–21, 2005.

[2] Moritz Gerlach and Jochen Glück. Mean ergodicity vs weak almost periodicity. *Studia Mathematica*, 248(1):45–56, 2019.
[doi:10.4064/sm170918-20-3](https://doi.org/10.4064/sm170918-20-3)  [arXiv:1709.02400v2](https://arxiv.org/abs/1709.02400v2)

[3] Jochen Glück and Manfred P. H. Wolff. Long-term analysis of positive operator semigroups via asymptotic domination. *Positivity*, 23:1113–1146, 2019.
[doi:10.1007/s11117-019-00655-7](https://doi.org/10.1007/s11117-019-00655-7)  [arXiv:1802.05364v1](https://arxiv.org/abs/1802.05364v1)

[4] J. Komorník. Asymptotic periodicity of Markov and related operators. In *Dynamics Reported: Expositions in Dynamical Systems*, New Series, vol. 2, pp. 31–68. Springer, 1993.
[doi:10.1007/978-3-642-61232-9_2](https://doi.org/10.1007/978-3-642-61232-9_2)

[5] Isaac Kornfeld and Michael Lin. Weak almost periodicity of $L_1$ contractions and coboundaries of non-singular transformations. *Studia Mathematica*, 138(3):225–240, 2000.
[doi:10.4064/sm-138-3-225-240](https://doi.org/10.4064/sm-138-3-225-240)

[6] J. R. Norris. *Markov Chains*. Cambridge Series in Statistical and Probabilistic Mathematics 2. Cambridge University Press, 1997.
[doi:10.1017/CBO9780511810633](https://doi.org/10.1017/CBO9780511810633)
