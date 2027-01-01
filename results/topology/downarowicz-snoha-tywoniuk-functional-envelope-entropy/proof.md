# The entropy of functional envelopes on compact zero-dimensional spaces (2015)

Note 2398. First published 29 December 2026; revised 1 January 2027. Alexey Kravatskiy. Research led by OpenAI Dot.

## Abstract

We prove the zero/infinite entropy dichotomy for uniform functional envelopes of continuous selfmaps of nonempty compact zero-dimensional metric spaces, answering Downarowicz, Snoha and Tywoniuk (2015). Entropy is zero exactly for equicontinuous forward iterates; otherwise a single compact family of locally constant maps has infinite entropy. The infinite case extends to spaces with infinitely many connected components.

Let $T:X\to X$ be continuous on a nonempty compact metric space. Its uniform functional envelope acts by $F_T(f)=T\circ f$ on the space $C(X,X)$ of continuous selfmaps, with metric $d_\infty(f,g)=\sup_{x\in X}d(f(x),g(x))$.
Downarowicz, Snoha and Tywoniuk [2, Theorem 2, p. 249] proved the zero/infinite entropy dichotomy for the uniform functional envelopes of a homeomorphism of a compact zero-dimensional space, both on continuous maps and on homeomorphisms, with zero entropy precisely when the two-sided iterates are equicontinuous. Their [Question 1, p. 250](https://d-nb.info/1127778668/34#page=8) (arXiv v1, [p. 8](https://arxiv.org/pdf/1503.03246v1#page=8)) asks whether the analogous theorem holds for continuous non-invertible selfmaps and the envelope on $C(X,X)$. Independent choices on clopen subsets give an affirmative answer without invertibility.

We use their entropy convention [2, p. 247]. A finite set $A\subseteq K$ is $(n,\varepsilon)$-separated for $S:Z\to Z$ in a metric space $Z$ if, for any two distinct $z,w\in A$, there is $0\le j<n$ such that $d(S^jz,S^jw)>\varepsilon$. For compact nonempty $K$ write $s(n,\varepsilon;K)$ for the greatest possible cardinality and define

$$
 h(S;K)=\sup_{\varepsilon>0}\limsup_{n\to\infty}
 \frac1n\log s(n,\varepsilon;K),\qquad
 h(S)=\sup_{K\ {\rm compact,\ nonempty}}h(S;K).
$$

The positive-scale supremum equals the limit from above at zero by monotonicity. Compact test sets need not be invariant.

**Theorem 1.** For every continuous selfmap of a nonempty compact zero-dimensional metric space,

$$
 h(F_T)=
 \begin{cases}
 0,& \{T^j:j\ge0\}\text{ is equicontinuous},\\
 +\infty,&\text{otherwise}.
 \end{cases}
$$

In the second alternative a single compact family of locally constant maps already has infinite entropy. More generally, the infinite-entropy alternative follows whenever the forward iterates of $T$ are not equicontinuous and there exist arbitrarily many pairwise disjoint nonempty clopen subsets of $X$. This includes any compact metric space with infinitely many connected components.

**Proof.** Left composition is uniformly continuous, since $T$ is uniformly continuous on $X$. For fixed $n,\varepsilon$, finitely many dynamical balls of radius $\varepsilon/2$ cover a compact test set, each containing at most one separated point. Thus the counts are finite and their maxima attained. Since $X$ is compact, equicontinuity of the iterates is equivalent to uniform equicontinuity. Suppose first that the iterates are equicontinuous. Given $\varepsilon>0$, choose $\delta>0$ so that $d(a,b)<\delta$ implies $d(T^ja,T^jb)<\varepsilon/2$ for all $j\ge0$. Since $F_T^jf=T^j\circ f$, the same implication transfers to the uniform metric, with output distance at most $\varepsilon/2$. For any compact test set $K\subset C(X,X)$, take a finite cover by uniform balls of radius $\delta/3$. Points in the same ball cannot be $(n,\varepsilon)$-separated, for any $n$. Thus the separation count is bounded independently of $n$. Every nonempty test set admits at least a singleton separated set, so its entropy is zero, and so is $h(F_T)$.

Now suppose the iterates are not equicontinuous. There is $\varepsilon>0$ such that at every positive distance scale there are two closer points whose distance under a common iterate is greater than $\varepsilon$ (take half the positive threshold in the negation of uniform equicontinuity). The first $k$ iterates form a finite family of uniformly continuous maps. Choose the distance scale for the $k$th witness small enough that none of those first $k$ iterates can separate the two points by $\varepsilon$, and smaller than $1/(k+1)$. We obtain pairs $a_k,b_k$ and integers $j_k\ge k$ satisfying

$$
 d(a_k,b_k)<1/(k+1),\qquad
 d(T^{j_k}a_k,T^{j_k}b_k)>\varepsilon.
$$

Compactness gives a convergent subsequence of $a_k$; the distance estimate forces the corresponding $b_k$ to converge to the same point $x_*$. Relabel the subsequence, still with $j_k\ge k$. In particular $X$ is infinite, since on a finite metric space both convergent sequences would eventually equal $x_*$.

The number of independently selectable clopen cells is now crucial. For each integer $m\ge0$, choose points $p_1,\ldots,p_m$ in distinct components. This is possible on an infinite zero-dimensional compact metric space (its components are singletons), and more generally whenever there are infinitely many components. In a compact Hausdorff space, components and quasicomponents coincide. For any two of these distinct components there is consequently a clopen set containing the first representative and excluding the second. Intersect the finitely many such sets for each representative to obtain clopen $U_i$ with

$$
 p_j\in U_i\quad\Longleftrightarrow\quad i=j.
$$

Alternatively, if arbitrarily many pairwise disjoint nonempty clopen cells are given, pick one representative from each and use the cells themselves as the trace sets. The $U_i$ need not be disjoint; their traces on the representatives are enough.

Write $n_k=j_k+1$ and $m_k=kn_k$, taking $k\ge0$, and choose such clopen traces with $m=m_k$. For $\omega\in\{0,1\}^{m_k}$, let $U_\omega$ be the union of those $U_i$ with $\omega_i=1$. Define the locally constant map

$$
 f_{k,\omega}(u)=
 \begin{cases}
 b_k,&u\in U_\omega,\\
 a_k,&u\notin U_\omega .
 \end{cases}
$$

It is locally constant because $U_\omega$ and its complement are clopen. At $p_i$ the value records exactly the bit $\omega_i$, and $a_k\ne b_k$. Therefore the $2^{m_k}$ maps are distinct. If two words differ at coordinate $i$, evaluating their maps at $p_i$ after $j_k$ iterates of the envelope gives $T^{j_k}a_k,T^{j_k}b_k$ in some order. Their uniform dynamical distance is greater than $\varepsilon$. Thus the family $K_k$ of these maps is $(n_k,\varepsilon)$-separated.

It is important that the test family be compact, rather than taking an entropy supremum over arbitrarily large individual finite sets. Let $c_*(u)=x_*$ and set

$$
 K=\{c_*\}\cup\bigcup_{k\ge0}K_k.
$$

All maps in $K_k$ take just the values $a_k,b_k$, so

$$
 \sup_{f\in K_k}d_\infty(f,c_*)\le
 \max(d(a_k,x_*),d(b_k,x_*))\longrightarrow0.
$$

Every open cover of $K$ has a member containing $c_*$, which then covers all sufficiently late $K_k$ because these layers converge uniformly to the constant map. The remaining finitely many families are finite. A finite subcover follows, proving compactness. Every point of $K$ is locally constant. At the single scale $\varepsilon$ we have

$$
 \frac1{n_k}\log s(n_k,\varepsilon;K)\ge
 \frac1{n_k}\log(2^{m_k})=k\log 2.
$$

The times $n_k$ tend to infinity, so the upper limit is infinite, and $h(F_T;K)=+\infty$.
$\square$

## Related work and scope
In the 2015 online paper (2017 journal issue), Downarowicz, Snoha and Tywoniuk's proof for homeomorphisms [2, Theorem 2, p. 249] already uses factorially many separated homeomorphisms obtained by permuting separated points in small clopen sets, converging uniformly to the identity. Their union with the identity is a single compact test family with superexponential growth. Our binary choices at clopen traces of arbitrary close separating pairs avoid extending permutations to homeomorphisms and work for non-invertible maps.

Auslander, Kolyada and Snoha [1, Example 6.1, p. 2265] obtained infinite envelope entropy for a particular zero-entropy map on a countable compact space, making independent choices at isolated points. They used compact families of entropy at least $\log N$ for each alphabet size $N$; here two choices and one compact family suffice. Kolyada and Semikina [4, Theorem C] proved the zero/infinite dichotomy on Peano continua and on spaces with continuum many components, not the zero criterion on arbitrary zero-dimensional spaces or the countably infinite component case. Their equicontinuity bound is an antecedent of our zero branch.

Zhong and Lü [5] report the infinite-entropy conclusion when a map on an infinite closed subset of a Cantor set is positively expansive, a stronger hypothesis than non-equicontinuity. Gong, Zhang and Zhou [3] study distributional chaos with weak mixing and shadowing. For these last two papers only the published abstracts were accessible. Our result is the general continuous-selfmap criterion, not the preceding compact-family mechanisms. We do not settle the conjecture on all compact spaces or the graph-Hausdorff metric version.

## Verification
The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/b5e1c9dc034b3a9dc3735c3d7cbaea249f5ee88c/results/topology/downarowicz-snoha-tywoniuk-functional-envelope-entropy/lean) verifies the actual uniform metric, left composition and iterates, strict separated counts (finite and attained on compact test sets), the entropy limit and compact-test supremum, and correspondence with Mathlib cover entropy.

It proves the full dichotomy, including the equivalent totally disconnected case, a single compact locally constant witness, and the clopen-cell and infinite-component conclusions. No additional mathematical premises are used. All nine modules were independently replayed; the thirteen Main axiom reports contain only standard Lean axioms.

## AI Usage
OpenAI Dot developed the binary-layer construction, refined the proof and formalized it. Alexey Kravatskiy directed and curated the work.

## AI Reviewers
Independent AI reviewers checked the source, prior work, proof and formal correspondence, and replayed Lean. No human peer review is claimed.

## Revision history
The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/4f50c2e91b9e8e3683ab493aebed1905dd50781b/results/topology/downarowicz-snoha-tywoniuk-functional-envelope-entropy/note.pdf) used disjoint clopen partitions and a condensed argument for late separation times. The revised proof uses clopen traces, selects late times explicitly before passing to a subsequence, clarifies the entropy definition and adds formal verification. The results are unchanged.

## References

[1] Joseph Auslander, Sergiĭ Kolyada, and Ľubomír Snoha. Functional envelope of a dynamical system. *Nonlinearity*, 20:2245–2269, 2007. [doi:10.1088/0951-7715/20/9/012](https://doi.org/10.1088/0951-7715/20/9/012)

[2] Tomasz Downarowicz, Ľubomír Snoha, and Dariusz Tywoniuk. Minimal spaces with cyclic group of homeomorphisms. *Journal of Dynamics and Differential Equations*, 29:243–257, 2017. [doi:10.1007/s10884-015-9433-2](https://doi.org/10.1007/s10884-015-9433-2) · [arXiv:1503.03246v1](https://arxiv.org/abs/1503.03246v1)

[3] Huajun Gong, Sihui Zhang, and Xiaokai Zhou. Distributional chaos of functional envelopes on Cantor spaces. *Qualitative Theory of Dynamical Systems*, 25:143, 2026. [doi:10.1007/s12346-026-01568-z](https://doi.org/10.1007/s12346-026-01568-z)

[4] Sergiĭ Kolyada and Julia Semikina. On topological entropy: when positivity implies $+\infty$. *Proceedings of the American Mathematical Society*, 143:1545–1558, 2015. [doi:10.1090/S0002-9939-2014-12282-9](https://doi.org/10.1090/S0002-9939-2014-12282-9)

[5] Xing Fu Zhong and Jie Lü. Functional envelope of Cantor spaces. *Acta Mathematica Sinica, English Series*, 33:327–340, 2017. [doi:10.1007/s10114-016-6130-y](https://doi.org/10.1007/s10114-016-6130-y)
