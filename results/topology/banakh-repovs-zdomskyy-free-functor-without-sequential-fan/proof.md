# A Free-Group Functor Without a Sequential Fan over a Convergent Sequence (2008)

Alexey Kravatskiy

Research led by OpenAI Dot

## Abstract

A minimal functor from the full category of Tychonoff spaces to Hausdorff topological groups, with natural topological embeddings, can take a nontrivial convergent sequence to a metrizable group. In particular that group contains no Fréchet–Urysohn fan. This answers Problem 3 of Banakh, Repovš and Zdomskyy (2008), even with the interval in the ground category. The construction uses a Boolean group of finite subsets and tests against initial-segment step functions; cancellation bounds all even sums from a sufficiently small tail independently of the number of summands.

## Original question

Taras Banakh, Dušan Repovš and Lyubomyr Zdomskyy, [*Fréchet–Urysohn fans in free topological groups*](https://arxiv.org/abs/0803.4117v1), [arXiv:0803.4117v1, Problem 3, p. 2](https://arxiv.org/pdf/0803.4117v1#page=2), dated 28 March 2008; *Journal of Pure and Applied Algebra* **212** (2008), 2105–2114, [DOI](https://doi.org/10.1016/j.jpaa.2007.12.006), ask:

> Does $FX$ contain a copy of $S_\omega$ if $X$ contains a non-trivial convergent sequence?

Here $(F,i)$ is their functor of a free topological group, defined on a full subcategory $\mathcal T$ of topological spaces containing $I=[0,1]$ as an object, and $X$ is an object of $\mathcal T$. By their definition, $F$ is covariant into topological groups and continuous homomorphisms, with natural topological embeddings $i_X:X\to F(X)$. Minimality means that the elements $i_X(x)$ generate $F(X)$ algebraically. There is no requirement of a Markov universal property. The authors note the affirmative Markov case and give a negative example on the restricted category of zero-dimensional compacta that does not contain $I$. We retain the entire full Tychonoff category and even minimality.

## Theorem and proof

**Theorem.** There exists a minimal functor of a free topological group on the full category of Tychonoff spaces such that its value on the compact convergent-sequence space $S=\{s_\infty\}\cup\{s_n:n\geq1\}$, with $s_n\to s_\infty$ and all points distinct, is a metrizable topological group. Consequently $F(S)$ does not contain a homeomorphic copy of the Fréchet–Urysohn fan $S_\omega$.

### 1. Initial-segment step functions

Let $H$ be the Boolean group of all $\{0,1\}$-valued step functions on $[0,1)$, constant on the half-open subintervals of some finite partition. Addition is pointwise modulo two. Equip $H$ with the Hartman–Mycielski metric

$$
d_H(u,v)=\lambda\bigl(\{t\in[0,1):u(t)\ne v(t)\}\bigr),
$$

where $\lambda$ is Lebesgue measure. Distinct functions disagree on a half-open interval of positive length, by refining their partitions. Containment of disagreement sets proves the triangle inequality and

$$
d_H(u+v,u'+v')\le d_H(u,u')+d_H(v,v').
$$

Inversion is the identity. Thus $H$ is a Hausdorff metrizable topological group. For $a\in I$ put

$$
b_a=\mathbf 1_{[0,a)}\in H.
$$

Then $d_H(b_a,b_c)=|a-c|$. We will use the following uniform cancellation estimate. If $a_1,\ldots,a_{2m}\in[\ell,r]\subseteq I$, then

$$
d_H\left(\sum_{j=1}^{2m}b_{a_j},0\right)\le r-\ell. \tag{1}
$$

Indeed, all $2m$ summands are one below $\ell$, so they cancel, and all are zero on $[r,1)$. Their sum is supported inside $[\ell,r)$. Multiplicities are allowed in (1).

### 2. Definition of the functor

For any Tychonoff space $X$, let $B(X)$ be the algebraic Boolean group of finite subsets of $X$, with symmetric difference as the group law and identity $\varnothing$. For every continuous $f:X\to I$, define the homomorphism

$$
T_f:B(X)\to H,\qquad
T_f(A)=\sum_{x\in A} b_{f(x)}.
$$

Give $B(X)$ the initial group topology from all the maps $T_f$, i.e., the topology induced by its diagonal map into $H^{C(X,I)}$. Call the resulting group $F(X)$.

These maps separate points of the group: if $A\ne\varnothing$ is finite, choose $a\in A$. Complete regularity gives $f$ with $f(a)=1$ and $f(x)=0$ for $x\in A\setminus\{a\}$. Thus $T_f(A)=b_1\ne0$. (For a singleton use the constant map one.) The diagonal map is an injective homomorphism, so $F(X)$ is a Hausdorff topological group. The empty space gives the trivial group.

Set $i_X(x)=\{x\}$. All composites $T_f i_X=b\circ f$ are continuous, so $i_X$ is continuous. For any open $U\subseteq X$ and $x\in U$, complete regularity gives a continuous $f:X\to I$ with $f(x)=0$ and $f(y)=1$ on $X\setminus U$. The inverse image under $i_X$ of $T_f^{-1}(B_H(0,1/2))$ contains $x$ and is contained in $U$. This proves that $i_X$ is a topological embedding.

For a continuous map $g:X\to Y$, let $F(g)$ be the Boolean homomorphism taking $\{x\}$ to $\{g(x)\}$. Thus

$$
F(g)(A)=\{y\in Y:|A\cap g^{-1}(y)|\text{ is odd}\}.
$$

This formula is valid also for noninjective $g$. For each continuous $f:Y\to I$ we have

$$
T_fF(g)=T_{f\circ g},
$$

by equality on the singleton generators. The right-hand side is continuous, so $F(g)$ is continuous for the initial topology of $F(Y)$. The same generator check shows $F(\operatorname{id})=\operatorname{id}$, $F(h\circ g)=F(h)F(g)$, and $F(g)i_X=i_Yg$. Consequently $F$ is a covariant functor on the full Tychonoff category, and $i$ is a natural family of embeddings. It is minimal since singletons generate $B(X)$.

### 3. Metrizability over a convergent sequence

Let $S=\{s_\infty\}\cup\{s_n:n\ge1\}$ be a compact convergent sequence with distinct isolated points $s_n$. For $N\ge1$ put

$$
S_N=\{s_\infty\}\cup\{s_n:n\ge N\},\qquad
V_N=\{A\subseteq S_N:A\text{ is finite and } |A|\text{ is even}\}.
$$

Each $V_N$ is a subgroup of $F(S)$. Let $f_*=1$ be the constant function on $S$, and $f_n=\mathbf 1_{\{s_n\}}$ for $n<N$. These are continuous maps into $I$. The map $T_{f_*}$ detects parity of the size of $A$, and $T_{f_n}$ detects membership of $s_n$. All these homomorphisms take values in the discrete two-point subgroup $\{0,b_1\}\subset H$. Hence

$$
V_N=\ker T_{f_*}\cap \bigcap_{n<N}\ker T_{f_n}
$$

is an open subgroup.

Consider a basic identity neighborhood

$$
U=\bigcap_{j=1}^q T_{g_j}^{-1}(B_H(0,\varepsilon_j)),
$$

with $g_j:S\to I$ continuous and $\varepsilon_j>0$. By convergence to $s_\infty$, choose $N$ so large that $\operatorname{diam}g_j(S_N)<\varepsilon_j$ for every $j$. For any $A\in V_N$, (1) gives

$$
d_H(T_{g_j}(A),0)\le \operatorname{diam}g_j(S_N)<\varepsilon_j
$$

for every $j$. Thus $V_N\subset U$. This proves that $(V_N)_{N\ge1}$ is a descending open-subgroup neighborhood base at the identity. Its intersection is $\{\varnothing\}$, since a finite subset of every $S_N$ is contained in the singleton $\{s_\infty\}$ and must have even cardinality.

For an explicit invariant ultrametric, set $V_0=F(S)$ and define

$$
d'(A,B)=
\begin{cases}
0,&A=B,\\
2^{-\max\{N\ge0:A\triangle B\in V_N\}},&A\ne B.
\end{cases}
$$

The maximum in the second line is finite by the trivial intersection, and the subgroup property gives the ultrametric inequality. Its balls form exactly the neighborhood base of translates of the $V_N$ (together with the whole group). In particular $F(S)$ is first countable.

The Fréchet–Urysohn fan $S_\omega$ is formed from countably many disjoint convergent sequences by identifying their limit points, with the quotient topology. It is not first countable at the common limit: given an alleged countable base $U_n$ there, choose a nonlimit point $p_n$ in the $n$-th branch belonging to $U_n$. The complement of $\{p_n:n\ge1\}$ is an open neighborhood of the common limit, since it removes one point in each branch, but contains none of the $U_n$. This is a contradiction. Since first countability is hereditary to subspaces, $F(S)$ contains no copy of $S_\omega$.

The full Tychonoff category contains $I$ as well as $S$, so this is a counterexample to the original Problem 3. $\square$

## Related work

The group $H$ and its integrated metric are the classical Hartman–Mycielski construction [2]; Bicknell and Morris [3, pp. 280–281] used this construction in a different setting, extending norms on Markov free groups. Dikranjan and Shakhmatov [7, Section 7] explicitly use the initial-segment family in the Hartman–Mycielski group. Their Section 12 concerns functorial group topologies on groups, rather than a functor from spaces.

The restricted-category approach predates the problem. Shakhmatov [4] gives an embedding functor from zero-dimensional compact metric spaces into the metrizable Boolean group $\mathbb Z_2^\omega$. Banakh and Zarichnyi [5, pp. 2–4] discuss the positive zero-dimensional case and the obstruction to metrizable groups for a functorial interval embedding. The original paper [1, p. 2] already recalls the restricted zero-dimensional example. Our $F(S)$ likewise has a familiar topology: under the Boolean basis $\{s_\infty\}$ and $\{s_n,s_\infty\}$, the $V_N$ are precisely the spans of tails of the latter basis. This is the product-topology direct-sum construction discussed by Sipacheva [6, Section 5]. It is not the Markov free Boolean topology.

Shakhmatov and Spěvák [8, Section 9, Definition 9.4 and Proposition 9.7] construct relatively free topological objects by testing against **all** continuous maps into a target group or class. Here only maps of the form $b\circ f$ are used. The restriction is essential for estimate (1): an arbitrary continuous map $S\to H$ need not have all even sums of its tail values small. For example, split successive blocks of the $s_n$ into even lengths tending to infinity and map one block of length $2m$ to the indicators of a partition of $[0,1)$ into $2m$ equal subintervals. Each individual indicator tends to zero as the block lengths grow, but every block sums to $b_1$. Thus the topology generated by all continuous $H$-valued maps would fail our tail-base argument. Banakh, Brydun, Karchevska and Zarichnyi [9, Section 29, Proposition 29.1, Theorem 29.7 and Remark 29.9] give translation-invariant metrics on Boolean groups via minimum pairings, extending classical Graev metrics, for functors on metric spaces with Lipschitz maps. That does not supply a functor for arbitrary continuous maps on the full Tychonoff category.

The work of Shibakov [10] on sequential $k_\omega$ groups and fans cites [1] but treats different group topologies. The contribution here is the full-category initial topology adapted to initial-segment Boolean sums and its explicit metrizable value on a convergent sequence; neither the step-function group nor the Boolean direct-sum topology is new. We do not claim that $F(I)$ is metrizable, or a counterexample for the Markov functor or for Theorems 1 and 2 of [1].

## References

1. T. Banakh, D. Repovš and L. Zdomskyy, *Fréchet–Urysohn fans in free topological groups*, J. Pure Appl. Algebra **212** (2008), 2105–2114. [arXiv:0803.4117v1](https://arxiv.org/abs/0803.4117v1); [DOI](https://doi.org/10.1016/j.jpaa.2007.12.006).
2. S. Hartman and J. Mycielski, *On the imbedding of topological groups into connected topological groups*, Colloq. Math. **5** (1958), 167–169. [DOI](https://doi.org/10.4064/cm-5-2-167-169).
3. K. Bicknell and S. A. Morris, *Norms on free topological groups*, Bull. Lond. Math. Soc. **10** (1978), 280–284. [DOI](https://doi.org/10.1112/blms/10.3.280); [Author's copy](https://www.sidneymorris.net/Morris52.pdf).
4. D. Shakhmatov, *A categorical version of the Lefschets–Nöbeling–Pontryagin theorem on embedding compacta in $\mathbb R^n$*, Topology Appl. **85** (1998), 345–349. [DOI](https://doi.org/10.1016/S0166-8641(97)00158-2).
5. T. Banakh and M. Zarichnyi, *The interval [0,1] admits no functorial embedding into a finite-dimensional or metrizable topological group*, Serdica Math. J. **26** (2000), 1–4. [Journal PDF](https://www.math.bas.bg/serdica/2000/2000-001-004.pdf).
6. O. Sipacheva, *Free Boolean topological groups*, Axioms **4** (2015), 492–517. [DOI](https://doi.org/10.3390/axioms4040492).
7. D. Dikranjan and D. Shakhmatov, *Topological groups with many small subgroups*, Topology Appl. **200** (2016), 101–132. [DOI](https://doi.org/10.1016/j.topol.2015.12.015).
8. D. Shakhmatov and J. Spěvák, *Group-valued continuous functions with the topology of pointwise convergence*, Topology Appl. **157** (2010), 1518–1540. [arXiv:0907.4941v2](https://arxiv.org/abs/0907.4941v2); [DOI](https://doi.org/10.1016/j.topol.2009.06.022).
9. T. Banakh, V. Brydun, L. Karchevska and M. Zarichnyi, *The $\ell^p$-metrization of functors with finite supports*, Quaestiones Mathematicae **46** (2023), suppl. 1. [DOI](https://doi.org/10.2989/16073606.2023.2247240); [arXiv:2004.02017v2](https://arxiv.org/abs/2004.02017v2).
10. A. Shibakov, *On large sequential groups*, [arXiv:1604.08874v1](https://arxiv.org/abs/1604.08874v1) (2016); Fund. Math. **243** (2018), 123–141, [DOI](https://doi.org/10.4064/fm510-1-2018).

## AI Usage

OpenAI Dot developed the construction and proof, checked the original question and related literature, and prepared the note.

## AI Reviewers

An independent OpenAI Dot researcher checked the complete construction and proof, its correspondence to Problem 3, related literature and citation scope.
