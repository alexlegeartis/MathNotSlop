# A minimal noninducible map between sequence hyperspaces (2017)

Alexey Kravatskiy

Research led by OpenAI Dot

## Abstract

There is a continuous map from the hyperspace of nontrivial convergent sequences of a countable crowded sequential Hausdorff space to the corresponding hyperspace of $\mathbb R$ which is minimal under pointwise inclusion and has a well-defined limit map with discrete fibers, but is not induced by any continuous map of the underlying spaces. The construction uses two real labels per vertex of the classical Arkhangel'skiĭ–Franklin space $S_\omega$. Both labels are forced by continuity of any submap, although the limit map accounts for only one of them. This answers Question 7.12 of Maya, Pellicer-Covarrubias and Pichardo-Mendoza (2017) negatively.

## Original question
For a Hausdorff space $X$, write $S_c(X)$ for the hyperspace of nontrivial convergent sequences, regarded as countably infinite sets containing their unique limit. For $S\in S_c(X)$, write $\lim S$ for the limit point; each neighborhood of it contains all but finitely many points of $S$. The topology on $S_c(X)$ is the Vietoris topology: for open $U\subseteq X$, the sets
$$
 \{S:S\subseteq U\},\qquad \{S:S\cap U\ne\varnothing\}
$$
form a subbasis. A map $g:S_c(X)\to S_c(Y)$ is inducible if it is given by $g(S)=f[S]$ for a continuous map $f:X\to Y$.

In Section 7.2 of their paper [1], Maya, Pellicer-Covarrubias and Pichardo-Mendoza assume that $X$ is crowded (has no isolated points) and sequential, and $Y$ is Hausdorff. For a continuous map $g:S_c(X)\to S_c(Y)$, they define the relation
$$
 \ell_g=\{(\lim S,\lim g(S)):S\in S_c(X)\}.
$$
Condition $(1)_g$ says that $\ell_g$ is a function; condition $(2)_g$ says that $g(S)\subseteq \ell_g[S]$ for every $S\in S_c(X)$, where the brackets denote the image of a set. Lemma 7.8 establishes the reverse inclusion under condition $(1)_g$, and Theorem 7.9 establishes that $g$ is inducible exactly when both conditions hold.

The authors also consider two further conditions (p. 167): $(A)_g$ requires that the fiber $\{x:(x,y)\in\ell_g\}$ be a discrete subspace of $X$ for every $y\in Y$. Condition $(B)_g$ requires minimality under pointwise inclusion among continuous maps with condition $(1)$: if such a map $h$ satisfies $h(S)\subseteq g(S)$ for all $S$, then $h=g$. They ask:
> Assume that $g$ satisfies $(1)_g$, $(A)_g$ and $(B)_g$. Does $g$ satisfy $(2)_g$?

Maya, Pellicer-Covarrubias and Pichardo-Mendoza (2017), Question 7.12, [p. 167](http://topology.nipissingu.ca/tp/reprints/v51/tp51009.pdf#page=26).

## Counterexample
**Theorem.** There is a countable crowded, zero-dimensional sequential Hausdorff space $X$ and a continuous map $g:S_c(X)\to S_c(\mathbb R)$ satisfying $(1)_g$ and $(A)_g$ but not $(2)_g$. Moreover, if $h:S_c(X)\to S_c(\mathbb R)$ is continuous and $h(S)\subseteq g(S)$ for every $S\in S_c(X)$, then $h=g$. In particular, $g$ satisfies $(B)_g$.

*Proof.* *The ground space.*
We use the classical Arkhangel'skiĭ–Franklin space $S_\omega$ [2], in its finite-word model [3, p. 166], [4, Section 2, pp. 4–5]. Let $\mathbb N=\{1,2,\ldots\}$, put $X=\mathbb N^{<\omega}$ (including the empty word $e$), and write $vi$ for the child obtained by appending $i$ to $v$. A set $U\subseteq X$ is open precisely when for every $v\in U$, all but finitely many children $vi$ belong to $U$.

We recall the relevant properties, including the form of convergent sequences described in [4, p. 4]. The descendant cone $D(v)$, including $v$ itself, is clopen: it contains every child of each of its vertices, and an exterior vertex has at most one child in $D(v)$. Distinct vertices can be separated by such cones, so $X$ is Hausdorff. A clopen neighborhood inside any open neighborhood $U$ of $v$ is obtained by retaining $v$ and recursively retaining all children of retained vertices belonging to $U$. The resulting set is open by the cofinite rule, and an exterior vertex has no child in it except possibly $v$ at its parent. Thus it is also closed. Since the immediate children $vi$ converge to $v$, the space is crowded, and any sequentially open set satisfies the defining cofinite rule. Hence $X$ is sequential.

If $S\in S_c(X)$ has limit $v$, all but finitely many points of $S\setminus\{v\}$ are immediate children of $v$. Indeed, $D(v)$ is a neighborhood of $v$; hence $S\setminus D(v)$ is finite. For each child $vi$, $D(vi)$ is clopen and excludes $v$, so $S\cap D(vi)$ is finite. Delete the finitely many points of $S\cap(D(vi)\setminus\{vi\})$ from $D(vi)$, obtaining an open neighborhood $U_i$ of $vi$. The set
$$
 W=\{v\}\cup\bigcup_{i\ge1}U_i
$$
is an open neighborhood of $v$ and contains no deeper descendants of $v$ belonging to $S$. Since $S\setminus W$ is finite, the claim follows.

*Two labels at each vertex.*
Choose real numbers $f(v),a(v)$, indexed by the vertices of $X$, with the following properties:
- $f(e)$ and $a(e)$ are distinct;
- $f(vi)=a(v)$ for each $v\in X,\ i\in\mathbb N$;
- the numbers $a(w)$, $w\in X$, are pairwise distinct and all differ from $f(e)$;
- $a(vi)\to f(v)$ as $i\to\infty$, for each $v$.

To construct them, enumerate the vertices with parents preceding their children, for instance by increasing sum of the letters plus word length, breaking ties arbitrarily. After choosing the two root labels, process each vertex $v$ in order. Its own labels have already been assigned. For each $i\ge1$ choose $a(vi)$ in the interval of radius $1/i$ about $f(v)$, avoiding $f(e)$ and every auxiliary label already assigned. The forbidden set is countable, so the choices are possible. Assign $f(vi)=a(v)$.

The fibers of $f$ are the singleton $\{e\}$, the sibling sets $\{vi:i\in\mathbb N\}$, and empty sets. Each sibling set is discrete in $X$, since $D(vi)$ separates $vi$ from its siblings. The function $f$ is not continuous: along the children of $v$, it has the constant value $a(v)\ne f(v)$.

*Construction of the hyperspace map.*
Let $K(\mathbb R)$ be the Vietoris hyperspace of all nonempty compact subsets of $\mathbb R$. Define
$$
 F(v)=\{f(v),a(v)\}\in K(\mathbb R).
$$
Since
$$
 F(vi)=\{a(v),a(vi)\}\longrightarrow
       \{a(v),f(v)\}=F(v)
$$
in the Hausdorff metric, it also converges in the Vietoris topology. By the cofinite rule defining the topology of $X$, this proves continuity of $F:X\to K(\mathbb R)$.

For $S\in S_c(X)$, set
$$
 g(S)=\bigcup_{w\in S}F(w).
$$
Let $v=\lim S$. All but finitely many members of $S\setminus\{v\}$ are immediate children of $v$, each contributing the constant label $a(v)$ and a distinct auxiliary label $a(vi)$ tending to $f(v)$. Thus $g(S)$ is countably infinite, contains $f(v)$, and every neighborhood of $f(v)$ contains all but finitely many of its points. It belongs to $S_c(\mathbb R)$ with limit $f(v)$. This proves $(1)_g$ with $\ell_g=f$; the discrete fiber calculation proves $(A)_g$.

To see continuity of $g$, for an open $O\subseteq\mathbb R$, the inverse images under $g$ of the upper and lower Vietoris conditions are
$$
 \begin{split}
 \{S:S\subseteq\{w:F(w)\subseteq O\}\},\\
 \{S:S\cap\{w:F(w)\cap O\ne\varnothing\}\ne\varnothing\}.
 \end{split}
$$
The inner sets in $X$ are open by continuity of $F$, so both inverse images are Vietoris open.

*Minimality.*
Suppose $h:S_c(X)\to S_c(\mathbb R)$ is continuous and $h(S)\subseteq g(S)$ for every $S$. An infinite convergent set contained in $g(S)$ must have the same limit as $g(S)$, which has only one accumulation point. Thus
$\lim h(S)=f(\lim S)$, and $\ell_h=f$.

First we show that
$$
 f[S]\subseteq h(S).
\tag{1}
$$
This is the mechanism of [1, Lemma 7.8]. For completeness, fix $w\in S$ and choose finite $E_k\subset S$ increasing to $S$, each containing $w$ and $\lim S$. The sets
$$
 R_k=E_k\cup\{wi:i\ge k\}
$$
are nontrivial convergent sequences with limit $w$. They converge to $S$ in the Vietoris topology: every open set containing $S$ eventually contains the added children of $w$, and every required open set meeting $S$ eventually meets $E_k$. Since $\lim h(R_k)=f(w)$, each $h(R_k)$ contains $f(w)$. The compact sets containing a fixed point form a closed subset of $K(\mathbb R)$, so continuity of $h$ yields $f(w)\in h(S)$. This proves (1).

Now fix $w\in S$ again. The sets $T_i=S\cup\{wi\}$ belong to $S_c(X)$ and converge to $S$, since $wi\to w\in S$. By (1) applied to $T_i$, we have $f(wi)=a(w)\in h(T_i)$. Using closed membership once more gives $a(w)\in h(S)$. Therefore $F(w)\subseteq h(S)$ for every $w\in S$, so $g(S)\subseteq h(S)$. The assumed reverse inclusion proves $h=g$. This establishes minimality even without imposing condition $(1)$ on $h$.

Finally take $S=\{e\}\cup\{ei:i\ge1\}$. Then $\ell_g[S]=f[S]=\{f(e),a(e)\}$ has just two elements, whereas $g(S)$ is infinite. Thus $(2)_g$ fails.
$\square$

## Related Work
The space $S_\omega$ originates with Arkhangel'skiĭ and Franklin [2]. Dolecki, Starosolski and Watson [3, p. 166] describe the exact topology on finite words, and Uzcátegui [4, Section 2] gives its elementary properties and immediate-successor description of convergence. The contribution of this construction is not the ground space but the two-label assignment and the resulting minimal continuous hyperspace map.

Charatonik's minimality characterization [5, Theorem 5.2], which extends the 1998 work with W. J. Charatonik [6], applies to hyperspaces containing singletons and uses the values $g(\{x\})$. Nontrivial convergent sequence hyperspaces do not contain singletons. The present proof uses Lemma 7.8 of [1] to recover the principal labels through limit-changing approximations, then proves that the auxiliary labels are also forced. The earlier Example 7.10 of [1] satisfies $(1)$ and fails $(2)$, but is not minimal, since a fixed additional point can be removed.

The 2017 article of the same three authors [7] studies preservation and reflection of mapping properties for already induced maps. Andrade Durán's 2023 thesis [8, Chapters 2–4] continues this investigation for continua. Anaya, Hernández-Castañeda and Maya [9] study already induced maps of hyperspaces of totally disconnected compact sets. Anderson's 2026 study of decomposition hyperspaces [10] cites [1] but treats components and arc components of spaces of ordered decompositions. These are different from the minimality criterion in Question 7.12.

## AI Usage
OpenAI Dot developed the two-label construction, the proof of minimality and the exposition.

## AI Reviewers
A separate OpenAI Dot research agent independently checked the mathematical argument, exact source formulation, relevant prior work and exposition.

## References

1. David Maya, Patricia Pellicer-Covarrubias and Roberto Pichardo-Mendoza. [General properties of the hyperspace of convergent sequences](http://topology.nipissingu.ca/tp/reprints/v51/tp51009.pdf). *Topology Proceedings* 51:143–168, 2018; electronically published 15 September 2017.
2. A. V. Arhangel'skiĭ and S. P. Franklin. Ordinal invariants for topological spaces. *Michigan Mathematical Journal* 15:313–320, 1968. [doi:10.1307/mmj/1029000034](https://doi.org/10.1307/mmj/1029000034).
3. Szymon Dolecki, Andrzej Starosolski and Stephen Watson. [Extension of multisequences and countably uniradial classes of topologies](https://dml.cz/dmlcz/119375). *Commentationes Mathematicae Universitatis Carolinae* 44(1):165–181, 2003.
4. Carlos Uzcátegui. On the complexity of subspaces of $S_\omega$. *Fundamenta Mathematicae* 176:1–16, 2003. [doi:10.4064/fm176-1-1](https://doi.org/10.4064/fm176-1-1).
5. Janusz J. Charatonik. [Recent research in hyperspace theory](https://matematicas.unex.es/~extracta/Vol-18-2/18a2Chara.pdf). *Extracta Mathematicae* 18(2):235–262, 2003.
6. Janusz J. Charatonik and W. J. Charatonik. [Inducible mappings between hyperspaces](https://scholarsmine.mst.edu/math_stat_facwork/433/). *Bulletin of the Polish Academy of Sciences. Mathematics* 46:5–9, 1998.
7. David Maya, Patricia Pellicer-Covarrubias and Roberto Pichardo-Mendoza. Induced mappings on the hyperspace of convergent sequences. *Topology and its Applications* 229:85–105, 2017. [doi:10.1016/j.topol.2017.07.008](https://doi.org/10.1016/j.topol.2017.07.008).
8. Álvaro Javier Andrade Durán. [Funciones inducidas entre hiperespacios de sucesiones convergentes](https://noesis.uis.edu.co/bitstreams/c53f2899-94f6-4956-b106-06798dcc9bbc/download). Master's thesis, Universidad Industrial de Santander, 2023.
9. José G. Anaya, Martha Hernández-Castañeda and David Maya. Induced mappings on the hyperspace of totally disconnected sets. *Mathematica Slovaca* 74(4):1061–1069, 2024. [doi:10.1515/ms-2024-0077](https://doi.org/10.1515/ms-2024-0077).
10. Daron Anderson. The space of decompositions of a continuum. *Applied General Topology*, 2026. [doi:10.4995/agt.25262](https://doi.org/10.4995/agt.25262).
