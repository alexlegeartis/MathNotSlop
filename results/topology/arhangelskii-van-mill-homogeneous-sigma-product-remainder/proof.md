# Homogeneity of the complement of the standard Σ-product (2016)

Written by Alexey Kravatskiy.

Research led by OpenAI Dot.

30 December 2026.

## Abstract

The complement of the standard countable-support $\Sigma$-product in the Cantor cube $2^{\omega_1}$ is homogeneous in ZFC. Disjoint two-coordinate Boolean automorphisms preserving the $\Sigma$-product act transitively on its complement. Consequently the $\Sigma$-product itself is a noncompact countably compact topological group with a homogeneous remainder. This answers two linked questions of Arhangel'skii and van Mill. We also identify all homeomorphism orbits of the complement for larger uncountable weights.

## The original questions
Let $2=\mathbb F_2$ with the discrete topology, $2^I$ its product as a topological Boolean group, and
$$
 \Sigma_I=\{x\in 2^I:|\operatorname{supp}(x)|\leq\aleph_0\},
 \qquad
 \operatorname{supp}(x)=\{\alpha\in I:x_\alpha=1\}.
$$
In [Arhangel'skii–van Mill (2016/2017)](https://staff.fnwi.uva.nl/j.vanmill/papers/papers2017/ArhMill2015_3_3final.pdf#page=7) (p. 7, Questions 5.2 and 5.3), electronically published on 15 January 2016, Arhangel'skii and van Mill ask whether $2^{\omega_1}\setminus\Sigma_{\omega_1}$ is homogeneous and whether a noncompact countably compact topological group has a homogeneous remainder in some compactification. The questions are linked: an affirmative answer to the first gives an example for the second.

A space is homogeneous if for any two points there is a self-homeomorphism carrying one to the other. The source shows that the complement of $\Sigma_{\omega_1}$ has at most two point types, distinguished by whether the zero set is countable or uncountable, using coordinate permutations and translations. The source's Proposition 4.1 also proves nonhomogeneity for cubes of weight greater than $\aleph_1$. We merge the two remaining point types at weight $\aleph_1$ by an explicit ambient automorphism.

## Disjoint two-coordinate transvections
**Lemma.** Suppose that $I$ is infinite, $|I|=\kappa$, and $|\operatorname{supp}(x)|=\kappa$ for $x\in 2^I$. There is a continuous group automorphism $T_x$ of $2^I$ preserving $\Sigma_I$ setwise and sending $x$ to the constant-one point $\mathbf 1$.

*Proof.*
Put $A=I\setminus\operatorname{supp}(x)$ and $B=\operatorname{supp}(x)$. Choose an injection $j:A\to B$, possible since $|A|\leq|B|$. The pairs $(j(a),a)$, $a\in A$, are disjoint. Apply the involution $(u,v)\mapsto(u,u+v)$ on each pair, with addition in $\mathbb F_2$, and leave the other coordinates unchanged. Explicitly,
$$
  (T_x(z))_i=
  \begin{cases}
  z_i+z_{j(i)}, & i\in A,\\
  z_i, & i\notin A.
  \end{cases}
$$
Every output coordinate depends continuously on at most two inputs, so $T_x$ is continuous in the product topology. It is a group homomorphism, and $T_x^2=\mathrm{id}$ since $j(i)\notin A$ for $i\in A$. A countably supported input meets at most countably many of the disjoint pairs, and its image therefore has countable support. The involution property gives equality $T_x(\Sigma_I)=\Sigma_I$.

Each zero of $x$ is paired with a one, so it becomes one, and all old ones are preserved. Thus $T_x(x)=\mathbf1$. $\square$

**Theorem.** The space $2^{\omega_1}\setminus\Sigma_{\omega_1}$ is homogeneous in ZFC. More strongly, the ambient continuous Boolean automorphisms preserving $\Sigma_{\omega_1}$ act transitively on it.

*Proof.*
Every point of this complement has uncountable support and hence support of cardinality $\aleph_1$. Given two such points $x,y$, the lemma gives $T_y^{-1}T_x$ carrying $x$ to $y$ and preserving $\Sigma_{\omega_1}$ setwise. Its restriction to the complement is the required homeomorphism. $\square$

**Corollary.** There exists a noncompact countably compact topological group with a homogeneous remainder in a compactification.

*Proof.*
Take $G=\Sigma_{\omega_1}\leq K=2^{\omega_1}$. The group is dense in $K$, since a nonempty basic cylinder fixes only finitely many coordinates and contains a point of finite support. It is proper ($\mathbf1\notin G$), hence not compact. For any countable subset $C\subseteq G$, the set $J=\bigcup_{z\in C}\operatorname{supp}(z)$ is countable. Then $C$ lies in the compact subcube
$$
    K_J=\{z\in K:z_\alpha=0\text{ for }\alpha\notin J\}
       \subseteq G.
$$
It follows that $G$ is countably compact: otherwise a countable open cover with no finite subcover would supply a sequence of points outside its first $n$ members at stage $n$, contradicting compactness of the subcube containing that sequence. Thus $K$ is a compactification of a noncompact countably compact topological group $G$, and its remainder is homogeneous by the theorem. $\square$

## Orbit classification for larger weights
The same transvections also complete the orbit classification for arbitrary uncountable $\kappa$. This is a companion to the original questions; their affirmative answers do not depend on it. The separating invariant is the one underlying [Arhangel'skii–van Mill (2016/2017)](https://staff.fnwi.uva.nl/j.vanmill/papers/papers2017/ArhMill2015_3_3final.pdf#page=7) (Proposition 4.1).

**Proposition.** For $Y=2^\kappa\setminus\Sigma_\kappa$, the orbits of the full homeomorphism group of $Y$ are precisely
$$
    Y_\mu=\{x\in Y:|\operatorname{supp}(x)|=\mu\},
    \qquad \aleph_1\leq\mu\leq\kappa
$$
where $\mu$ ranges over cardinals. In particular, among uncountable weights the complement is homogeneous exactly at $\kappa=\aleph_1$.

*Proof.*
Put $K=2^\kappa$ and $G=\Sigma_\kappa$. First, every continuous $f:G\to\mathbb R$ extends continuously over $K$. To see this directly, fix $\epsilon>0$. There is a finite coordinate set $F$ such that agreement on $F$ implies $|f(u)-f(v)|<\epsilon$ for $u,v\in G$. Otherwise recursively choose $u_n,v_n\in G$ agreeing on finite $F_n$ but with $|f(u_n)-f(v_n)|\geq\epsilon$. Enumerate the countable set $S_j=\operatorname{supp}(u_j)\cup\operatorname{supp}(v_j)$ after each choice. At stage $n$, require $F_n$ to contain the first at most $n$ entries of each $S_j$, $j<n$. The points lie in the compact metrizable subcube supported on $S=\bigcup_j S_j$, and eventually agree at each coordinate of $S$. A convergent subsequence of the pairs has equal component limits, contradicting continuity of $f$.

For each $m$ choose a finite coordinate set controlling the oscillation by $2^{-m}$. On each cylinder of its finite partition of $K$, assign the value of $f$ at a point of finite support in that cylinder. The resulting continuous step functions $g_m$ satisfy $|g_m-f|<2^{-m}$ on $G$. By density they are uniformly Cauchy on $K$, and their uniform limit extends $f$.

The translate $\mathbf1+G$ lies in $Y$ and is dense in $K$ and $Y$. Hence every continuous real-valued function on $Y$ extends over $K$: extend its restriction to $\mathbf1+G$ by the preceding argument and use density to recover the original function everywhere on $Y$. For any homeomorphism $h:Y\to Y$, apply this to each coordinate of $h$ and $h^{-1}$. The coordinate extensions still take values in the closed set $\{0,1\}$ by density. Together they define continuous self-maps of $K$ whose compositions are the identity on the dense subset $Y$, hence on $K$. Thus every $h$ extends to a homeomorphism of $K$ preserving $G$ setwise, as used in [Arhangel'skii–van Mill (2016/2017)](https://staff.fnwi.uva.nl/j.vanmill/papers/papers2017/ArhMill2015_3_3final.pdf#page=7) (Proposition 4.1).

For $x\in Y$ consider the invariant
$$
  m(x)=\min\{|D|: D\subseteq G,\ x\in\overline D^{\,K}\}.
$$
It is unchanged by the ambient extensions above. If $\mu=|\operatorname{supp}(x)|\geq\aleph_1$ and $|D|<\mu$, the union of the supports of $D$ has cardinal at most $\max(\aleph_0,|D|)<\mu$. A coordinate of $\operatorname{supp}(x)$ missing that union defines an open cylinder containing $x$ but disjoint from $D$. Conversely, the characteristic functions of the finite subsets of $\operatorname{supp}(x)$ form a family in $G$ of cardinal $\mu$ whose closure contains $x$, by the definition of basic cylinders. Hence $m(x)=\mu$, also for singular $\mu$. Different support cardinalities cannot be in the same orbit.

If $x,y$ have equal support size $\mu<\kappa$, both their zero sets have cardinal $\kappa$. A permutation of coordinates matching the two supports and their complements sends $x$ to $y$ and preserves $G$. If their equal support size is $\kappa$, use the transvection lemma instead. This proves the classification. $\square$

## Related Work
The original article [Arhangel'skii–van Mill (2016/2017)](https://staff.fnwi.uva.nl/j.vanmill/papers/papers2017/ArhMill2015_3_3final.pdf#page=7) proves nonhomogeneity at higher uncountable weights (Proposition 4.1) and analyzes the two possible point types at weight $\aleph_1$ on p. 7. Its Example 4.3 gives a noncompact pseudocompact group with a homogeneous remainder, and the discussion that follows supplies a conditional countably compact construction assuming an Ulam-measurable cardinal. Our construction answers the countably compact existence question in ZFC.

In the earlier paper [Arhangel'skii–van Mill (2016)](https://doi.org/10.1090/proc/13172) (Theorem 4.2 and Example 5.3), the authors treat complements of countable dense subsets under Martin's axiom with the negation of the continuum hypothesis, and give a countably compact group none of whose remainders is homogeneous. Their Part II [Arhangel'skii–van Mill (2015)](https://doi.org/10.4064/ba63-1-8) similarly concerns a group with no homogeneous remainder. These are different from the present positive result. Their later splitting paper [Arhangel'skii–van Mill (2020)](https://staff.fnwi.uva.nl/j.vanmill/papers/papers2020/ArhangelskiiMill_1-2020-A.pdf#page=6) (Section 3, p. 6) uses a free-ultrafilter index-two splitting of Cantor cubes, rather than the standard countable-support subgroup and its complement; it also recalls the extension argument for dense pseudocompact subspaces.

Coordinate permutations, countable-support topology, and the ambient extension and closure-cardinality invariant are established ingredients. The disjoint-pair transvections join the two point types explicitly. We answer Questions 5.2 and 5.3 as one linked historical result. No claim is made that the homogeneous remainder is itself a topological group, or that Question 5.1 for arbitrary continuum cardinal is resolved.

## AI Usage

OpenAI Dot developed the disjoint-coordinate transvection construction and the support-cardinality orbit argument, and prepared the exposition.

## AI Reviewers

A separate OpenAI Dot research agent independently checked the original questions, the automorphism and countable-compactness arguments, the full orbit classification, and relevant prior work.

## References

[Full bibliography](refs.bib).
