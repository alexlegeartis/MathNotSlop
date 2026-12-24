# The original question

Let $\mathcal A$ be a nonempty finite intersecting family of nonempty
sets of size at most $n$, on its support $X=\bigcup\mathcal A$. The
family is $n$-minimal if no other nonempty intersecting family of such
subsets is definable from it. Definability on finite support means
invariance under $\operatorname{Aut}(\mathcal A)$ by (Caicedo et al.
2009, Lemma A.12). A family is *large* if it is $n$-minimal and attains
the maximum cardinality $\psi(n)$ among those families (Definition 3.3).

Definition 3.16 calls an $n$-uniform family *strongly minimal*, or
*sminimal*, if its automorphism group acts transitively both on the
family and on all subsets of each size $r<n$ of its support. Question
3.17, on page 13, reads: “If $\mathcal A$ is large, is it sminimal?” We
show that, for $n\ge15$, no large family is sminimal.

# The exact strongly minimal bound

Let $\mathcal A$ be a nonempty $n$-uniform intersecting family on $v$
points such that all $(n-1)$-subsets are in equally many members. This
holds for a strongly minimal family. Set $\rho=|\mathcal A|/\binom vn$.
For each $0\le r<n$, all $r$-subsets have equal degrees, by counting the
$(n-1)$-subsets extending an $r$-subset within each member. Thus each
fixed $r$-subset is in $\rho\binom{v-r}{n-r}$ members.

Fix a member $T$. The number of members disjoint from $T$ is zero. In
inclusion–exclusion for this count, the terms of orders $r<n$ are $\rho$
times the corresponding terms for the full $n$-layer. The last term has
degree $1$ instead of $\rho$, since $T$ is a member. Hence
$$0=\rho\binom{v-n}{n}+(-1)^n(1-\rho).$$ If $v<2n$, then $\rho=1$, and
the claimed upper bound follows. If $v\ge2n$ and $n$ is even, the first
term is positive and the second nonnegative, which is impossible.
Suppose $n\ge3$ is odd. At $v=2n$, the equation gives $\rho=1/2$, hence
the upper bound with equality. At $v\ge2n+1$, the degree of each
$(n-1)$-subset is the positive integer
$$\rho(v-n+1)=\frac{v-n+1}{\binom{v-n}{n}+1}.$$ For $d=v-n\ge n+1$,
$\binom dn\ge d$, with equality only at $d=n+1$: at $d\ge n+2$ use
$\binom dn\ge\binom d2>d$. Thus $v=2n+1$ and the degree is one. Here the
ratio of the family size to $\binom{2n-1}{n}$ is
$2(2n+1)/((n+1)(n+2))<1$. The case $n=1$ is immediate. Finally the full
$n$-layer on $2n-1$ points is intersecting and satisfies both
transitivity conditions, so the upper bound $\binom{2n-1}{n}$ is sharp.

# A larger minimal family in every rank $n\ge15$

Put $m=n-4$, and partition the support into $m$ blocks of size five. Use
the authors’ wreath-product family (Caicedo et al. 2009, Theorem 3.20):
a member takes all five points from one block and one point from each
other block. The family is intersecting, and its size is $m5^{m-1}$. The
group $G$ of block permutations and within-block permutations acts
transitively on its members. We verify $n$-minimality for this fixed
block size and every $m\ge11$.

Take a nonempty subset $C$ of size at most $n$, with sorted occupancies
$a_0\le\cdots\le a_{m-1}$ between zero and five. If $a_i+a_{m-1-i}\le5$
for every $i$, reverse the blocks in this order and choose a
within-block bijection so the incoming selected elements avoid those of
$C$. The same is possible for a central block if there is one. This
gives a translate of $C$ disjoint from $C$.

Otherwise take $i\le(m-1)/2$ violating the inequality, and put $x=a_i$,
$y=a_{m-1-i}$. Then $1\le x\le y\le5$ and $y\ge6-x$. If $i\ge1$,
$$|C|\ge (m-2i-1)x+(i+1)\max(x,6-x).$$ For $x\ge3$ the right side is at
least $3(m-i)>m+4$, since $m\ge11$. For $1\le x\le3$ it is linear with
endpoint values $m+4+3i$ and $3(m-i)$, both again greater than $m+4$.
Thus $i=0$. In this case $|C|\ge(m-1)x+y\ge(m-2)x+6$; the bound
$|C|\le m+4$ forces $x=1$, $y=5$, and all remaining occupancies one.
This is precisely membership in $\mathcal A$.

Every other eligible $C$ has a disjoint translate. A nonempty
$G$-invariant intersecting family therefore contains only members of
$\mathcal A$, and transitivity forces it to equal $\mathcal A$. This
proves $n$-minimality, as in the criterion of (Caicedo et al. 2009,
Lemma 3.19).

At $n=15$,
$$\psi(15)\ge11\cdot5^{10}=107{,}421{,}875>77{,}558{,}760=\binom{29}{15}.$$
Increasing $n$ by one multiplies our construction size by $5(m+1)/m>5$;
it multiplies the strongly minimal bound by $(2n)(2n+1)/(n(n+1))<4$.
Thus $\psi(n)>\binom{2n-1}{n}$ throughout $n\ge15$, proving the negative
answer.

# Related work and scope

The construction and orbit criterion are from (Caicedo et al. 2009). We
use the intended nonempty-set convention and do not determine the first
failing rank, largest extremizers, Questions 3.15 or 3.27, or
monotonicity of $\psi$.

# AI Usage

OpenAI Dot derived the design bound, specialized and checked the
construction, screened priority, and drafted the note.

# AI Reviewers

Independent OpenAI review checked the source, design bound, orbit proof
and growth comparisons. The exact-question check against Left to Solve
found no match; it is not an exhaustive priority guarantee.

## References

Caicedo, Andrés Eduardo, John D. Clemens, Clinton Conley, and Benjamin
D. Miller. 2009. “Defining Small Sets from $\kappa$-Cc Families of
Subsets I: Families of Finite Sets.”
<https://www.math.cmu.edu/~clintonc/onlinepapers/intersectingone.pdf>.


