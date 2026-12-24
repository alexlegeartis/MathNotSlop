# The questions

For $\mathcal F\subseteq 2^{[n]}$, let $v_s(E)$ be the row with one
coordinate for each $s$-subset $S\subseteq[n]$, equal to $1$ if
$S\subseteq E$ and $0$ otherwise. Say that $\mathcal F$ is
$s$-independent if its rows are linearly independent over $\mathbb Q$.

After Theorem 7.15, Babai and Frankl (Babai and Frankl 2022, 158) ask
whether $s$-independence survives replacing exact uniformity by the
condition that every set size avoids $L$ modulo $p$, while all
distinct-pair intersection sizes lie in $L$ modulo $p$, where $|L|=s$.
Theorem 5.37, to which the text refers, assumes a common size residue;
our counterexamples satisfy even that requirement. Separately, after
(43) in Section 7.5 they ask how small the other shadows of an
$s$-independent family can be. They give the uniform-family bound of
Frankl and Füredi; we determine the sharp ratios in the same sense
without uniformity and with the ground-set size fixed. Both passages
also appear in the 2024 update (Babai and Frankl 2024).

# Modular dependence at order one

Fix a prime $p$. Let $A,B$ be disjoint sets of labels of sizes $2p-1,2$.
The ground points are pairs $(I,J)$ with $I\subseteq A,\ J\subseteq B$
and $$(|I|,|J|)\in\{(p-1,1),(2p-2,2)\}.$$ A label’s set consists of the
points whose component contains that label. Write $a_i,b_j$ for the
associated point-incidence rows. At every point $|I|=(p-1)|J|$, so
$$\sum_{i\in A} a_i=(p-1)\sum_{j\in B}b_j.$$ This is a rational
dependence, not just a congruence.

The set sizes for $A,B$ are $2\binom{2p-2}{p-2}+2p-2$ and
$\binom{2p-1}{p-1}+2p-1$, both zero modulo $p$. Intersection sizes for
distinct labels of types $AA,AB,BB$ are
$2\binom{2p-3}{p-3}+2p-3,\ \binom{2p-2}{p-2}+2p-2,\ 2p-1$, respectively,
all congruent to $-1$. For $p\ge3$ use $\binom{p+r}{r}\equiv1\pmod p$
for $0\le r<p$; at $p=2$ the $AA$ binomial is zero and the intersection
has size one. Replacing each ground point by $c$ copies preserves the
dependence and gives intersection residue $-c$. Thus every nonzero pair
residue occurs, with the set sizes arbitrarily large.

#### Sharp rank deficit and minimum family size.

In any family of $m$ sets with distinct-pair intersection residue $\ell$
and all sizes avoiding $\ell$, the point-incidence Gram matrix modulo
$p$ has the form
$$\operatorname{diag}(|E|-\ell)_{E\in\mathcal F}+\ell J.$$ Its nullity
is at most one, and the rational point-incidence matrix therefore has
row deficiency at most one. If all set sizes have a common nonzero
residue $k$, their incidence columns sum modulo $p$ to $k\mathbf1$, so
any row relation has coefficient sum zero modulo $p$. The Gram equation
then forces each coefficient zero: the family is independent.

For common size residue zero and $\ell\ne0$, the Gram matrix can be
singular only when $m\equiv1\pmod p$, and its kernel then consists of
constant vectors. In a rationally dependent family, a primitive integer
relation therefore has all coefficients congruent to the same nonzero
value. Every support point belongs to a number of rows divisible by $p$.
If $m=p+1$, it belongs to precisely $p$, so it omits exactly one row.
Every row is omitted by at least one point: a row equal to the whole
support would contain every other row, contrary to the size and
intersection residues being different. Writing $T$ for the sum of all
coefficients, a column omitting row $i$ gives $T-c_i=0$. Hence all
$c_i=T$, contradicting a nonzero relation. A single nonempty set is
independent. The next possible size is $2p+1$, attained above.

#### The smallest parity families.

For $p=2$ there are five sets in a minimum family. A primitive relation
has odd coefficients and the two signs split as two positive and three
negative: neither sign can consist of a single row, since the other side
would then consist of subsets of that row. Every point belongs to both
sides and has even total incidence. A point in one positive row and all
three negative rows would force that positive coefficient to equal the
sum of the three negative magnitudes. At each point of that positive row
this leaves no other option than belonging to all three negative rows,
contradicting incomparability. Thus the only point types are one
positive plus one negative row, or two positive plus two negative rows.

Each negative pair has odd intersection, so each of the three
two-plus-two types has odd positive multiplicity. For any
positive-negative pair, the two associated two-plus-two multiplicities
have even sum; its one-plus-one type must therefore have odd positive
multiplicity. This gives exactly nine point types, each with arbitrary
odd positive multiplicity. Conversely, every such assignment gives the
required residues and a dependence with coefficients $+1$ and $-1$ on
the two sides. Hence nine support points are necessary and sufficient
for a five-set witness. We do not compare support sizes of larger
witnesses. None of these examples contradicts the known cardinality
bound.

# The sharp nonuniform shadow ratios

Write
$\partial_t\mathcal F=\{T:|T|=t,\ T\subseteq E\text{ for some }E\in\mathcal F\}$.
For $0\le s\le k\le n$, take the minimum of
$|\partial_t\mathcal F|/|\mathcal F|$ over nonempty $s$-independent
families on $[n]$ with every member of size at least $k$. This minimum
is zero for $t>k$; otherwise it is $$\begin{cases}
 \binom nt/\binom nk,& n\le k+s,\\[2pt]
 \binom nt/\binom ns,& n\ge k+s,\ t\le s,\\[2pt]
 \binom{k+s}{t}/\binom{k+s}{s},& n\ge k+s,\ s\le t\le k.
 \end{cases}$$ The formulas agree on the overlaps.

Indeed,
$$\binom{|E|-s}{k-s}v_s(E)=\sum_{\substack{K\subseteq E\\ |K|=k}}v_s(K),$$
by counting the extensions of each $s$-subset. Since the left-hand rows
are independent, their exterior product is nonzero. Its multilinear
expansion has a nonzero term selecting a $k$-subset $K_E\subseteq E$ for
each $E$. These chosen subsets are distinct and $s$-independent; every
one of their shadows is contained in the corresponding original shadow.
Hence it is enough to minimize among $k$-uniform families.

If $n\le k+s$, double-count $t$-subsets inside the selected $k$-sets.
Their minimum ratio is
$\binom{k}{t}/\binom{n-t}{k-t}=\binom nt/\binom nk$. The full $k$-layer
attains it and has independent rows by Gottlieb’s full-rank theorem
(Babai and Frankl 2022, Thm. 7.16). For $n\ge k+s,\ t\le s$, use
$|\partial_s\mathcal F|\ge|\mathcal F|$ and double-count $t$-subsets of
the $s$-shadow. To attain the bound, use a basis of $\binom ns$ rows of
the full $k$-layer’s inclusion matrix, which has full column rank by the
same theorem. The basis has the full $s$-shadow, since a column zero on
it would be zero on the whole matrix.

For $n\ge k+s,\ s\le t\le k$, apply the uniform Frankl–Füredi bound
(Babai and Frankl 2022, Thm. 7.30). The full $k$-layer on a fixed $k+s$
points attains it. For $t>k$, take one $k$-set. The reduction also
preserves any separately prescribed family cardinality, so the uniform
and nonuniform minima coincide in that formulation. We do not give a
formula for the uniform fixed-cardinality minimum.

# Relation to prior results

The modular construction refutes the independence extension, not the
cardinality inequality in Theorem 5.37, the uniform independence
theorem, or the separate questions about composite moduli. In the shadow
result, the ingredient beyond the established uniform bounds is the
selection of independent $k$-subsets, which works for all shadow ranks
at once.

# AI Usage

OpenAI Dot constructed the all-prime incidence families, proved
minimality and the five-set description, and developed the
independent-subset reduction for the shadow problem.

# AI Reviewers

A separate OpenAI Dot review checked the wording of both questions, the
incidence counts and coefficient argument, the sharp minimum row count,
and the exterior-product and shadow estimates.

## References

Babai, László, and Péter Frankl. 2022. *Linear Algebra Methods in
Combinatorics*. Authors’ manuscript.
<https://people.cs.uchicago.edu/~laci/babai-frankl-book2022.pdf>.



———. 2024. *Linear Algebra Methods in Combinatorics*. Version 2.2.1,
November 2024. Authors’ manuscript.
<https://people.cs.uchicago.edu/~laci/babai-frankl-book2024.pdf>.


