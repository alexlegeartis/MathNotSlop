# A commutative uniserial loop with doubled rational cuts (2010)

Alexey Kravatskiy

## The question

A loop is a set with a two-sided identity and a multiplication for which each left and right translation is a bijection. A subloop contains the identity and is closed under multiplication and both divisions. A loop is uniserial if its subloops are linearly ordered by inclusion.

[Ježek and Kepka (2010), Remark 3, p. 265](https://emis.de/ft/12162#page=3), constructed a groupoid whose nonempty subgroupoids are precisely the rational lower sets. They asked whether the resulting chain, with a least element added, could be realized by a uniserial loop. Their Theorem 1 already uses successive squaring in a one-step extension construction. We use successive squaring together with a single simultaneous construction over a join-semilattice.

## Theorem

Let $S$ be a countable join-semilattice with least element $0$. There is an at most countable commutative loop $L$ whose subloop lattice is isomorphic to the lattice of the nonempty, join-closed lower sets of $S$. If $S\ne\{0\}$, the loop can be taken countably infinite.

### Construction

The trivial case $S=\{0\}$ is immediate. Otherwise take a set $L=\{e\}\sqcup((S\setminus\{0\})\times\mathbb N)$, with grade function $g(e)=0$, $g(s,i)=s$. Begin a partial multiplication table by setting $ex=xe=x$ for every $x$. We extend the table by finitely many entries at each stage. The following conditions will be preserved:

1. The table is symmetric and each output occurs at most once in any row.
2. Every assigned triple $ab=c$ satisfies
   $$g(a)\vee g(b)=g(a)\vee g(c)=g(b)\vee g(c). \tag{1}$$
3. The directed graph of prescribed squares on nonidentity elements is acyclic.

The initial table has these properties. Call an element fresh if it is nonidentity and occurs in no currently prescribed triple with both inputs nonidentity. There are infinitely many fresh choices of every nonzero grade at each finite stage, and they may be chosen to avoid any specified finite set.

All prescribed square edges below have fresh targets of the same grade as their inputs. At a finite stage, following the square edges from a nonidentity element $x$ must therefore end at an element $q$ of grade $g(x)$ with no prescribed square. A subloop containing $x$ necessarily contains every element of this finite path.

Arrange the following countable requirements in a single sequence, each occurring at a finite stage.

**Products.** For every pair $a,b$, assign $ab$ if it has not yet been assigned. Both inputs are then nonidentity. Choose fresh $c$ of grade $g(a)\vee g(b)$, distinct from $a,b$, and set $ab=ba=c$. The two rows were missing $c$: freshness excludes its earlier appearance in a nonidentity-input triple and the identity-column outputs are $a,b$. The cells were unassigned by symmetry. Equation (1) holds; if $a=b$, the new square has a fresh target of the same grade.

**Divisions.** For every row $a$ and desired output $c$, arrange that $c$ occurs in row $a$. If it does not, then $a\ne e$ and $c\ne a$. Choose fresh $b$ with grade $g(a)\vee g(c)$, avoiding $a,c$, and set $ab=ba=c$. This grade is nonzero even when $c=e$. The fresh element $b$ ensures that both cells are unassigned and row $b$ has only its identity-column output $b$, which is not $c$. The other row was missing $c$ by assumption. Equation (1) holds and no square is prescribed.

**Generation of lower grades.** For every nonidentity pair $x,t$ with $g(t)\le g(x)$, require that a subloop containing $x$ contains $t$. Let $q$ be the terminal element of the current square path from $x$. Choose distinct fresh $u,v$ of grade $g(x)$, avoiding $q,t$, and prescribe
$$q^2=u,\qquad u^2=v,\qquad uv=vu=t.$$
The first two squares are legal since their cells are empty and the targets are fresh when used. Afterwards row $u$ has only outputs $u,v$ and row $v$ only output $v$. Since $t\notin\{u,v\}$, the final product is legal. The two square edges have constant grade, and the final product satisfies (1) because both inputs have the same grade and $g(t)$ is at most that grade. Any subloop containing $x$ contains $q,u,v$ and hence $t$.

**Generation of joins.** For every pair $x,y$ with incomparable grades $s,t$, arrange that any subloop containing both contains an element of grade $s\vee t$. Their finite square paths are disjoint because each path has constant grade. Let their terminal elements be $q_x,q_y$. Choose fresh $u,v,w$ of respective grades $s,t,s\vee t$, all distinct, and prescribe
$$q_x^2=u,\qquad q_y^2=v,\qquad uv=vu=w.$$
The square assignments are legal. After them $u,v$ have occurred only as outputs; their rows still have only identity-column entries. Hence the final product preserves row injectivity and satisfies (1). Subloops containing $x,y$ contain $u,v,w$. If $s,t$ are comparable, their join already occurs.

Each stage is possible and preserves all three conditions. In particular every new square has its own grade and a fresh target, so acyclicity persists. The union of the nested tables has a product for every pair and every output occurs exactly once in every row, by the product and division requirements. Symmetry gives bijective columns as well. This is a commutative loop with identity $e$, and (1) holds for every triple.

### The subloop lattice

If $I$ is a nonempty join-closed lower set of $S$, define $L_I=\{x:g(x)\in I\}$. It contains $e$. Whenever two of $a,b,c$ in a product triple $ab=c$ belong to $L_I$, (1) implies that the grade of the third is at most the join of the two known grades. That join belongs to $I$, so the third belongs to $L_I$. This establishes closure under multiplication and both divisions.

Conversely, if $H$ is a subloop, $g(H)$ contains $0$. The lower-grade requirement shows that for every nonzero $s\in g(H)$, every element of grade at most $s$ lies in $H$. Thus $g(H)$ is a lower set and $H$ contains the entire layer for every grade it contains. The join requirement ensures $g(H)$ contains the join of every incomparable pair of its grades; comparable pairs are immediate. Consequently $g(H)$ is an ideal and $H=L_{g(H)}$.

The two maps $I\mapsto L_I$ and $H\mapsto g(H)$ are inverse inclusion-preserving maps. This proves the claimed lattice isomorphism.

## The doubled rational chain

Take $S=\{\bot\}\sqcup\mathbb Q$ with a new least element $\bot$ and join equal to the maximum. Its nonempty lower sets, after deleting $\bot$, are precisely all rational lower sets, including the empty set and $\mathbb Q$. Any proper nonempty rational lower set $D$ has a real supremum $r$; it contains every rational below $r$ and none above. At irrational $r$ this determines one cut, whereas at rational $r$ there are two cuts, according to whether $r$ is included. These cuts are ordered by inclusion, and the empty and total sets supply the bottom and top. Thus the theorem answers the exact question affirmatively.

## A general consequence

Every algebraic lattice with at most countably many compact elements is isomorphic to the subloop lattice of an at most countable commutative loop. Its compact elements form a countable join-semilattice with least element; the ordinary ideal representation identifies each lattice element with the compact elements below it. To see the inverse, send an ideal $I$ to $\sup I$. If a compact element lies below this supremum, it lies below the join of finitely many members of $I$, hence belongs to $I$. Algebraicity ensures the converse inverse. Apply the theorem.

The classical [Birkhoff–Frink representation](https://doi.org/10.1090/S0002-9947-1948-0027263-2) by subalgebras does not impose the loop identities and unique divisions. The countable hosts constructed here do not resolve the finite-host question discussed by [Foguel and Hiller (2016)](https://doi.org/10.1007/s00025-015-0481-z). Neither associativity nor power-associativity is asserted. The broader algebraic-lattice consequence is part of the proof of the one historical question above.

## AI Usage

The research and preparation of this note were led by OpenAI Dot.

## AI Reviewers

An independent OpenAI Dot agent checked the partial-table construction, the lattice isomorphism, the exact source question, and the distinction from earlier results.
