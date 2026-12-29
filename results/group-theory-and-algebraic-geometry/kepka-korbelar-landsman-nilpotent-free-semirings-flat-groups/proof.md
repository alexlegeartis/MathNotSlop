# Finite congruence-simple semirings without nontrivial nilpotents (2022)

Alexey Kravatskiy

Research led by OpenAI Dot; independently reviewed.

Every finite congruence-simple semiring with a multiplicatively absorbing element and no other nilpotent element is one of two specified two-element semirings, a finite field, or a flat extension of a finite group. This completes the classification conjectured by Kepka, Korbelář and Landsmann. The remaining noncommutative case follows by using a group in a minimal multiplicative ideal to separate elements with comparable additive order.

## The question

Following Kepka, Korbelář and Landsmann [Kepka–Korbelář–Landsmann 2022/23](https://arxiv.org/abs/2207.05448), we call a nonempty set $S$ a semiring if addition is associative and commutative, multiplication is associative, and both distributive laws hold. Neither operation is required to have an identity. A semiring is congruence-simple if its only congruences are equality and the universal relation, and these two relations are distinct. An element $w\in S$ is multiplicatively absorbing if $sw=ws=w$ for all $s\in S$. It is bi-absorbing if also $w+s=w$ for all $s$. A nontrivial nilpotent is an element $x\ne w$ such that $x^n=w$ for some positive integer $n$. The absence of nontrivial nilpotents is equivalent to $x^2\ne w$ for all $x\ne w$: if $x^n=w$ with the least such $n>1$, then $x^{n-1}\ne w$ and its square is $w$.

In Section 6 of their 2022 preprint [Kepka–Korbelář–Landsmann 2022/23](https://arxiv.org/abs/2207.05448), the authors conjecture that every finite congruence-simple semiring with a multiplicatively absorbing element $w$ and no nontrivial nilpotent has one of the following three mutually exclusive forms:


1. the two-element semiring $T_4$ or $T_8$;
1. a finite field;
1. $V(G)$, the flat extension of a finite group $G$.


Their semirings $T_4,T_8$ have two elements $a,b$, with $a^2=ab=ba=a$ and $b^2=b$; in $T_4$, $a+a=a$, $a+b=b$, $b+b=b$, whereas in $T_8$ all sums equal $a$. In both cases $a=w$. For any finite group $G$, the flat extension $V(G)$ has underlying set $G\cup\{w\}$, where $w\notin G$. Multiplication extends the group law with $w$ absorbing, and addition is given by $x+x=x$ and $x+y=w$ for $x\ne y$.

Theorem 5.1 of [Kepka–Korbelář–Landsmann 2022/23](https://arxiv.org/abs/2207.05448) establishes the first two alternatives or reduces the finite problem to an additively idempotent semiring with a bi-absorbing element $w$ whose complement $T=S\setminus\{w\}$ is closed under multiplication; the latter closure also appears in Theorem 4.6(ii). The commutative classification, even for infinite semirings with these hypotheses, is already established in their Corollary 5.3 using the commutative classification of El Bashir, Hurt, Jančařík and Kepka [El Bashir et al. 2001](https://doi.org/10.1006/jabr.2000.8483). The remaining case is finite and noncommutative. We present an argument valid in the finite class without a commutativity restriction.

**Theorem.** Let $S$ be a finite congruence-simple additively idempotent semiring with a bi-absorbing element $w$, such that $S\setminus\{w\}$ is closed under multiplication. Then $S$ is isomorphic to $V(G)$ for a finite group $G$. Consequently the finite classification conjectured in [Kepka–Korbelář–Landsmann 2022/23](https://arxiv.org/abs/2207.05448) holds.

## Proof

Let $S$ satisfy the theorem's more specific hypotheses, and put $T=S\setminus\{w\}$. Then $T$ is a nonempty finite semigroup under multiplication.

**1. A group in a minimal multiplicative ideal.** Write $T^1$ for $T$ with a multiplicative identity adjoined if necessary (the identity may already exist). An ideal of the semigroup $T$ is a nonempty subset $I$ with $TI\cup IT\subseteq I$. Choose a minimal nonempty ideal $I$ of $T$, which exists by finiteness. For every $h\in I$, the principal two-sided ideal $T^1hT^1$ is a nonempty ideal of $T$ contained in $I$, so it equals $I$.

Choose an idempotent $e\in I$: every element of the finite semigroup $I$ has an idempotent positive power, since its powers are eventually periodic. For an element $z\in I$, once the powers of $z$ have period $p>0$ beginning at an exponent $N$, take a positive multiple $m$ of $p$ with $m\ge N$; then $z^{2m}=z^m$. Thus $e^2=e$.

Let
$$
H=eT^1e.
$$
It is a finite monoid with identity $e$, contained in $I$, because $I$ is a two-sided ideal. For any $h\in H$, minimality of $I$ gives $a,b\in T^1$ such that $ahb=e$. Multiplying by $e$ on both sides and using $eh=he=h$ gives
$$
(eae)h(ebe)=e.
$$
All three factors are in $H$. In a finite monoid, every factor of a product equal to the identity is a unit. Indeed, if $uv=1$, left multiplication by $u$ is surjective (since $u(vx)=x$ for every $x$), and hence injective by finiteness; from $u(vu)=u=u1$ one gets $vu=1$. Applying this observation to a product of three factors, first to the first factor and the product of the other two, and then to the second factor and a suitable right inverse, shows all factors are units. In particular every $h\in H$ is a unit. Thus $H$ is a finite group. This is the familiar minimal-ideal local-group fact, here proved directly without a representation theorem.

**2. A sandwich congruence.** Define an equivalence relation $\rho$ on $S$ by
$$
x\,\rho\,y
\quad\Longleftrightarrow\quad
eaxbe=eaybe \quad\text{for all }a,b\in T^1.
$$
Expressions containing the formal adjoined identity are interpreted simply by omitting that factor; no addition involving the adjoined identity is needed.

This is a semiring congruence. Reflexivity, symmetry and transitivity follow immediately from equality of all sandwich values. For $x\rho y$ and $s\in S$, distributivity gives
$$
ea(x+s)be=eaxbe+easbe=eaybe+easbe=ea(y+s)be,
$$
so $x+s\rho y+s$. If $s\in T$, then
$$
 ea(sx)be=e(as)xbe=e(as)ybe=ea(sy)be,
$$
because $as\in T^1$; similarly $ea(xs)be=eax(sb)e=eay(sb)e=ea(ys)be$, since $sb\in T^1$. If $s=w$, both products are $w$, so the conclusion is again valid. Compatibility in both arguments follows by transitivity.

The relation is not universal: for $x\in T$, the choices $a=b=1$ give $exe\in T$, by multiplicative closure of $T$, whereas $ewe=w\notin T$. By congruence-simplicity we conclude
$$
\rho=\operatorname{id}_S.
$$

**3. The additive order is flat.** Additive idempotence induces the partial order $x\le y$ if and only if $x+y=y$. The element $w$ is greatest (bi-absorbing). Distributivity makes multiplication order-preserving on both sides: for instance $x\le y$ gives $(sx)+(sy)=s(x+y)=sy$, hence $sx\le sy$. The same holds for formal identity contexts, interpreted as no multiplication.

The restriction of this order to the finite group $H$ is equality. Indeed, if $g,h\in H$ and $g\le h$, multiply on the left by $g^{-1}\in H$ to obtain $e\le k=g^{-1}h$. Repeated multiplication gives
$$
e\le k\le k^2\le\cdots\le k^{m}=e
$$
for the finite order $m$ of $k$ in $H$. By antisymmetry $k=e$, so $g=h$.

Now suppose $x,y\in T$ and $x\le y$. For all $a,b\in T^1$, order preservation gives $eaxbe\le eaybe$. Both elements belong to $H=eT^1e$, because $axb,ayb\in T$. They must therefore be equal. Thus $x\rho y$, which implies $x=y$. The nonabsorbing elements form an antichain.

Consequently, if $x,y\in T$ are distinct, then $x+y=w$: their sum is an upper bound of both, and if it were in $T$, the antichain property would force $x=y$. The addition on $S$ is therefore exactly flat addition: all equal summands sum to themselves, any unequal summands sum to $w$, and sums with $w$ are $w$.

**4. All nonabsorbing elements form a group.** If distinct $x,y\in T$ had $sx=sy$ for some $s\in T$, then by flatness and distributivity
$$
w=s(x+y)=sx+sy=sx\in T,
$$
a contradiction. Thus left cancellation holds on $T$; the proof for right cancellation is the same. A nonempty finite cancellative semigroup is a group. For completeness, if $u\in T$ and $j>0$ satisfy $u^j=u^{2j}$, then $f=u^j$ is idempotent. For any $t\in T$, $f(ft)=ft=f t$ and left cancellation yields $ft=t$. Likewise right cancellation yields $tf=t$. Thus $f$ is an identity of $T$. The left and right translations by $t$ are bijective, because they are injective on the finite set; in particular each $t$ has an inverse. Hence $T=G$ is a finite group, and $S=V(G)$ as claimed.

This completes the proof of the residual case and, with source Theorem 5.1, the full original Conjecture.

**Exact completeness and disjointness.** Conversely, $T_4,T_8$ are both congruence-simple by their two-element size, and their nonabsorbing element is multiplicatively idempotent. Each finite field is congruence-simple and has no nonzero nilpotent. For any finite group $G$, the flat extension $V(G)$ is a semiring by group cancellativity; it is congruence-simple, since identifying distinct group elements $x,y$ and adding $x$ identifies $x$ with $w$, while identifying $w$ with any $x\in G$ and multiplying by arbitrary group elements identifies $w$ with all $G$. Products of elements of $G$ are never $w$. The three cases are disjoint: $T_4$ has an additive neutral element but is not a ring, $T_8$ has nonidempotent addition (its nonabsorbing element squares multiplicatively to itself but sums with itself to $w$), and $V(G)$ is additively idempotent with bi-absorbing element. A finite field is additively a group, not idempotent (its cardinality at least two), and has additive neutral absorbing element, not a bi-absorber. In $V(G)$, the unique multiplicatively absorbing element $w$ is also additively absorbing and therefore cannot be additively neutral, since $|V(G)|\ge2$. In $T_4$ the multiplicatively absorbing element is additively neutral. This includes the case of the trivial group, where $V(G)\cong T_6$. Thus the exact "just one" wording is fulfilled.

## Earlier work and scope

Theorems 4.6 and 5.1 of [Kepka–Korbelář–Landsmann 2022/23](https://arxiv.org/abs/2207.05448) supply the preliminary reductions, their Example 5.2 gives the flat group examples, and their Corollary 5.3 supplies the commutative case via [El Bashir et al. 2001](https://doi.org/10.1006/jabr.2000.8483). Our argument addresses the remaining finite case through a faithful family of multiplication contexts whose values lie in a finite group. In particular, we do not claim the broader classification of finite simple additively idempotent semirings proposed by Kendziorra and Zumbrägel [Kendziorra–Zumbrägel 2013](https://arxiv.org/abs/1201.0272). That work introduces flat group factors and their box products with semirings of semilattice endomorphisms; the unrestricted conjecture allows nontrivial nilpotents.

Kepka, Korbelář and Němec [Kepka–Korbelář–Němec 2020](https://doi.org/10.1007/s00233-020-10101-w) study a subclass of congruence-simple semirings with a bi-absorbing element through distinguished semimodules, including infinite cases. The publisher preview and associated metadata describe this scope, but the full article was not available for comparison. Siejwa [Siejwa 2026](https://arxiv.org/abs/2608.29961) resolves conjectures on multiplicatively idempotent and multiplicatively divisible semirings from a different paper of Kepka, Korbelář and Landsmann [Kepka–Korbelář–Landsmann 2023, multiplicative idempotence](https://arxiv.org/abs/2207.08160). His multiplication-context congruences in the multiplicatively idempotent case are related techniques; the present argument does not assume multiplicative idempotence. We claim no absolute priority and no general infinite classification.

## AI Usage
Research and first drafting were led by OpenAI Dot.

## AI Reviewers
A separate OpenAI Dot researcher independently reviewed the exact mathematical proof, source statement and scope relative to earlier work.
