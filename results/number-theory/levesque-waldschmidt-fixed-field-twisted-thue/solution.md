# Effective bounds for all fixed-field twisted Thue equations (Levesque–Waldschmidt, 2013)

Alexey Kravatskiy

Assisted by OpenAI Dot (GPT-6.3 Astra, Max reasoning).

Part of [SLOP: Solving Small and Large Open Problems](https://mathnotslop.github.io/).

## Abstract

The full fixed-α conjecture follows from the cited effective truncated Vojta theorem. The same method computes representatives of the authors’ 2012 Thue–Mahler equivalence classes.

## 1. Original question and statements

Fix an algebraic number $\alpha$ of degree at least three and put $K=\mathbb Q(\alpha)$. For every $\epsilon\in\mathcal O_K^\times$ with $d_\epsilon=[\mathbb Q(\alpha\epsilon):\mathbb Q]\ge3$, let $F_\epsilon\in\mathbb Z[X,Y]$ be the homogenization of the primitive irreducible polynomial of $\alpha\epsilon$ with positive leading coefficient. Levesque and Waldschmidt asked for one computable exponent, depending only on $\alpha$, for all these forms ([2013, Conjecture 1, p. 118 / author PDF p. 1](https://webusers.imj-prg.fr/~michel.waldschmidt/articles/pdf/ThueFamiliesMJCNT.pdf#page=1)). Their desired estimate is

> “There exists an effectively computable constant $\kappa_1>0$, depending only upon $\alpha$, such that …
>
> $\max\{|x|,|y|,\exp h(\alpha\epsilon)\}\le m^{\kappa_1}$.”

The quantifiers are $m\ge2$, $x,y\in\mathbb Z$, $xy\ne0$, and $|F_\epsilon(x,y)|\le m$, with no restriction on the unit rank or the size or separation of conjugate moduli. The field $\mathbb Q(\alpha\epsilon)$ is allowed to be a proper subfield of $K$. The same question occurs in Waldschmidt's [March 11, 2013 Lahore lecture summary, p. 2](https://webusers.imj-prg.fr/~michel.waldschmidt/articles/pdf/WorkshopToruExtendedAbstract-miw.pdf#page=2) and in his [2017 survey, §3.3, Conjecture 1](https://webusers.imj-prg.fr/~michel.waldschmidt/articles/pdf/ProcHRI2017ThueEquations.pdf#page=13). Here $h$ is absolute logarithmic Weil height.

**Theorem 1.** Under these hypotheses put $M=|F_\epsilon(x,y)|$, which is nonzero. One can compute $C_\alpha>0$ from $\alpha$ such that
$$
\max\{h(\alpha\epsilon),h(x/y)\}\le C_\alpha(1+\log\operatorname{rad} M),
\qquad
\log\max\{|x|,|y|\}\le
  C_\alpha(1+\log\operatorname{rad} M)+\frac{\log M}{d_\epsilon}.
$$
Consequently the 2013 Conjecture 1 holds with, for example, any integer $\kappa_1>C_\alpha(1+1/\log 2)+1/3$. For coprime $x,y$, the second inequality has no $\log M/d_\epsilon$ term.

**Theorem 2.** Let $E$ be any fixed number field, $S$ any finite set of its places containing the archimedean places, and $\mu,\alpha_1,\alpha_2,\alpha_3\in E^\times$. There is an algorithm that returns exactly one representative of every class of solutions
$$
 (x-\alpha_1\epsilon_1 y)(x-\alpha_2\epsilon_2 y)
 (x-\alpha_3\epsilon_3y)z=\mu\epsilon
\tag{TM}
$$
where $x,y,z$ are nonzero $S$-integers, $\epsilon_1,\epsilon_2,\epsilon_3,\epsilon$ are $S$-units and the three $\alpha_i\epsilon_i$ are pairwise distinct. The equivalence relation is
$$
 (x,y,z,\epsilon_i,\epsilon)\longmapsto
 (\eta_1x,\eta_1\eta_3^{-1}y,\eta_2z,\eta_3\epsilon_i,
  \eta_1^3\eta_2\epsilon),\qquad \eta_j\in\mathcal O_{E,S}^{\times}.
$$
Thus the finiteness theorem of [Levesque–Waldschmidt 2012, Theorem 3.1, p. 120](https://www.impan.pl/shop/en/publication/transaction/download/product/82266#page=4) becomes effective. Theorem 2 is not needed for Theorem 1.

Both use the result stated as Theorem A in [OpenAI, *Vojta's conjecture and strong Bombieri–Lang*, pinned source 0a7d702ba75db81ba09de7600adeefcd637588c1, lines 212–271](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L212-L271). Here it is applied only to rational points over a supplied fixed number field; this note does not prove that input theorem.

## 2. The fixed-field weak higher-abc bound

For $z=(z_1,\ldots,z_s)\in(E^\times)^s$ with $\sum z_i=0$, call it minimal if no nonempty proper subsum is zero. Set
$$
 R_E(z)=\frac{1}{[E:\mathbb Q]}
  \sum_{\substack{\mathfrak p\\\text{not all }v_{\mathfrak p}(z_i)\text{ equal}}}
  \log N\mathfrak p.
$$

**Lemma 3.** For fixed $E,s\ge2$, there is an effectively computable integer $B_{E,s}\ge1$ such that every minimal sum satisfies $h([z])\le B_{E,s}(1+R_E(z))$.

**Proof.** This is the fixed-field effective form of the dimension recursion in [Ganz, version 1, Lemma 13.4 and Proposition 13.5, printed pp. 75–77](https://hexagonmath.org/pdf/2612.01836v1#page=79). The proof is recorded to make the effectivity input explicit. In the hyperplane $H:\sum Z_i=0$ put $D=\bigcup_i\{Z_i=0\}\cap H$, and let $U\subset H\setminus D$ also omit the proper vanishing-subsums. We work by induction on the dimensions of closed subvarieties $Y\subset H$. In dimension zero the $E$-points are computed by factoring and elimination and their heights are bounded. On an integral but not geometrically integral $Y$, every $E$-point lies in the Galois-invariant union of pairwise intersections of the distinct geometric components, all of smaller dimension; compute that closed union and descend it. Discard any component disjoint from $U$.

Otherwise $Y$ can be taken geometrically integral of positive dimension. Choose a projective resolution $f:W\to Y$ with $\Delta=(f^{-1}D)_{\mathrm{red}}$ simple normal crossings. This is effective in characteristic zero; work only over the open where $f$ is an isomorphism and induct on its complement. By Ganz's geometric Lemma 13.4, $L=K_W+\Delta$ is big: the logarithmic Gauss map of $Y$ in the projective coordinate torus is generically finite. In Ganz's proof, a positive-dimensional generic fiber would yield a fixed nonzero integral logarithmic tangent vector (take residues on a curve in the fiber and use countability). Applying the powers of the resulting diagonal derivation to the hyperplane equation forces the terms in each of its distinct weight classes to sum to zero, against $Y\cap U\ne\varnothing$. The logarithmic differential wedges have only the prescribed poles and give the Plücker map, proving bigness. **No exceptional divisor over the interior is added to $\Delta$.**

Let $H_0=f^*\mathcal O_Y(1)$ with the pullback coordinate tuple, so $h_{H_0}(P)=h(f(P))$. Search for $j$ with a nonzero section of $jL-H_0$, which terminates by bigness. Then $A=2jL-H_0$ is big, as it is the sum of a big bundle and an effective one. Present $L=B-C$ as a difference of globally generated bundles, and present $A=2jB-(2jC+H_0)$ by product tuples of the same generating sections. Heights add exactly on product tuples, by taking the coordinate maximum at each place. Thus $h_A=2jh_L-h_{H_0}$, as in Goel's [Segre cancellation, Lemma 2.3](https://hexagonmath.org/pdf/2612.01634v1#page=7).

For the contact model take the closure of the projective graph of $W\to H$ over $\mathcal O_E$ and the schematic inverse image of the coordinate boundary as the closed subscheme. Its generic support is $\Delta$. By base projection every counted contact upstairs gives a contact in $D$ downstairs; the latter occurs exactly where the locally primitive projective coordinates have some zero reduction, i.e., where their original valuations are not all equal. This works also at bad reduction places that are not omitted; any finite model exclusions only decrease the count. Apply pinned Theorem A over $E$ with $r=1$, this model, $A$, and $\varepsilon=1/(2j)$. For $E$-points outside its computable exceptional set $Z$ the exact cancellation gives
$$
 h(f(P))= h_{H_0}(P)\le 2j\bigl(d(E)+R_E(f(P))+C\bigr),\qquad
 d(E)=\frac{\log|\mathrm{Disc}(E)|}{[E:\mathbb Q]}.
$$
Since the input field is $E$, the point field is exactly $E$ in this application, whether or not the original tuple descends to a smaller number field. The image of $Z$ is proper in $Y$ by properness and the dimension bound; append the complement of the good isomorphism locus. Decompose this effectively, and invoke induction. Taking maxima over the finite branching tree yields the required integer. $\square$

Alternatively, this exact fixed-field lemma already follows from [Goel, *Norm Form and Decomposable Form Equations Are Effectively Solvable*, Hexagon 2612.01090v1, Theorem 3.2, Eq. (3.1), p. 8](https://hexagonmath.org/pdf/2612.01090v1#page=8), using the announced effective Subspace Theorem rather than Theorem A. Divide the sum by $-z_s$ and include precisely the finite places counted in $R_E$. The resulting minimal solution of an $S$-unit equation has projective height exactly $h([z])=h([1:-z_1/z_s:\dots:-z_{s-1}/z_s])$. Goel's prime-norm sum is unnormalized, so is $[E:\mathbb Q] R_E$, and his discriminant is a fixed constant. The case $s=2$ is a single projective point. This already provides the requisite numerical form; the proof above is the alternative route through the pinned truncated Vojta inequality.

## 3. The six-product estimate and all zero-subsums

**Lemma 4.** Suppose three pairwise distinct $u_i\in E^\times$, $x,y\in E^\times$, and three nonzero $\beta_i=x-u_iy$ are given, and that all $u_i,\beta_i$ are local units outside a finite set $\mathcal P$ of finite places. Write
$$
 H=B_E\left(1+\frac{1}{[E:\mathbb Q]}\sum_{\mathfrak p\in\mathcal P}\log N\mathfrak p\right),
 \qquad B_E=\max_{2\le s\le6}B_{E,s}.
$$
Then all ratios $u_i/u_j,\beta_i/\beta_j$ have height at most $8H$, and $h(u_i y/x)\le24H+2\log2$.

**Proof.** Put $T_{ij}=u_i\beta_j$ for $i\ne j$. Use orientation $s_{12}=s_{23}=s_{31}=1$, $s_{13}=s_{21}=s_{32}=-1$. We simultaneously have the additive and multiplicative identities
$$
 \sum s_{ij}T_{ij}=0,\qquad
 \prod T_{ij}^{s_{ij}}=1.
$$
The first is the determinant relation already used in [Levesque–Waldschmidt 2012, (6.2), printed p. 130](https://www.impan.pl/shop/en/publication/transaction/download/product/82266#page=14): $u_i\beta_j-u_j\beta_i=x(u_i-u_j)$ and the cyclic differences telescope. The second follows as each of $u_1,u_2,u_3,\beta_1,\beta_2,\beta_3$ occurs once in each oriented product.

An opposite-orientation pair cannot have equal $T$'s: the pairs either share a first index, share a second index, or are reciprocal. Equality is excluded by the distinct $\beta$'s, the distinct $u$'s, or $x(u_i-u_j)\ne0$, respectively. Partition the signed sum into minimal vanishing blocks. Singletons are absent. A size-two block uses the same orientation twice, so a split as $2+2+2$ would require even orientation counts, whereas both counts are three. The possibilities are exactly a single block, $2+4$, or $3+3$.

Inside each block Lemma 3 bounds $h(T/T')$ by $H$; dividing by one coordinate cannot increase projective height. If there are two blocks $A_1,A_2$, let $t_j$ be a representative and $e_j$ the sum of orientations on $A_j$. Then $e_2=-e_1\ne0$: a triple has odd orientation imbalance, and a pair has imbalance $\pm2$. The multiplicative identity gives
$$
 (t_1/t_2)^{e_1}
     =\prod_{j=1}^2\prod_{T\in A_j}(T/t_j)^{-s_T}.
$$
Thus $h(t_1/t_2)\le6H$, and every ratio among all six $T$'s is bounded by $8H$. Ratios $u_i/u_j$ and $\beta_i/\beta_j$ are obtained with a common unused second or first index, respectively. Finally, for $i\ne j$ write $a=u_j/u_i$ and $b=\beta_j/\beta_i$. Then $b\ne1$ and $b\ne a$, since $xy\ne0$, and
$$
 \frac{u_i y}{x}=\frac{b-1}{b-a}.
$$
The usual height inequalities give $h(u_i y/x)\le2h(b)+h(a)+2\log2$, as asserted. $\square$

## 4. Proof of Theorem 1

Put $u=\alpha\epsilon$ and use the normal closure $E$ of $K$. Take all $d=d_\epsilon$ distinct conjugates $u_i$ in $E$, and $\beta_i=x-u_i y$. Their values are nonzero because $\deg(u)\ge3$ and $y\ne0$. The $u_i$ are units outside the primes over some finite set $P_\alpha$ of rational primes, computable from the conjugates of $\alpha$; $\epsilon$ and its conjugates are integral units. In particular, choose $D_0\in\mathbb Z_{>0}$ with $D_0\alpha$ integral and include its prime divisors. If $P\in\mathbb Z[T]$ is the monic minimal polynomial of $D_0u$, then $P(D_0T)=(D_0^d/a_\epsilon)F_\epsilon(T,1)$. Primitivity gives $a_\epsilon\mid D_0^d$, so no leading-coefficient prime with moving support is hidden here. At every prime $\mathfrak p$ outside this fixed set, the $\beta_i$ are integral. If one is not a unit, their product has positive valuation. Since
$$
 a_\epsilon\prod_i\beta_i=F_\epsilon(x,y),\qquad a_\epsilon\in\mathbb Z_{>0},
$$
the underlying rational prime then divides $M=|F_\epsilon(x,y)|$. At every rational prime $p$, the normalized sum over places above $p$ is at most $\log p$, by $\sum_{\mathfrak p\mid p}e_{\mathfrak p}f_{\mathfrak p}=[E:\mathbb Q]$. Apply Lemma 4 to any three conjugates including $u$. For $t=x/y$, it gives
$$
 h(u/t)\le C'_\alpha(1+\log\operatorname{rad} M)
$$
with computable $C'_\alpha$.

Take the norm over $K$, even if $\mathbb Q(u)$ is smaller. With $D=[K:\mathbb Q]$ we have
$$
 N_{K/\mathbb Q}(u/t)=N_{K/\mathbb Q}(\alpha)\,N_{K/\mathbb Q}(\epsilon)\,t^{-D},
 \qquad N_{K/\mathbb Q}(\epsilon)\in\{1,-1\}.
$$
Therefore $h(t)\le h(u/t)+h(\alpha)$, using the triangle bound on the height of a norm divided by $D$. The inequality $h(u)\le h(u/t)+h(t)$ bounds the other height. Now put $g=\gcd(|x|,|y|)$, $x=gx_0,y=gy_0$ with primitive coordinates. Homogeneity and the nonzero integer $F_\epsilon(x_0,y_0)$ give $g^d\le M$. Since $h(t)=\log\max\{|x_0|,|y_0|\}$, this proves the two estimates. Substituting $M\le m$, $d\ge3$, $m\ge2$ gives exactly the original uniform exponent. $\square$

## 5. Proof of Theorem 2

Put $u_i=\alpha_i\epsilon_i$ and $\beta_i=x-u_i y$. Enlarge the set of finite primes in $S$ by the supports of $\mu,\alpha_1,\alpha_2,\alpha_3$, separately (do not cancel their valuations). Outside this computable set all $u_i$ are units, each $\beta_i$ and $z$ are integral, and the right side of (TM) is a unit. Hence each $\beta_i$ is a unit there as well. Lemma 4 gives effective height bounds for the ratios $u_i/u_j$ and $w_i=u_i y/x$.

Normalize to $\epsilon_1=1$ using $\eta_3=\epsilon_1^{-1}$, $\eta_1=\eta_2=1$, so $q=y/x=w_1/\alpha_1$ and $\epsilon_i=(u_i/u_1)(\alpha_1/\alpha_i)$ in this normalization. Here $q,\epsilon_2,\epsilon_3$ have explicit computable height bounds depending only on the input. Enumerate their possible values in $E$ by effective bounded-height enumeration (e.g., enumerate primitive integral minimal polynomials with coefficients bounded by the Mahler-measure bound, then factor over $E$). Check that each $\epsilon_i$ is an $S$-unit, all normalized $u_i$ are pairwise distinct, $q\ne0$, and no $1-u_iq$ vanishes.

For a resulting tuple let $B=\mu/\prod_i(1-u_iq)\in E^\times$. The remaining relation is $x^3z=B\epsilon$, with $y=qx$. Its possible ideals in the Dedekind domain $\mathcal O_{E,S}$ are exactly the pairs specified by integers $a_{\mathfrak p}=v_{\mathfrak p}(x)$, $b_{\mathfrak p}=v_{\mathfrak p}(z)$ such that
$$
 a_{\mathfrak p},b_{\mathfrak p}\ge0,\quad
 3a_{\mathfrak p}+b_{\mathfrak p}=v_{\mathfrak p}(B),\quad
 a_{\mathfrak p}+v_{\mathfrak p}(q)\ge0\quad(\mathfrak p\notin S).
$$
Only primes in the supports of $B,q$ need checking, and each row has a finite list. Retain precisely the pairs of principal ideals in $\mathcal O_{E,S}$ and produce a generator $x,z$ for each. This step is effective in a fixed number field by computing the ordinary class group, checking whether each ideal class lies in the subgroup generated by the primes inverted in $S$, and using ideal arithmetic and a principal-ideal generator algorithm. Then set $y=qx,\epsilon=x^3z/B$, checking by construction an $S$-unit. In normalized coordinates the remaining equivalence iff $q,\epsilon_2,\epsilon_3$ and the ideals of $x,z$ coincide: generators differ exactly by the $S$-units $\eta_1,\eta_2$. Distinct retained data give distinct classes, so the algorithm is exact. $\square$

**Optional closely related rational corollary.** In the setting of [Levesque–Waldschmidt 2012, Corollary 3.6, printed p. 122](https://www.impan.pl/shop/en/publication/transaction/download/product/82266#page=6), fix the nonzero leading coefficient $a_0$ of the original form, a nonzero integer $k$, and a finite set of rational primes $p_1,\ldots,p_t$. For $x,y\in\mathbb Z$ with $xy\ne0$, nonnegative integer $e_i$, and a unit $\epsilon$ outside the places above those primes with $[\mathbb Q(\alpha\epsilon):\mathbb Q]\ge3$, consider
$
a_0 N_{K/\mathbb Q}(x-\alpha\epsilon y)=k p_1^{e_1}\cdots p_t^{e_t},
\qquad \gcd(xy,p_1\cdots p_t)=1.
$
All these solutions are effectively enumerable. Indeed outside the fixed support of $\alpha,a_0,k$ and the $p_i$'s the conjugate factors are all units. Lemma 4 bounds $h(u/t)$ with $t=x/y$. The rational number $N_{K/\mathbb Q}((u/t)/\alpha)=N_{K/\mathbb Q}(\epsilon)t^{-[K:\mathbb Q]}$ has $t^{-[K:\mathbb Q]}$, up to sign, as its part supported outside $\{p_i\}$, because $t$ is a unit at every $p_i$. Deleting primes from the numerator or denominator of a reduced rational cannot increase its height. This bounds $h(t)$ and then $h(u)$ and $h(\epsilon)$. To bound the common integer gcd $g$, note $g$ is prime to the $p_i$. At a prime $\ell\nmid\prod p_i$, $v_\ell(u_j)\ge -v_\ell(D_0)$ (in rational-prime normalized valuations) for an integer $D_0$ with $D_0\alpha$ integral, so $v_\ell(N_{K/\mathbb Q}(x_0-u y_0))\ge-[K:\mathbb Q]v_\ell(D_0)$ for integral primitive $(x_0,y_0)$. The defining equation then gives $g^{[K:\mathbb Q]}\mid |k|D_0^{[K:\mathbb Q]}$. After the finite enumeration, exact norm and factorization determine the exponents $e_i$. This corollary also works when the fixed-leading-coefficient twisted form is regarded as an $S$-integer form rather than presupposing it integral at the inverted primes.

## Related work and exact role of the new input

- Claude Levesque and Michel Waldschmidt, *Familles d'équations de Thue–Mahler n'ayant que des solutions triviales*, Acta Arith. **155** (2012), 117–138, [DOI 10.4064/aa155-2-1](https://doi.org/10.4064/aa155-2-1). Theorem 3.1, Corollary 3.6 and §6.2 are exact predecessors. They derive the same six signed terms in (6.2), analyze all zero-subsum patterns, and bound the number of solution classes by the Subspace Theorem. Neither the six-term relation nor qualitative finiteness are claims of this note. The developments here are effective radical-height control, the multiplicative identity merging two minimal blocks directly, and the explicit recovery and enumeration.
- Claude Levesque and Michel Waldschmidt, *Solving effectively some families of Thue Diophantine equations*, Mosc. J. Comb. Number Theory **3**, nos. 3–4 (2013), 118–144, [arXiv:1312.7205](https://arxiv.org/abs/1312.7205); [exact original theorem and Conjecture 1](https://webusers.imj-prg.fr/~michel.waldschmidt/articles/pdf/ThueFamiliesMJCNT.pdf#page=1). Theorem 1 imposes conditions on moduli of conjugates of the twists. Their [2016 almost totally imaginary result](https://arxiv.org/abs/1505.06653) treats the at-most-one-real-embedding case, and the [2017 rank-one result](https://arxiv.org/abs/1701.01230) considers powers of a prescribed unit. These are effective partial results of a distinct method.
- Tobias Hilgart and Volker Ziegler, *Twisted Thue equations with multiple exponents in fixed number fields*, J. Théor. Nombres Bordeaux **36** (2024), 621–635, [DOI 10.5802/jtnb.1290, Theorem 1.1](https://www.numdam.org/item/10.5802/jtnb.1290.pdf#page=3): norm 1, a rank condition on all choices of embeddings, and at most $d-2$ independent twisting parameters. This does not apply to the full unit group in a totally real field, or to arbitrary $M$.
- Levesque–Waldschmidt's [2015 Conjecture 1.1](https://doi.org/10.5802/jtnb.913) on *simplest cubic fields* varies the underlying field and is different. [Hilgart–Ziegler II (2025), DOI 10.1007/s10998-025-00625-5](https://doi.org/10.1007/s10998-025-00625-5) treats restricted double exponents; [Hilgart–Premstaller–Ziegler, arXiv:2608.20995](https://arxiv.org/abs/2608.20995) classifies the once-twisted norm-one family; [Junyu Lu, arXiv:2611.20024v2](https://arxiv.org/abs/2611.20024v2) gives a counterexample to the literal varying-field statement without primitivity, and proves bounds for double twists under a spacing condition on the primitive pair or a conjugation-stable order. The fixed-field constants above do not supply the absolute uniformity in that varying-field conjecture.
- David Ganz, *Stable maps of every degree and entire curves on a smooth hypersurface*, [Hexagon 2612.01836v1](https://hexagonmath.org/pdf/2612.01836v1#page=79), provides the geometric lemma and qualitative higher-abc recursion. Goel's [arbitrary-arity effective height bound, Theorem 3.2](https://hexagonmath.org/pdf/2612.01090v1#page=8) from the announced effective Subspace Theorem already supplies the bound abstractly. Goel's [all-arity enumeration, Theorem 4(b)](https://hexagonmath.org/pdf/2612.01979v1#page=7) likewise gives an alternate input for the 2012 class algorithm, but mere enumeration for each fixed $S$ does not give a linear dependence on the moving prime support in the 2013 conjecture. The effective inequality with a computable exceptional variety and constant used in our main argument is pinned OpenAI Theorem A; the note does not prove that input.

**AI Usage.** OpenAI Dot (GPT-6.3 Astra, Max reasoning) developed and drafted this reduction and checked the stated primary-source scopes.

**AI Reviewers.** OpenAI Dot (GPT-6.3 Astra, Max reasoning) independently checked the proof, the hypotheses of its arithmetic input, and the Thue–Mahler class enumeration.
