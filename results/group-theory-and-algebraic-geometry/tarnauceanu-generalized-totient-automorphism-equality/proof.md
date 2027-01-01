# Noncyclic groups with generalized totient equal to automorphism order (2013)

Alexey Kravatskiy. Research led by OpenAI Dot.

First published 29 December 2026; revised 1 January 2027.

## Abstract

We answer Tărnăuceanu's 2013 question whether the generalized totient of a finite group equals its automorphism order only for cyclic groups. For the direct product $C_m\times H$, where $H$ is perfect and complete with exponent $E$ dividing $m$, equality holds precisely when every prime dividing $E$ has a strictly higher valuation in $m$ than in $E$. Applying this criterion to the previously studied Bray–Wilson family with $H=M_{11}$ gives infinitely many noncyclic equality groups.

For a finite group $G$, write $o(g)$ for the order of $g$ and $\exp(G)$ for the least common multiple of its element orders. Tărnăuceanu [5] defined the generalized totient

$$
\Phi(G)=|\{g\in G:o(g)=\exp(G)\}|.
$$

If $G$ is cyclic of order $m$, this is the usual Euler totient $\varphi(m)$, which also equals $|\operatorname{Aut}(G)|$. The author proved that among finite abelian groups equality holds only for cyclic groups [5, Theorem 3.3] and asked whether this remains true for all finite groups.

> “Are the finite cyclic groups the unique groups $G$ satisfying $\varphi(G)=|\operatorname{Aut}(G)|$?”
>
> Tărnăuceanu, [p. 12 and Problem 5.1, p. 17 (2013)](https://arxiv.org/pdf/1312.1428v1#page=12), published version pp. 1550087-9, 1550087-12 (2015) [5].

Bray and Wilson [2, Part (b), p. 382] constructed $C_m\times M_{11}$ for $330\mid m$, with automorphism group $\operatorname{Aut}(C_m)\times M_{11}$. Their equality concerns the ordinary totient of the group order, not $\Phi$. Tărnăuceanu [5, Example 3.2] took $m=\exp(M_{11})$ and disproved the inequality in his stronger Conjecture 3.4: some pairs of full exponent order have a nongenerating cyclic coordinate. We remove exactly those extra pairs by raising the relevant prime powers in the cyclic factor.

A group is perfect if it equals its commutator subgroup, and complete if its center is trivial and every automorphism is inner. Let $v_p(a)$ denote the exponent of $p$ in the positive integer $a$.

**Theorem 1**. *Let $H$ be a finite perfect complete group, put $E=\exp(H)$, and let $m\ge1$ be a multiple of $E$. Then

$$
\Phi(C_m\times H)=|\operatorname{Aut}(C_m\times H)|
\quad\Longleftrightarrow\quad
v_p(E)<v_p(m)\quad\text{for every prime }p\mid E.
\tag{1}
$$

If the condition fails, $\Phi(C_m\times H)>|\operatorname{Aut}(C_m\times H)|$.*

*Proof.* Put $G=C_m\times H$. Since $H$ is centerless and perfect, respectively,

$$
Z(G)=C_m\times\{1\},\qquad [G,G]=\{1\}\times H.
$$

Both subgroups are characteristic, and they are complementary direct factors. Every automorphism of $G$ restricts to an automorphism of each factor: the inverse also preserves each factor, so the restrictions are bijective, and the homomorphism property implies that the two restrictions determine the automorphism on every pair. Conversely a pair of automorphisms of the factors induces an automorphism of $G$. This gives a bijection

$$
\operatorname{Aut}(G)\simeq\operatorname{Aut}(C_m)\times\operatorname{Aut}(H).
$$

The conjugation homomorphism $H\to\operatorname{Aut}(H)$ has kernel $Z(H)=1$ and is onto by completeness. As a result,

$$
|\operatorname{Aut}(G)|=\varphi(m)|H|.                    \tag{2}
$$

This is a special case of the automorphism formula of Bidwell, Curran and McCaughan [1, Theorem 3.2], cited in Tărnăuceanu's construction.

The exponent of $G$ is $\operatorname{lcm}(m,E)=m$, and

$$
o(c,h)=\operatorname{lcm}\bigl(o(c),o(h)\bigr).
\tag{3}
$$

Every pair with $o(c)=m$, and arbitrary $h\in H$, has order $m$. There are exactly $\varphi(m)|H|$ such pairs, so they already contribute the full count in (2).

If the strict prime-power condition in (1) holds, then for every prime $p\mid m$,

$$
v_p(o(h))<v_p(m).
$$

For $p\mid E$ this follows from $o(h)\mid E$ and the strict condition. For $p\nmid E$, the valuation on the left is zero. Consequently (3) can equal $m$ only if $v_p(o(c))=v_p(m)$ at every prime divisor of $m$. Since $o(c)\mid m$, this forces $o(c)=m$. Thus every element of order $m$ was already counted among the generator-coordinate pairs, proving equality.

Conversely, suppose strictness fails. Since $E\mid m$, there is a prime $p\mid E$ with $v_p(E)=v_p(m)>0$. By the least-common-multiple definition of $E$, some element of $H$ attains this full $p$-valuation; if its order is $p^{v_p(E)}u$ with $p\nmid u$, its $u$-th power $h$ has order exactly $p^{v_p(E)}$. Choose $c\in C_m$ of order $m/p$, which is possible because $m/p\mid m$. This cyclic coordinate is not a generator. But $h$ supplies the full $p$-power of $m$, while $m/p$ contains the full prime powers at every other prime. Hence

$$
\operatorname{lcm}\bigl(m/p,o(h)\bigr)=m.
$$

Equation (3) now gives a pair of order $m$ outside the generator-coordinate set. The inclusion of the generator-coordinate set in the exponent-order set is therefore strict, and (2) yields $\Phi(G)>|\operatorname{Aut}(G)|$. If $E=1$, then $H=1$, the strictness condition is vacuous and the equality is the cyclic case, including $m=1$. This proves (1). ∎

**Corollary 2**. *There are infinitely many nonisomorphic finite noncyclic groups satisfying $\Phi(G)=|\operatorname{Aut}(G)|$. In particular, the groups

$$
G_t=C_{7920^2t}\times M_{11},\qquad t=1,2,\ldots,
$$

have this property.*

*Proof.* For $H,E$ as in Theorem 1, any positive integer $n$ divisible by $E$ and any $t\ge1$, let $m=n^2t$. If $p\mid E$, then

$$
v_p(m)=2v_p(n)+v_p(t)\ge2v_p(E)>v_p(E).
$$

So (1) applies to $C_{n^2t}\times H$. In particular we may take $n=E$ and $t=1$. Whenever $H\ne1$, the product is not cyclic: its quotient $H$ would otherwise be cyclic, hence abelian, and an abelian perfect group is trivial.

For a concrete choice take the Mathieu group $H=M_{11}$. It is a nonabelian simple group of order $7920$ with trivial outer automorphism group; see Syskin [4, pp. 209--211] and the *ATLAS of Finite Groups* [3, p. 18] (see also the [online ATLAS entry](https://brauer.maths.qmul.ac.uk/Atlas/v3/group/M11/)). Nonabelian simplicity implies that the center is trivial and the commutator subgroup is the whole group. Triviality of the outer automorphism group means every automorphism is inner. Thus $M_{11}$ is perfect and complete. Its exponent divides $7920$ by Lagrange's theorem. Consequently the choice $n=7920$ gives the asserted family. Its orders are $7920^3t$, so the groups are noncyclic and mutually nonisomorphic. ∎

Theorem 3.2 in [5] relates equality of $\Phi(G)$ and the ordinary totient of $|G|$ to the number of cyclic subgroups of exponent order. Our calculation gives the exact threshold for equality with automorphism order in the particular perfect complete direct-product family. It does not classify arbitrary equality groups.

## Verification

The [Lean formalization](https://github.com/alexlegeartis/MathNotSlop/tree/bedcb2409af227eda5e9c20930ce507799f0df8f/results/group-theory-and-algebraic-geometry/tarnauceanu-generalized-totient-automorphism-equality/lean) verifies the general criterion under its stated hypotheses, including the actual automorphism bijection and cardinality, the exponent-order element count, both directions of the prime-valuation condition and strict excess on failure, and the general square-multiple family with its noncyclicity for nontrivial $H$. These results require no additional mathematical premises. The explicit $M_{11}$ family and the unconditional existence question use one established input: the existence of a finite nonabelian simple group of order $7920$ with every automorphism inner, as recorded above. The applications of these data, including perfectness, completeness, exponent divisibility and arbitrarily large orders, are checked. All five modules were independently replayed and the twenty-three final axiom reports involve only standard Lean axioms.

There are earlier Lean proofs of classical $M_{11}$ data. The [FiniteSimpleGroups development](https://github.com/KitaKen1/finite-simple-groups-lean/blob/7f09e33a9ceef6b59ce03e34cd4f0558c763e325/FiniteSimpleGroups/Sporadic/M11/Statement.lean) has proofs of the order and simplicity. Axiom Math's CFSG development has proofs of the [order, nonabelian simplicity and centerlessness](https://github.com/AxiomMath/CFSG/blob/a41915e0ff87cecea74bdae2913db9b498a39c90/CFSG/Sporadic/Mathieu/M11.lean) of its explicit $M_{11}$ and of the [automorphism group order $7920$](https://github.com/AxiomMath/CFSG/blob/a41915e0ff87cecea74bdae2913db9b498a39c90/CFSG/GH74/KGroups/M11.lean) for that model. These statements supply the required group data, since the conjugation map is injective and both groups have equal finite order. Their source declarations have been checked, not imported or replayed in this formalization; the classical existence data remain an explicit premise here. These prior results concern the group data, not the generalized-totient criterion.

## AI Usage

OpenAI Dot developed the prime-power criterion and its proof and prepared the matched formalization.

## AI Reviewers

Separate AI reviewers checked the source question, the direct-product argument, the exact prime-power criterion and its application, and independently replayed all five Lean modules. This is not human peer review.

## Revision history

The [previous version](https://github.com/alexlegeartis/MathNotSlop/blob/9b2439ae232bd4d6694611696208f8b759c5c7af/results/group-theory-and-algebraic-geometry/tarnauceanu-generalized-totient-automorphism-equality/note.pdf) used the same argument. The revision clarifies the factor-restriction bijection and strict-count direction, includes the trivial-group case, and states the exact coverage and earlier formalizations of the classical group data.

## References

[1] J. N. S. Bidwell, M. J. Curran, and D. J. McCaughan. Automorphisms of direct products of finite groups. *Archiv der Mathematik*, 86(6):481–489, 2006. [doi:10.1007/s00013-005-1547-z](https://doi.org/10.1007/s00013-005-1547-z).

[2] John N. Bray and Robert A. Wilson. On the orders of automorphism groups of finite groups. *Bulletin of the London Mathematical Society*, 37(3):381–385, 2005. [doi:10.1112/S002460930400400X](https://doi.org/10.1112/S002460930400400X).

[3] John H. Conway, Robert T. Curtis, Simon P. Norton, Richard A. Parker, and Robert A. Wilson. [*ATLAS of Finite Groups: Maximal Subgroups and Ordinary Characters for Simple Groups*](https://gaetan.chenevier.perso.math.cnrs.fr/ALG1/ATLAS.pdf). Clarendon Press, Oxford, 1985.

[4] S. A. Syskin. Abstract properties of the simple sporadic groups. *Russian Mathematical Surveys*, 35(5):209–246, 1980. [doi:10.1070/RM1980v035n05ABEH001930](https://doi.org/10.1070/RM1980v035n05ABEH001930).

[5] Marius Tărnăuceanu. A generalization of the Euler's totient function. *Asian-European Journal of Mathematics*, 8(4):1550087, 2015. [doi:10.1142/S1793557115500874](https://doi.org/10.1142/S1793557115500874), [arXiv:1312.1428v1](https://arxiv.org/abs/1312.1428v1).
