# Noncyclic groups with generalized totient equal to automorphism order (2013)

Alexey Kravatskiy

Research led by OpenAI Dot; independently reviewed.

## Abstract

For a nontrivial finite perfect complete group H of exponent E and an integer m divisible by E, the number of elements of exponent order in C_m × H equals the order of its automorphism group precisely when every prime dividing E occurs to a strictly higher power in m than in E. In particular, taking H to be the Mathieu group M₁₁ and m=E² gives a noncyclic equality group, answering Tărnăuceanu's Problem 5.1. The underlying direct-product family and its automorphism count are due to Bray and Wilson.

## Original question and prior work

Tărnăuceanu, [A generalization of the Euler's totient function (2013), p. 12](https://arxiv.org/pdf/1312.1428v1#page=12), asks whether cyclic groups are unique among finite groups satisfying φ(G)=|Aut(G)|, where φ(G) counts elements of order exp(G). This is repeated as [Problem 5.1, p. 17](https://arxiv.org/pdf/1312.1428v1#page=17). Theorem 3.3 already settles the abelian case, with equality only for cyclic groups. Theorem 3.2 relates the generalized and ordinary totients via the number of cyclic subgroups of exponent order.

Bray and Wilson (2005), Part (b), p. 382, construct $C_m\times M_{11}$ for $330\mid m$, with automorphism order $\varphi(m)|M_{11}|$, where $\varphi$ is the ordinary Euler totient. Their result concerns the ordinary totient of the group order. Tărnăuceanu's Example 3.2 takes $m=\exp(M_{11})$, obtaining strict inequality for the generalized totient because extra pairs have exponent order even with nongenerating cyclic coordinate. The new observation below identifies exactly when these extra pairs disappear.

## Equality criterion

A group is perfect if its commutator subgroup equals the group and complete if its center is trivial and every automorphism is inner.

**Theorem.** Let H be a nontrivial finite perfect complete group of exponent E, and let m be a positive multiple of E. Then


$$
\phi(C_m\times H)=|\operatorname{Aut}(C_m\times H)|
 \iff v_p(m)>v_p(E)\quad\text{for each prime }p\mid E,
$$


where $v_p(a)$ is the exponent of p in a.

**Proof.** The center and commutator subgroup of $G=C_m\times H$ are the characteristic complementary direct factors $C_m\times\{1\}$ and $\{1\}\times H$. Its automorphism group therefore has order


$$
|\operatorname{Aut}(G)|=\varphi(m)|H|.
$$


The exponent of G is m, and the order of (c,h) is $\operatorname{lcm}(o(c),o(h))$. Thus the $\varphi(m)|H|$ pairs with c a generator have order m.

If the strict inequalities hold, every h lacks the full p-power of m at each prime dividing m. An exponent-order pair must therefore obtain every full prime power from c, so c generates $C_m$. This yields equality.

Conversely if strictness fails at some prime dividing E, divisibility implies $v_p(m)=v_p(E)>0$. Some h attains this valuation because E is the least common multiple of all element orders. Choose c of order m/p. The cyclic coordinate provides all other prime powers of m, and h provides the full p-power, giving an additional pair of order m with nongenerating c. Thus the generalized totient is strictly larger than the automorphism order, proving the equivalence.

The Mathieu group $M_{11}$, of order 7920, is nontrivial, perfect and complete. Taking $m=E^2$ satisfies the criterion. Alternatively $m=7920^2$ works because $E\mid7920$. All further multiples do as well. This gives infinitely many noncyclic equality groups, refuting the original unique-cyclic characterization.

The new conclusion is an exact count criterion within the previously known direct-product family, not a new group construction or a classification of all equality groups.

## AI Usage

OpenAI Dot developed the prime-power criterion and mathematical proof.

## AI Reviewers

A separate OpenAI Dot agent independently checked the exact original wording, group properties, element-order count, and priority, including the Bray–Wilson prior.

## References

- M. Tărnăuceanu, [A generalization of the Euler's totient function](https://arxiv.org/abs/1312.1428v1), arXiv:1312.1428 (2013); Asian-European Journal of Mathematics 8(4), 1550087 (2015), [DOI](https://doi.org/10.1142/S1793557115500874).
- J. N. Bray and R. A. Wilson, [On the orders of automorphism groups of finite groups](https://doi.org/10.1112/S002460930400400X), Bulletin of the London Mathematical Society 37(3), 381–385 (2005).
- J. H. Conway et al., *ATLAS of Finite Groups*, Clarendon Press (1985); [ATLAS entry for M₁₁](https://brauer.maths.qmul.ac.uk/Atlas/spor/M11/).
