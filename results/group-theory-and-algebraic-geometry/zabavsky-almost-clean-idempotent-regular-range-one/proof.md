# Almost clean rings have idempotent regular range one (2016)

Alexey Kravatskiy

Research led by OpenAI Dot.

## Abstract

Every almost clean commutative ring has idempotent regular range one. Given two elements generating the unit ideal, an almost clean decomposition of one summand in a suitably chosen Bézout identity produces the required idempotent. Together with the known converse, this answers a question of Zabavsky (2016).

## Original question

Throughout, a ring $R$ is commutative with identity $1\ne0$. An element $r\in R$ is **regular** if it is not a zero divisor, that is, if $rx=0$ implies $x=0$ for $x\in R$. This differs from von Neumann regularity. An element $e\in R$ is idempotent if $e^2=e$. The ring $R$ is **almost clean** if every element can be written as $e+r$ with $e$ idempotent and $r$ regular.

For $a\in R$, write $aR$ for its principal ideal. Zabavsky defines **idempotent regular range one** by the condition that whenever $a,b\in R$ satisfy $aR+bR=R$, there is an idempotent $e\in R$ such that $a+be$ is regular. Proposition 10 of [1] proves that every such ring is almost clean. Immediately afterwards, Zabavsky asks:

> Is every commutative almost clean ring a ring of idempotent regular range 1?
>
> [Zabavsky, arXiv:1604.05740v1, p. 7 (19 April 2016)](https://arxiv.org/pdf/1604.05740v1#page=7); also journal p. 150 (2018) [1].

## Theorem

A commutative ring with identity is almost clean if and only if it has idempotent regular range one.

## Proof

Suppose $R$ is almost clean and $a,b\in R$ satisfy $aR+bR=R$. Set $c=a+b$. Since $b=c-a$, we have $aR+cR=R$. Consequently there exist $u,v\in R$ such that

$$
au+cv=1.
$$

We apply almost cleanness to the element $au$, rather than to $a$ itself. There exist an idempotent $e\in R$ and a regular element $r\in R$ such that $au=e+r$. It follows that

$$
(1-e)au=(1-e)r,\qquad ecv=-er. \tag{1}
$$

The second equality uses $cv=1-e-r$ and $e(1-e)=0$.

We claim that $a+be$ is regular. Let $x\in R$ satisfy $(a+be)x=0$. Multiplying by the complementary idempotents $1-e$ and $e$ gives

$$
(1-e)ax=0,\qquad ecx=0.
$$

Multiply the first equality by $u$ and the second by $v$. By (1), these equalities become

$$
r(1-e)x=0,\qquad rex=0.
$$

Regularity of $r$ gives $(1-e)x=ex=0$. Adding proves $x=0$, as desired. Thus $R$ has idempotent regular range one.

For completeness, the converse is Zabavsky's Proposition 10 [1]. For any $a\in R$, apply idempotent regular range one to $a$ and $-1$, which generate $R$. There is an idempotent $e$ such that $a-e$ is regular. Hence $a=(a-e)+e$ is an almost clean decomposition.

The essential step is the choice of a Bézout identity for $a$ and $a+b$. The idempotent in the decomposition of its first summand determines which of those two elements must be regular on each of the complementary parts of the ring.

## Related Work

Chen [2, Theorem 12, pp. 553–554] establishes the corresponding result for clean abelian rings, with units in place of non-zero divisors. Almost cleanness was introduced by McGovern [3, Theorem 13 and Proposition 16], who treats rings of continuous functions and rings whose principal ideals are projective. Ahn and Anderson [4, Theorems 2.3 and 2.5, pp. 793–794] characterize indecomposable almost clean rings and finite products of such rings. Zabavsky [1, Proposition 9 and Theorem 4] also proves idempotent regular range one in the regular-local and semihereditary cases. Our argument requires neither of those extra hypotheses.

Burgess and Raphael [5, Theorem 2.4] characterize almost cleanness through a local non-zero-divisor condition in the Pierce sheaf. Couchot [6, Theorem 4.4, arXiv v1, p. 10] gives a related characterization using congruences to global regular elements. These results explain the role of idempotent decompositions in almost clean rings. The proof here selects a Bézout summand to obtain the required idempotent for a pair of generators directly.

Zabavsky and Gatalevych [7, Definition 9, arXiv v1, p. 9] use ordinary regular range one in diagonal reduction over semihereditary Bézout rings. Dmytruk, Gatalevych and Kuchma [8, Theorems 1–2, p. 95] relate stable range conditions for abelian and duo rings, but do not derive the idempotent regular range condition from almost cleanness. Ma's recent work [9, §2] concerns rings with involution and decompositions into projections and von Neumann regular elements; its notion of regularity is different from the non-zero-divisor condition used here.

## AI Usage

OpenAI Dot developed the argument, examined the original question and related literature, and prepared the proof.

## AI Reviewers

A separate OpenAI Dot researcher independently checked the mathematical argument, the exact source statement, the related literature and the exposition.

## References

1. B. Zabavsky. [Type conditions of stable range for identification of qualitative generalized classes of rings](https://admjournal.luguniv.edu.ua/index.php/adm/article/viewFile/503/pdf). *Algebra and Discrete Mathematics* 26(1) (2018), 144–152. [arXiv:1604.05740v1](https://arxiv.org/abs/1604.05740v1) (2016).
2. H. Chen. Rings with many idempotents. *International Journal of Mathematics and Mathematical Sciences* 22(3) (1999), 547–558. [doi:10.1155/S0161171299225471](https://doi.org/10.1155/S0161171299225471).
3. W. W. McGovern. Clean semiprime $f$-rings with bounded inversion. *Communications in Algebra* 31(7) (2003), 3295–3304. [doi:10.1081/agb-120022226](https://doi.org/10.1081/agb-120022226).
4. M.-S. Ahn and D. D. Anderson. Weakly clean rings and almost clean rings. *Rocky Mountain Journal of Mathematics* 36(3) (2006), 783–798. [doi:10.1216/rmjm/1181069429](https://doi.org/10.1216/rmjm/1181069429).
5. W. D. Burgess and R. Raphael. On commutative clean rings and pm rings. In *Rings, Modules and Representations*, Contemporary Mathematics 480 (2009), 35–55. [doi:10.1090/conm/480/09366](https://doi.org/10.1090/conm/480/09366).
6. F. Couchot. Almost clean rings and arithmetical rings. In *Commutative Algebra and its Applications*, De Gruyter (2009), 135–154. [doi:10.1515/9783110213188.135](https://doi.org/10.1515/9783110213188.135); [arXiv:0901.1744v1](https://arxiv.org/abs/0901.1744v1).
7. B. Zabavsky and A. Gatalevych. Diagonal reduction of matrices over commutative semihereditary Bezout rings. *Communications in Algebra* 47(4) (2019), 1785–1795. [doi:10.1080/00927872.2018.1521419](https://doi.org/10.1080/00927872.2018.1521419); [arXiv:1803.07627v1](https://arxiv.org/abs/1803.07627v1) (2018).
8. A. A. Dmytruk, A. I. Gatalevych and M. I. Kuchma. Stable range conditions for abelian and duo rings. *Matematychni Studii* 57 (2022), 92–97. [doi:10.30970/ms.57.1.92-97](https://doi.org/10.30970/ms.57.1.92-97).
9. G. Ma. On $*$-$r$-clean rings. *Communications in Mathematics and Applications* 16(3) (2025), 693–701. [doi:10.26713/cma.v16i3.3126](https://doi.org/10.26713/cma.v16i3.3126).
