# Nonisotopic Coset Blocks in a Commutative Moufang Loop

**Alexey Kravatskiy · 15 December 2026 · [OpenSmallProblems](https://opensmallproblems.github.io/)**

## Abstract

Pula asked whether the multiplication table of a normal subloop $H$ of a Moufang loop is isotopic to every block indexed by two cosets of $H$. The answer is negative even when one coset is $H$ itself. In the classical Zassenhaus loop of order $81$, the three diagonal blocks for a subgroup of index three are tables of an elementary abelian group, whereas the six off-diagonal blocks are tables of a nonabelian group.

## The question

Two Latin squares are *isotopic* if one can be obtained from the other by independently relabeling rows, columns and symbols. In Problem 1 of his 2008 ADAM talk, Pula [1, slides 2 and 7] asked whether, given a normal subloop $H$ of a Moufang loop $Q$ and $a,b\in Q$, there must exist bijections

$$
 \alpha:H\to aH,\qquad \beta:H\to bH,\qquad \gamma:H\to (ab)H
$$

such that $\alpha(x)\beta(y)=\gamma(xy)$ for all $x,y\in H$. He singled out the case $b=1_Q$. In a group, the maps $x\mapsto ax$, $y\mapsto y$, $z\mapsto az$ work in this case. To rule out *all* choices of the three maps we use the following familiar fact.

**Lemma 1.** A loop isotopic to a group is isomorphic to that group.

*Proof.* Let $e$ be the loop identity and write $\alpha(x)\beta(y)=\gamma(xy)$ in the target group. Setting each variable in turn equal to $e$ yields

$$
 \gamma(xy)=\gamma(x)\beta(e)^{-1}\alpha(e)^{-1}\gamma(y)
           =\gamma(x)\gamma(e)^{-1}\gamma(y).
$$

Thus $x\mapsto\gamma(e)^{-1}\gamma(x)$ is an isomorphism. ∎

## The counterexample

We use Zassenhaus's commutative Moufang loop, published by Bol [2], in the coordinates of Elhamdadi [3, p. 7] with the central coordinate moved to the end. Its description as an extension of an elementary abelian group by a cyclic group is also known [4, §1]. Bruck’s embedding construction already yields such an off-diagonal block [5, Chapter VII, proof of Theorem 5.5, (5.34)–(5.36)]. We describe all nine blocks directly in the Zassenhaus example.

**Theorem 2.** There is a commutative Moufang loop $Q$ of order $81$ with a normal subgroup $H\cong C_3^3$ for which every off-diagonal coset block is isotopic to a nonabelian group. In particular, for every $a\notin H$, the block $aH\times H$ is not isotopic to $H\times H$, or even to the table of any subloop of $Q$.

*Proof.* Put $F=\mathbb F_3$ and $\omega(x,y)=x_1y_2-x_2y_1$ for $x,y\in F^2$. On $Q=F\times F^2\times F$ define

$$
 (r,x,z)(s,y,w)=(r+s,\ x+y,\ z+w+(r-s)\omega(x,y)).
$$

This operation is commutative, with identity $(0,0,0)$. Given one factor and the product, the first two coordinates determine the missing $s,y$ and then the last determines $w$. Thus $Q$ is a loop.

To check the Moufang identity, write $v=(r,x)$, $v'=(s,y)$, $v''=(t,u)$ for the projections of $X,Y,Z$ onto $F^3$, and set $f(v,v')=(r-s)\omega(x,y)$. The last coordinate of $(XY)Z$ minus that of $X(YZ)$ is

$$
\begin{aligned}
 A(v,v',v'')&=f(v,v')+f(v+v',v'')-f(v',v'')-f(v,v'+v'')\\
 &=t\omega(x,y)-s\omega(x,u)+r\omega(y,u)=\det(v,v',v'').
\end{aligned}
$$

Here $2s=-s$ in $F$. Changing only a last coordinate adds the same change to the product. Comparing $(XY)(ZX)$ and $X((YZ)X)$ with $X(Y(ZX))$, their respective changes are $A(v,v',v''+v)$ and $A(v',v'',v)$. These agree by alternation and cyclic symmetry. Hence $(XY)(ZX)=X((YZ)X)$.

Projection onto $r$ is a homomorphism onto $(F,+)$, so its kernel $H$ is normal and its cosets are precisely the fibers. In the block with first coordinates $r,s$, drop the fixed coordinates $r,s,r+s$ from rows, columns and symbols, respectively. The resulting operation is

$$
 (x,z)\star_c(y,w)=(x+y,\ z+w+c\omega(x,y)),\qquad c=r-s.
$$

It is a group law: the identity is zero, the inverse is negation, and associativity follows from $\omega(x,y)+\omega(x+y,u)=\omega(y,u)+\omega(x,y+u)$. For $r=s$ we obtain addition, in particular $H\cong C_3^3$. For $r\ne s$, multiplying $(e_1,0)$ and $(e_2,0)$ in the two orders gives last coordinates $c$ and $-c$, which differ. Here $e_1,e_2$ are the standard basis vectors of $F^2$. The two nonzero choices of $c$ give isomorphic groups by negating the last coordinate. No subloop of $Q$ can be isomorphic to either group, since every subloop is commutative. Lemma 1 now excludes every isotopy in question. ∎

## AI Usage
OpenAI Dot worked out the coset blocks of the classical loop, developed the proof, checked the finite tables and drafted the note. Alexey Kravatskiy directs the OpenSmallProblems project and curates its results.

## References

1. K. Pula, [Two Problems about Transversals in Multiplication Tables](https://www.cs.unm.edu/~veroff/ADAM/2008/pula08.pdf), ADAM, 27 July 2008.
2. G. Bol, Gewebe und Gruppen, Math. Ann. **114** (1937), 414–431.
3. M. Elhamdadi, [Distributivity in Quandles and Quasigroups](https://arxiv.org/abs/1209.6518), arXiv:1209.6518 (2012).
4. A. Drápal and P. Vojtěchovský, [On abelian-by-cyclic Moufang loops](https://arxiv.org/abs/2301.03683), arXiv:2301.03683 (2023).
5. R. H. Bruck, [Moufang Loops](https://doi.org/10.1007/978-3-662-43119-1_7), in *A Survey of Binary Systems*, Ergebnisse der Mathematik und ihrer Grenzgebiete, vol. 20, Springer, 1971, pp. 110–130.
