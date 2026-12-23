# The question

Let $\mu_r$ be the infinite product on $\{0,1\}^{\mathbb N}$ of the Bernoulli law with parameter $r\in[0,1]$. In (Mauldin 1990), Problem 1.8 (printed p. 621, number 1067), Mauldin asks whether the set of $s$ for which $\mu_s$ is homeomorphic to $\mu_r$ is finite for each $r$. Mauldin and Yingst repeat the question in their 2007 manuscript (Mauldin and Yingst 2007), noting the earlier positive answer for algebraic integer parameters due to Yingst. We settle the remaining cases by working with mutual continuous images, which need not be homeomorphic (Austin 2007).



**Theorem 1**. *For each $r\in[0,1]$, there are only finitely many $s\in[0,1]$ for which $\mu_r$ and $\mu_s$ are continuous images of one another. In particular Mauldin’s topological equivalence class is finite.*



# Proof

Suppose $0<r,s<1$ and both continuous image maps exist. The preimage of the cylinder whose first digit is one is clopen, hence a finite union of cylinders of a common length. Its measure is an integer polynomial in the original parameter, with values at zero and one in $\{0,1\}$. Thus $$s=P(r),\qquad r=Q(s),\qquad P,Q\in\mathbb Z[x],
 \quad P(0),P(1),Q(0),Q(1)\in\{0,1\}.$$ This is the elementary necessary direction of binomial equivalence in (Mauldin 1990; Mauldin and Yingst 2007).

If $r$ is transcendental then $Q(P(x))=x$ identically. Both polynomials have degree one, and the endpoint condition implies $P(x)=x$ or $P(x)=1-x$. The endpoints $r=0,1$ are also immediate since a continuous image of a point measure is a point measure.

For algebraic $r$, put $K=\mathbb Q(r)$. Let $S$ be the finite set of places consisting of all archimedean places and the nonarchimedean places where $r$ or $1-r$ is not a unit. For any nonarchimedean place $v$ outside $S$, the integer-polynomial expression $s=P(r)$ gives $v(s)\ge0$ and $v(1-s)\ge0$. If $v(s)>0$, reducing $r=Q(s)$ modulo the maximal ideal gives $r\equiv Q(0)\in\{0,1\}$, contrary to $v(r)=v(1-r)=0$. Likewise if $v(1-s)>0$, reducing at $s=1$ gives the same contradiction. Therefore $$s,\ 1-s\in\mathcal O_{K,S}^\times .$$ The $S$-unit equation $x+y=1$ has only finitely many solutions in this group. More precisely, the group of pairs of $S$-units has rank $2h$, where $h=r_1+r_2-1+|S_{\mathrm{fin}}|$ and $r_1,r_2$ count the real and complex places of $K$. The bound of Beukers and Schlickewei (Beukers and Schlickewei 1996, Theorem 1.1) gives at most $2^{16h+8}$ solutions. This bounds the number of possible $s$ and proves the theorem.

# Related work

Known rational and transcendental classifications are stronger than finiteness. The algebraic-integer case was noted by Yingst before Mauldin and Yingst’s 2007 Question 5. The general argument above handles arbitrary algebraic parameters, including nonintegral ones, by controlling the allowed finite places. The separately formalized special cubic equivalence class, [Topology by Example TBE-OP-1750](https://topologybyexample.com/lean/OpenProblems/Solutions/TbeOp1750.html), uses arithmetic specific to that field; the general question is listed separately as [TBE-OP-0569](https://topologybyexample.com/problems/tbe-op-0569.html). We do not claim a classification of which of the finitely many $S$-unit candidates are homeomorphic.

# AI Usage

OpenAI Dot identified the original problem, derived the valuation reduction and screened the related literature.

# AI Reviewers

An independent OpenAI Dot review checked the clopen-polynomial reduction, admissible places, $S$-unit bound, and scope relative to the earlier partial results. No formal proof assistant was used.





Austin, Tim. 2007. “A Pair of Non-Homeomorphic Product Measures on the Cantor Set.” *Mathematical Proceedings of the Cambridge Philosophical Society* 142 (1). <https://arxiv.org/abs/math/0608553>.





Beukers, Frits, and Hans Peter Schlickewei. 1996. “The Equation $x+y=1$ in Finitely Generated Groups.” *Acta Arithmetica* 78 (2): 189–99. <https://matwbn.icm.edu.pl/ksiazki/aa/aa78/aa7826.pdf>.





Mauldin, R. Daniel. 1990. “Problems in Topology Arising from Analysis.” In *Open Problems in Topology*, edited by Jan van Mill and George M. Reed, 619–27. North-Holland. <https://sites.math.unt.edu/~mauldin/papers/no78.pdf>.





Mauldin, R. Daniel, and Andrew Yingst. 2007. “Bernoulli Trial Measures.” <https://citeseerx.ist.psu.edu/document?doi=9047bf29670d6ced07ac48ca1fbd4518ed989d6c&repid=rep1&type=pdf>.




