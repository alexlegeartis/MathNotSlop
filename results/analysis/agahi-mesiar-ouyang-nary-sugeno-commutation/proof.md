# N-ary Sugeno Commutation and Its Equality Cases (2010)

Alexey Kravatskiy

Research led by OpenAI Dot

## Abstract

A nonnegative operation commutes with every Sugeno integral of pairwise comonotone functions exactly when it is a zero-preserving weighted lattice polynomial. Necessity follows by testing the identity on finite spaces equipped with maxitive measures; sufficiency uses the comonotone min and max identities. For the two transformed Chebyshev-type inequalities of Agahi, Mesiar and Ouyang, universal equality reduces respectively to a capped minimum, with an explicit condition on the scale transformation, or to the maximum with the identity transformation. These conclusions resolve their 2010 n-ary equality problem.

## 1. Original problem

In [*Further development of Chebyshev type inequalities for Sugeno integrals and T-(S-)evaluators* (2010)](https://dml.cz/bitstream/handle/10338.dmlcz/140053/Kybernetika_46-2010-1_6.pdf#page=12), Agahi, Mesiar and Ouyang pose in Section 4, p. 93, the problem of

> the generalization of equality (3) for $n$-ary case.

They specify in particular that the equality should hold independently of the incoming functions in inequalities (5) and (8). Equation (3) on p. 84 requires an operation to commute with Sugeno integration for every fuzzy measure, every measurable integration set, and every pair of comonotone functions. The 2009 binary classifications are cited there. We give a characterization for every arity, including the two original constrained problems.

Fix an arity $n\ge1$, a number $k>0$, and a fuzzy measure space $(X,\mathcal F,\mu)$ with measurable $A\in\mathcal F$, as defined in Section 2. For (5) (Theorem 3.1, p. 88), the functions $f_i:X\to[0,k]$, $i=1,\ldots,n$, are measurable and pairwise comonotone. The transformation $\varphi:[0,k]\to[0,k]$ is continuous and nondecreasing with $\varphi(t)\le t$. The continuous coordinatewise nondecreasing operation $H:[0,\infty)^n\to[0,\infty)$ satisfies $H(x_1,\ldots,x_n)\le\min_i x_i$. The corresponding expansion problem (8) (Theorem 3.8, p. 90) reverses the two bounds: $\varphi(t)\ge t$ and $H(x_1,\ldots,x_n)\ge\max_i x_i$, retaining the other assumptions. Write $I_A$ for the Sugeno integral (defined in Section 2). In both cases the question is when the identity
$$
 I_A(H(\varphi(f_1),\ldots,\varphi(f_n)))
 = H(\varphi(I_A(f_1)),\ldots,\varphi(I_A(f_n)))
$$
holds for all admissible inputs and fuzzy measures.

The authors pose the n-ary question again in [*On some advanced type inequalities for Sugeno integral and T-(S-)evaluators* (2012), p. 75](https://library.utia.cas.cz/separaty/2012/E/mesiar-%200436856.pdf?#page=12), with the unscaled equality now numbered (2.3). The more general independently transformed inequalities of that later paper are outside the scope of the present result.

## 2. Definition and elementary facts

Let $(X,\mathcal F,\mu)$ be a fuzzy measure space as in Definition 2.1 of the original paper: nonnegative monotone set function on a sigma-algebra, $\mu(\emptyset)=0$, continuous from below and continuous from above when the first set has finite measure. The measure need not be additive or normalized (the original permits arbitrary values in $[0,\infty]$); finite point spaces with any monotone nonnegative set function automatically satisfy its continuity axioms. For $A\in\mathcal F$ write
$$
 I_A(f)=\sup_{t\ge0}\min\{t,\mu(A\cap\{f\ge t\})\}.
$$
This is the original Sugeno integral. Its domain here is nonnegative real-valued measurable functions, with finite integrals in the unscaled equation. The bounded cases automatically have finite integrals. Write $a\wedge b=\min(a,b)$, $a\vee b=\max(a,b)$, and $[n]=\{1,\ldots,n\}$.

Functions $f_1,\ldots,f_n$ are pairwise comonotone if
$$
 (f_i(x)-f_i(y))(f_j(x)-f_j(y))\ge0
\quad(i,j=1,\ldots,n;\ x,y\in X).
$$
Hence their vectors at two points are comparable in the coordinatewise order: all nonzero coordinate differences have the same sign. All their level sets, even at different thresholds, are nested pairwise. Every nondecreasing function of the vector-valued input gives a measurable function whenever that function is continuous, and such coordinatewise nondecreasing aggregates are mutually comonotone.

For comonotone $f,g$, directly from the definition,
$$
 I_A(f\vee g)=I_A(f)\vee I_A(g),\qquad
 I_A(f\wedge g)=I_A(f)\wedge I_A(g).
$$
Indeed the level sets of the maximum are unions of two nested sets, so their measures are the maximum of the measures; those of the minimum are intersections, giving minimum. The maximum identity then follows by taking a supremum. For the minimum identity, it is at most the right hand side by monotonicity. For any $0\le r<\min(I_A(f),I_A(g))$, the definition gives thresholds $t_1,t_2>r$ where the levels have measures $>r$. Set $t=\min(t_1,t_2)>r$. Both level sets at $t$ still have measure $>r$, and so does their nested intersection with $A$; thus $I_A(f\wedge g)>r$. This proves the reverse inequality (including a zero minimum by nonnegativity). Also, for constant $c\ge0$,
$$
 I_A(c\wedge f)=c\wedge I_A(f);
$$
this follows by the same threshold argument without any comonotonicity requirement. The operation with $c=\infty$ means do not truncate. These identities are classical; the binary investigation of Ouyang and Mesiar (2009) starts from them.

On a finite point space $X=\{1,\ldots,m\}$ with maxitive measure $\mu(B)=\max_{j\in B}r_j$ (empty max0), $r_j\ge0$ finite, we have
$$
 I_X(f)=\max_{1\le j\le m}(r_j\wedge f(j)).
$$
For $t$, the level-set measure is the maximum over eligible point weights; the term at $t$ is at most the displayed answer. At $t=f(j)$ the term is at least $r_j\wedge f(j)$. This proves equality.

## 3. Full n-ary classification

**Theorem.** Fix $n\ge1$. A Borel operation $H:[0,\infty)^n\to[0,\infty)$ commutes with every Sugeno integral on all pairwise comonotone nonnegative measurable inputs with finite integrals, meaning
$$
 I_A(H(f_1,\ldots,f_n))=H(I_A(f_1),\ldots,I_A(f_n)),\tag{E}
$$
if and only if there are constants $b_S\in[0,\infty]$, one for each nonempty $S\subseteq[n]$, nondecreasing under inclusion, such that
$$
 H(x_1,\ldots,x_n)=\bigvee_{\emptyset\ne S\subseteq[n]}
       \left(b_S\wedge\bigwedge_{i\in S}x_i\right).\tag{1}
$$
The coefficient representation is unique among coefficients monotone under inclusion: 
$$
 b_S=\sup_{t\ge0} H(t\mathbf1_S).
$$
Here $\mathbf1_S$ is the binary indicator vector of coordinates in $S$, and $\mathbf1=\mathbf1_{[n]}$. Those operations are exactly the zero-preserving weighted lattice polynomials (allowing no truncation for $b_S=\infty$); in particular each is continuous and nondecreasing. No idempotence, symmetry or associativity assumption is needed. On the bounded cube $[0,k]^n$, the same statement holds with $b_S=H(k\mathbf1_S)\in[0,k]$. If the codomain of an operation in the bounded form is allowed to be larger than $[0,k]$, the commutation identity itself forces its actual range to lie in $[0,k]$.

**Proof (necessity).** The empty set $A=\emptyset$ in (E) gives $H(0)=0$. On a one-point space of weight $r\ge0$ with constant input vector $x$, (E) gives the common-clipping identity
$$
 H(r\wedge x_1,\ldots,r\wedge x_n)=r\wedge H(x_1,\ldots,x_n).\tag{2}
$$
In particular by taking $r=\max_i x_i$ we get $H(x)\le\max_i x_i$. To see coordinatewise monotonicity, suppose $x\le y$. On a two-point space place the two vectors $x,y$ at its two points. They are a comonotone system. Give both point weights a common $R$ at least all their coordinates and both outputs. The finite maxitive formula and (E) give
$$
 H(y)=H(x)\vee H(y),
$$
so $H(x)\le H(y)$. Set $b_S=\sup_{t\ge0}H(t\mathbf1_S)$; these are monotone in $S$, because $H$ is nondecreasing. For finite $M\ge0$, using (2) with $t\mathbf1_S$ for $t\ge M$ and taking the supremum in $t$ gives
$$
 H(M\mathbf1_S)=M\wedge b_S.\tag{3}
$$
The supremum over $t\ge M$ equals the full supremum because the function in $t$ is nondecreasing.

Now fix $x\in[0,\infty)^n$. Choose $M\ge\max_j x_j$. On $X=\{1,\ldots,n\}$ use the maxitive weights $r_j=x_j$. At the point $j$, give the inputs the vector $M\mathbf1_{S_j}$ where
$$
 S_j=\{i\in[n]:x_i\ge x_j\}.
$$
As $x_j$ increases these subsets shrink, so the input vectors form a totally ordered set in the coordinatewise order; they are pairwise comonotone. The finite maxitive formula gives exactly
$$
 I_X(f_i)=\max_j (x_j\wedge M(\mathbf1_{S_j})_i)=x_i.
$$
Indeed $j=i$ reaches $x_i$, and nonzero terms have $x_j\le x_i$. Hence (E) and (3) give
$$
 H(x)=\bigvee_{j=1}^n (x_j\wedge H(M\mathbf1_{S_j}))
     =\bigvee_{j=1}^n (x_j\wedge b_{S_j}).\tag{4}
$$
Each of these is a term of (1), since $j\in S_j$ and $\min_{i\in S_j}x_i=x_j$. Conversely, for any nonempty $S$ choose $j\in S$ minimizing $x_j$ there. Then $S\subseteq S_j$, so its term in (1) is $x_j\wedge b_S\le x_j\wedge b_{S_j}$. Thus the two maxima coincide. This proves necessity in all arities including ties or zero coordinates. In the bounded cube take $M=k$ in the same argument and set $b_S=H(k\mathbf1_S)$; (2) then yields (3) for all finite $0\le M\le k$.

**Proof (sufficiency).** Every term of (1) is a monotone continuous function of the input vector (omit its cap when $b_S=\infty$). Thus all the terms and input coordinate functions are mutually comonotone on $X$. Applying finite comonotone minitivity, clipping, and finite comonotone maxitivity gives
$$
 \begin{aligned}
 I_A(H(f_1,\ldots,f_n))
 &=\bigvee_{S\ne\emptyset} I_A\left(b_S\wedge\bigwedge_{i\in S}f_i\right)\\
 &=\bigvee_{S\ne\emptyset}\left(b_S\wedge\bigwedge_{i\in S} I_A(f_i)\right)
 =H(I_A(f_1),\ldots,I_A(f_n)).
 \end{aligned}
$$
All integrals finite on this domain because $H\le\max_i f_i$ and the comonotone max-integral is finite. Evaluating (1) at $t\mathbf1_S$ retains only terms indexed by subsets of $S$; their maximum, by monotonicity of the coefficients, equals $t\wedge b_S$. Thus the coefficients are necessarily the asserted suprema (or their value at $k\mathbf1_S$ for the bounded version). This finishes the theorem.

To see why the finite-space argument is needed, consider $H(x,y)=\min(x,2y)$. It is continuous, nondecreasing, zero-preserving, and satisfies (2) because $\min(r,x,2r,2y)=\min(r,x,2y)$. Nevertheless, it does not commute with the Sugeno integral. On two points, use the comparable input vectors $(2,0)$, $(2,2)$ and maxitive weights $2,1$. The two input integrals are $2,1$, so their aggregate equals $2$. The integral of the pointwise aggregate is instead $\max(2\wedge0,1\wedge2)=1$. Therefore the common-clipping identity and monotonicity alone do not suffice. The ordered threshold test in (4) supplies the additional necessary property.

## 4. Equality in the two transformed inequalities

Keep the assumptions on $\varphi$ and $H$ of Theorems 3.1 or 3.8 specified in Section 1. Set $G(x)=H(\varphi(x_1),\ldots,\varphi(x_n))$ on $[0,k]^n$. Universal equality of the specified inequality is precisely (E) for $G$. For clarity the conclusions specify only the restriction to the cube or image actually tested.

**Contraction (5).** There is universal equality if and only if, for some $c\in[0,k]$,
$$
 G(x)=c\wedge \min_i x_i.\tag{5a}
$$
Equivalently, if $d=\varphi(k)$, there is a constant $0\le c\le d$ such that
$$
 \varphi(t)=t\quad(0\le t\le c),\qquad
 H(y)=c\wedge\min_i y_i\quad(y\in[0,d]^n).\tag{5b}
$$
Equality imposes no further restriction on $H$ outside that image. To prove necessity, $G(x)\le\min_i\varphi(x_i)\le\min_i x_i$; by singleton clipping (2) with $r=\min_i x_i$ we get $G(x)=G(r\mathbf1)$. Also (2) with $x=k\mathbf1$ gives $G(r\mathbf1)=r\wedge G(k\mathbf1)$, proving (5a) with $c=G(k\mathbf1)\le d$. For $t\le c$, $t=G(t\mathbf1)\le\varphi(t)\le t$, so $\varphi$ fixes $[0,c]$. Since $\varphi$ is nondecreasing, $c\wedge\varphi(t)=c\wedge t$ holds throughout $[0,k]$. The image of continuous $\varphi$ is $[0,d]$ as $\varphi(0)=0$. For each $y$ in this image cube choose $x_i$ with $\varphi(x_i)=y_i$ to deduce (5b). Conversely (5b) gives (5a), which commutes by the min and clipping identities. This covers $c=0$ (zero aggregate on the tested image, no extra constraint on $\varphi$), $c=k$ (identity scale and minimum aggregate) and every intermediate cap.

**Expansion (8).** Universal equality holds if and only if
$$
 \varphi(t)=t\quad(0\le t\le k),\qquad
 H(x)=\max_i x_i\quad(x\in[0,k]^n).\tag{8a}
$$
Indeed $G(x)\ge\max_i\varphi(x_i)\ge\max_i x_i$. Set $r=\max_i x_i$ in common clipping (2) for $G$: it gives $G(x)=r\wedge G(x)\le r$. Therefore $G(x)=\max_i x_i$. On a diagonal vector $x=t\mathbf1$ this implies $t=G(t\mathbf1)\ge\varphi(t)\ge t$, so $\varphi=\mathrm{id}$. Now $H(x)=G(x)=\max_i x_i$ on the cube, and conversely this commutes by comonotone maxitivity.

Thus the general n-ary Eq. (3) and both specified equality problems (5) and (8) are resolved independently. The unscaled Eq. (2.3) repeated in 2012 also follows; the more general independently transformed inequalities (3.4) and (4.1) of that later paper are not claimed here.

## 5. Related work

The binary problem was studied by [Ouyang, Mesiar and Li (2009)](https://doi.org/10.1016/j.amc.2009.01.067) and [Ouyang and Mesiar (2009)](https://doi.org/10.1142/S0218488509006091). The latter gives the binary classification in 18 classes, as described in the original 2010 paper and the publisher's abstract. Our formula does not claim a new binary result.

The algebraic normal form in (1) is classical. Marichal, [*Weighted lattice polynomials*](https://arxiv.org/pdf/0706.0570v1#page=3), Proposition 5, Lemma 7, and p. 6 of the 2007 preprint (published 2009), gives the disjunctive normal form and its unique inclusion-monotone coefficients on bounded distributive lattices. Couceiro and Marichal's [2008 preprint](https://arxiv.org/pdf/0811.0309v1#page=4), Theorems 1 (p. 4) and 23 (p. 15; published in 2010), characterizes polynomial functions by median decomposition or combinations of homogeneity and comonotonic tuple maxitivity/minitivity. These are characterizations of the algebraic class, not the universal integral identity for arbitrary comonotone input functions. Our direct finite maxitive test spaces force the known polynomial form directly from that identity. Sufficiency then follows from the classical integral identities. The same-author 2012 paper explicitly retains the n-ary question after these algebraic results.

Subsequent investigations include [Boczek and Kałuszka (2016)](https://doi.org/10.1016/j.fss.2015.09.017) on binary operations for generalized Sugeno integrals, and [Halaš, Mesiar, Pócs and Torra (2019)](https://doi.org/10.1016/j.fss.2018.01.009) on algebraic properties of discrete Sugeno integrals, including binary domination and commutation. Luan, Hoang and Thuyet's [2021 article](https://doi.org/10.1016/j.ins.2021.05.082) identifies two other earlier problems in its abstract, about generalized seminormed integrals; the full text was inaccessible for inspection. Its bibliography contains the 2009 binary studies and the 2015 smallest-semicopula study, rather than the n-ary question posed in 2010 and 2012. The contribution here is the explicit all-arity commutation criterion and the equality conditions for the two 2010 transformed inequalities, not a new general theory of weighted lattice polynomials.

## AI Usage

OpenAI Dot developed the proof, searched the related literature and prepared the note.

## AI Reviewers

An independent OpenAI Dot researcher verified the mathematical proof, the exact original question and the related literature within the stated scope. No formalization or human review is claimed.
