# The questions

A mean is a positive function whose value lies between its two positive arguments; it need not be strict. Matkowski, Nowicka and Witkowski posed two questions in 2015 (Matkowski, Nowicka, and Witkowski 2017, Open Questions 5.3–5.4 in the preprint; Questions 1–2, p. 406, in print). In current notation they ask:

> For a symmetric homogeneous mean $M$, do there exist functions $C,D,N$ and $0<t<1$ for which $P=C^tN^{1-t}$ and $Q=D^tN^{1-t}$ are means and $M(P,Q)=M$? If $M$ is also increasing, can one choose nontrivial means $C,D$ so that the forced residual $$N=\left(\frac{M}{M(C^t,D^t)}\right)^{1/(1-t)}$$ is itself a mean?

All operations are pointwise. We answer both questions for every prescribed $t\in(0,1)$, with $C,D,N,P,Q$ all means and $C,D$ not simply selecting arguments.

# An interval of all factorizations

For inputs $x,y$ write $A=\min(\log x,\log y)$, $h=|\log(x/y)|$ and $B=A+h$. Define $f(h)=\log M(1,e^h)$ and $g(h)=h-f(h)$. Thus $f,g\ge0$, and $m=\log M(x,y)=A+f(h)=B-g(h)$.



**Theorem 1**. *The output log-gap $q=|\log(P/Q)|$ can occur with all five functions means and $M(P,Q)=M$ if and only if $$0\le q\le th,\qquad f(q)\le f(h),\qquad g(q)\le g(h).$$ The two ordered output logarithms must equal $U=m-f(q)$ and $V=m+g(q)$.*





*Proof.* Invariance forces $U+f(q)=m$ and $V=U+q$. Consequently $U\ge A$ and $V\le B$ are exactly the last two conditions. The factor logarithms have the form $c,c+q/t$; the residual logarithm must be $(U-tc)/(1-t)$. All three are in $[A,B]$ precisely when $$c\in [A,B-q/t]\cap
 \left[(U-(1-t)B)/t,\ (U-(1-t)A)/t\right].$$ Comparing lower and upper endpoints shows the intersection is nonempty exactly when $q\le th$, $U\ge A$, and $V\le B$. Any point of the intersection gives the two outputs and a valid residual. Homogeneity of $M$ forces the residual formula in the question. These pointwise choices define functions, and choices on the diagonal are forced. ◻



In particular the input log-gap under iteration contracts by a factor at most $t$. Both outputs converge to the invariant value, since that value is trapped between them at every step.

# Constructions for the two questions

#### No monotonicity required.

Set $N=M$. At gap $h>0$, try $q_j=(t/2)^j h$, $j=1,2,\ldots$, choosing the first for which $f(q_j)\le t f(h)$ and $g(q_j)\le t g(h)$. If none qualifies put $q=0$. Take the factor logarithms $$c=m-f(q)/t,\qquad d=m+g(q)/t.$$ They belong to $[A,B]$ and yield exactly the required outputs. Wherever $f(h)g(h)>0$, sufficiently small $q_j$ works because $f(q),g(q)\le q$. If there are no such gaps, every positive gap is of one of two types, $f(h)=0$ or $g(h)=0$. Along $h_i=(t/2)^i$ some type repeats; at those two indices the later $h_j$ is admissible for the earlier $h_i$. Thus the factors are genuinely distinct somewhere. At that gap $0<d-c=q/t\le h/2$, so at least one factor lies strictly inside. Assign the lower factor to $C$ when $x\le y$ and to $D$ otherwise. Both $C$ and $D$ then take interior values and neither is a selector. The construction is homogeneous. Unequal outputs at *every* gap cannot be required for a discontinuous mean: for instance, take $f(1)=0$ and $f(q)=q$ for $0<q<1$.

#### The increasing case.

Coordinatewise monotonicity of $M$ is equivalent to monotonicity of both $f$ and $g$ (hold the smaller or larger input fixed). Their sum is the identity, so each is then $1$-Lipschitz. Every $q\le th$ is attainable. Conversely if all $q<h$ are attainable for some $t<1$ depending on $q,h$, the theorem forces both $f$ and $g$ to be nondecreasing. To obtain explicit continuous factors choose $q=th/2$ and let $c$ be the midpoint of the interval intersection in the proof. Assign the two factors by opposite orientations as above. The formulas are continuous off the diagonal and internality gives continuity there. Their log-gap is $h/2$, so at every unequal pair the outputs differ; reversing the inputs ensures that neither factor is a selector. This supplies the nontrivial means and the residual requested in the second question.

# Related work and scope

The original paper (Matkowski, Nowicka, and Witkowski 2017, Theorem 5.2 in the preprint) proves internality of the *outputs* for increasing $M$ and arbitrary factors that are means; the residual need not be internal, as its examples show. Here the factors are chosen to make the residual internal as well. Constantly repeating the invariant mean would give a trivial solution; the distinct-output constructions above exclude it. We do not assert the corresponding theorem for maps of higher arity.

# AI Usage

OpenAI Dot developed the log-gap criterion, the endpoint selection construction, and the continuous factor formulas from the original questions.

# AI Reviewers

A separate OpenAI Dot review checked the two primary formulations, the interval arithmetic and the repeated-type argument, including the distinction between an internal residual and internal outputs. No human or proof-assistant verification is claimed.





Matkowski, Janusz, Monika Nowicka, and Alfred Witkowski. 2017. “Explicit Solutions of the Invariance Equation for Means.” *Results in Mathematics* 71: 397–410. <https://doi.org/10.1007/s00025-015-0525-4>.




