# Original question

Kohlenbach and Leuştean (Kohlenbach and Leuştean 2007), Eq. (19) of the preprint, define the uniform approximate fixed-point property (UAFPP): for every $\varepsilon,b>0$ there is $D>0$ such that for every $x\in C$ and nonexpansive $T:C\to C$ with $\rho(x,Tx)\le b$ one finds $y\in C$ with $\rho(x,y)\le D$ and $\rho(y,Ty)\le\varepsilon$. Their concluding question is whether an unbounded convex subset of a hyperbolic space can have this property for all such $T$. They separately discuss a stronger condition lacking the initial displacement bound. That stronger condition does not settle this question: our witnesses satisfy the bound $b$.

Use the authors’ $W$-hyperbolic convention. In particular $W(x,z,t)$ parametrizes the segment from $x$ to $z$, with distance $t\rho(x,z)$ from $x$, and $\rho(W(x,z,t),W(x,z',t))\le t\rho(z,z')$.



**Theorem 1**. *Fix $x\in C$, put $R=\sup_{z\in C}\rho(x,z)$ (possibly infinite), and let $b,\varepsilon>0$. Write $$D_x(b,\varepsilon)=
 \sup_{\substack{T:C\to C\ \text{ nonexpansive}\\\rho(x,Tx)\le b}}
 \inf_{\substack{y\in C\\\rho(y,Ty)\le\varepsilon}}\rho(x,y),$$ with $\inf\varnothing=\infty$. Then $$D_x(b,\varepsilon)=
 \begin{cases}
 0,&b\le\varepsilon\ \text{or }R\le\varepsilon,\\
 R-\varepsilon,&b>\varepsilon,\ R>\varepsilon.
 \end{cases}$$ When $R<\infty$, every $D>D_x$ is a common upper radius; if $C$ is complete the infimal common radius itself works. In particular UAFPP for all nonexpansive self-maps is equivalent to boundedness of $C$.*





*Proof.* The zero cases follow by taking $y=x$: if $R\le\varepsilon$, then $\rho(x,Tx)\le R$. Assume $b>\varepsilon$ and $R>\varepsilon$.

For any $\varepsilon<L<R$ choose a geodesic segment $\gamma:[0,L]\to C$ starting at $x$, parametrized by arc length. Convexity supplies the segment by choosing a point at distance greater than $L$. Set $\delta=\min(b,L)>\varepsilon$ and define $$T_L(y)=\gamma(\min\{L,\rho(x,y)+\delta\}).$$ Distance to $x$, clipping, and $\gamma$ are all $1$-Lipschitz, so $T_L$ is nonexpansive. At $x$ the displacement is $\delta$. For $r=\rho(x,y)<L-\varepsilon$, the triangle inequality gives $$\rho(y,T_Ly)\ge \rho(x,T_Ly)-r
 =\min\{\delta,L-r\}>\varepsilon.$$ Consequently $D_x\ge L-\varepsilon$. Let $L\uparrow R$ (or tend to infinity). The endpoint $\gamma(L)$ is fixed by $T_L$; the obstruction is to a uniform radius, not existence of approximate fixed points for a particular map.

For the upper bound assume $R<\infty$. Choose $0<\eta<\varepsilon$ and $t=1-\eta/R$. The map $S(y)=W(x,Ty,t)$ is a $t$-contraction from $C$ to itself. For its Picard iterates $y_n=S^n(x)$, $n\ge1$, we have $\rho(x,y_n)\le tR$ and $$\rho(y_n,Ty_n)\le\rho(y_n,Sy_n)+\rho(Sy_n,Ty_n)
 \le t^n\rho(x,Sx)+\eta.$$ For sufficiently large $n$ the last expression is at most $\varepsilon$. Letting $\eta$ tend to $\varepsilon$ proves the bound on the infimum and the common-radius assertion without assuming completeness. If $C$ is complete take $\eta=\varepsilon$ and apply the contraction fixed-point theorem to $S$; at its fixed point the two bounds hold with $D=R-\varepsilon$. Finally take the supremum over $x$; $\sup_x R$ is the diameter of $C$. An unbounded space has infinite $R$ about every point. ◻



# Scope and priority

The classical contraction construction and elementary hyperbolic-space axioms are used as stated in (Kohlenbach and Leuştean 2007). The new point is the matching radial shift obeying the initial displacement bound, and the exact common-radius formula. The author’s 2013 habilitation (Leuştean 2013) repeats the definition. Targeted searches of later treatments, the original question and Left to Solve found no exact prior answer; no absolute priority claim is made. Completeness affects attainment, not the infimal radius.

# AI Usage

An OpenAI research agent selected the original question and developed the exact radial-shift and contraction proof. OpenAI Dot prepared the note.

# AI Reviewers

A separate coordinating OpenAI Dot pass checked both estimates, the initial displacement condition, the complete and noncomplete cases, and the exact original formulation. Mathematical pass. No Lean or human verification claimed.





Kohlenbach, Ulrich, and Laurenţiu Leuştean. 2007. “The Approximate Fixed Point Property in Product Spaces.” *Nonlinear Analysis*. <https://arxiv.org/abs/math/0510563>.





Leuştean, Laurenţiu. 2013. “Habilitation Thesis.” <https://www.imar.ro/~purice/Inst/2013/LaurentiuLeustean-Habilitation-thesis.pdf>.




