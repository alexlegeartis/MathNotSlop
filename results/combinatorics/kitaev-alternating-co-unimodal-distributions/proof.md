# Original questions and related work

Kitaev (Kitaev 2007, sec. 5, Problems 1–10) asks for avoidance and occurrence distributions of alternating and co-unimodal segmented patterns. The alternating questions distinguish the two initial directions, and the co-unimodal questions ask for both individual and joint counts. We give explicit formulas for these enumerative requests; the unrestricted invitation in Problem 3 to study the resulting polynomials is broader. Patterns here are consecutive and occurrences may overlap. Kitaev gave sample counts and low-length cases. General consecutive-pattern transfers and recurrence methods appear in (Ehrenborg, Kitaev, and Perry 2011; A. Baxter, Nakamura, and Zeilberger 2011; A. M. Baxter 2014); the run theorem and its alternating versions give further general machinery (Zhuang 2016). The cluster expansion used below is classical (Elizalde and Noy 2003). The contribution here is the particular small matrix, peak-cut shuffle formula and scalar product, not general enumeration by transfer or clusters.

# Alternating factors

Let $N_D,N_U$ count length-$k$ alternating factors starting with a descent or an ascent, respectively, and put $\ell=k-1$. For $k\ge2$ take states $0$ and $(s,j)$, where $s=D,U$ is the last comparison and $1\le j\le\ell$ is the length of the longest alternating comparison suffix, capped at $\ell$. Upon comparison $s$, the suffix starts at length one from state $0$ or after the same comparison; otherwise its length increases by one, up to the cap. A transition ending at length $\ell$ has weight $u$ or $v$ according as the newly completed factor starts with $D$ or $U$. Other transitions have weight one. Thus $T_D,T_U$ are explicit $2k-1$ square matrices, with each column the weighted target basis vector. For $\ell=1$ each transition completes a factor.

Put $M=T_U-T_D$, $E(z)=\sum_{j\ge0}(zM)^j/(j+1)!$. Then $$\sum_{n\ge0}\frac{z^n}{n!}\sum_{\pi\in S_n}u^{N_D}v^{N_U}
  =1+z{\mathbf 1}^{T}(I-zE(z)T_D)^{-1}E(z)e_0.                 \tag{1}$$ To prove this, take independent uniform real labels on $[0,1]$, whose ranks form a uniform permutation. Let $f(x)$ be their endpoint density series, weighted by the comparison automaton with a factor $z$ for each point. Appending a point gives $$f(x)=ze_0+zT_U\int_0^x f(y)\,dy+zT_D\int_x^1 f(y)\,dy .$$ Coefficientwise differentiation gives $f'=zMf$. With $W=\int_0^1f(x)\,dx$, the initial vector is $f(0)=z(e_0+T_D W)$, and integration gives $W=zE(z)(e_0+T_D W)$. This proves (1). The specializations $(u,v)=(0,1),(0,0)$ give the two avoidance counts. Setting $(u,v)=(t,1)$ and multiplying the coefficient by $t$ gives Kitaev’s polynomial normalized as $t^{1+N_D}$. More explicitly, its underlying joint count is the finite sum over positive compositions $b_1+\cdots+b_r=n$ of $$\binom{n}{b_1,\ldots,b_r}{\mathbf 1}^{T}
 M^{b_1-1}T_D M^{b_2-1}\cdots T_D M^{b_r-1}e_0,$$ by geometric expansion of the inverse in (1).

# Mixed co-unimodal factors

A free type $(a,b)$ prescribes the signs $D^aU^b$ for $a\ge1,b\ge0$. A true type adds the condition that the first point exceeds the last, hence is the maximum. Fix an arbitrary finite list of such types, of possibly different lengths, and give type $i$ an occurrence weight $u_i$.

Cut the comparisons at every $UD$, sharing the peak value between the neighboring pieces. Each piece has signs $D^A U^B$, and no occurrence crosses a cut. If there are at least two pieces, the first has $B\ge1$, the last $A\ge1$, and each intermediate one $A,B\ge1$. A single piece can have $A=B=0$.

For $d=A+B>0$, let $S_{A,B}(s,t)$ be the total weighted count of pieces with first and last ranks $s,t$ among their $d+1$ values. Descending-only types contribute $u_i^{\max(A-a_i+1,0)}$. A free type with $b_i>0$ has one occurrence if $a_i\le A,b_i\le B$, and none otherwise. For a true type with $b_i>0$ and these bounds, its occurrence depends on whether $L_{a_i}>R_{b_i}$, where $L_j,R_j$ are the $j$-th points on their arms in order from the valley.

When both arms are present the minimum is forced, and all rankings are shuffles of the increasing lists $L_1,\ldots,L_A$ and $R_1,\ldots,R_B$. Initialize a grid recurrence by the common descending-only and free weights. After $r$ right points, adding $L_j$ multiplies the weight by $\prod u_i$ over true types with $a_i=j$ and $1\le b_i\le r$; adding a right point has weight one. If the left arm finishes first with $r$ right points already inserted, the endpoint ranks are $A+r+1,d+1$. If the right arm finishes first with $j$ left points inserted, the ranks are $d+1,B+j+1$. Complete the other arm by its forced steps and tally the indicated entry of $S_{A,B}$. For a zero arm the corresponding monotone piece has a unique ranking.

For $x<y$, set $$K_{A,B}(x,y)=
 \sum_{s<t}S_{A,B}(s,t)
 \frac{x^{s-1}(y-x)^{t-s-1}(1-y)^{d+1-t}}
 {(s-1)!(t-s-1)!(d+1-t)!}.$$ For $y<x$ use the same sum with endpoints and their ranks exchanged. This kernel integrates over all internal values of the piece at fixed endpoints: an ordered list of $c$ labels in an interval of length $h$ has volume $h^c/c!$.

Define $$\begin{aligned}
P(y)&=\sum_{A\ge0,B\ge1}z^{A+B}\int K_{A,B}(x,y)\,dx,\\
Q(x)&=\sum_{A\ge1,B\ge0}z^{A+B}\int K_{A,B}(x,y)\,dy,\\
R&=1+\sum_{A+B>0}z^{A+B}\iint K_{A,B}(x,y)\,dx\,dy,
\end{aligned}$$ and let $T$ act forward by integration against $\sum_{A,B\ge1}z^{A+B}K_{A,B}(x,y)$. All integrals are on $[0,1]$. The complete joint exponential generating function is $$1+z\left[R+\int_0^1
             ((I-T)^{-1}P)(x) Q(x)\,dx\right].                \tag{2}$$ Indeed, $R$ counts single pieces, and $P,T,Q$ describe the first, intermediate and last pieces sharing peak values. The initial $z$ counts the first vertex, and every piece adds $A+B$ more. Formula (2) is formal, since $T$ has positive order. To extract coefficients, split each integral at $x=y$; the piecewise polynomial kernels send polynomials to polynomials. Both the grid recurrences and these integrations use a fixed polynomial number of operations in the truncation order and the list size when weights are handled by arithmetic circuits. Substituting zero for selected weights gives simultaneous avoidance.

# One first-maximum interior valley

Fix $a,b\ge1$, write $d=a+b$, and let $u$ mark this true type. The sign word $D^aU^b$ has no proper nonempty border: a matching prefix and suffix starting with $D$ and ending in $U$ must include both full arms. Thus overlapping marked occurrences can share at most one vertex. In the usual expansion $u^N=(1+(u-1))^N$, a connected marked component is a chain of these windows, and its conditional endpoint kernel is $$\mathbf 1_{y<x}\int_0^y
       \frac{(x-v)^{a-1}(y-v)^{b-1}}{(a-1)!(b-1)!}\,dv.$$ Define $H$ by integrating this kernel with respect to the right endpoint $y$. Expanding $(x-v)^{a-1}$ and integrating first $v$, then $y$, gives $H(y^p)(x)=c_p x^{p+d}$, where $$c_p=\sum_{h=0}^{a-1}
 \frac{(-1)^h}{(a-1-h)!(b+h)!(p+b+h+1)} .$$ A chain of $r$ marks has $rd+1$ vertices and its weight integral is $\int H^r1=\prod_{j=0}^{r-1}c_{jd}/(rd+1)$. The labeled sequence of singletons and all connected marked components gives the scalar series $$\left(1-z-\sum_{r\ge1}
       \frac{(u-1)^r z^{rd+1}}{rd+1}
                   \prod_{j=0}^{r-1}c_{jd}\right)^{-1}.$$

#### AI Usage.

OpenAI Dot developed the capped comparison transfer, peak-cut shuffle recurrence, and scalar kernel calculation. An exact integer implementation of the shuffle recurrence was compared with exhaustive permutations through length eight on several mixed families; the proof does not depend on those checks.

#### AI Reviewers.

A separate OpenAI agent independently checked the automaton and endpoint equation, the peak-cut and shuffle exit rules, and the scalar linked-window calculation.





Baxter, Andrew M. 2014. “Refining Enumeration Schemes to Count According to Permutation Statistics.” <https://arxiv.org/abs/1401.0337>.





Baxter, Andrew, Brian Nakamura, and Doron Zeilberger. 2011. “Automatic Generation of Theorems and Proofs on Enumerating Consecutive-Wilf Classes.” <https://arxiv.org/abs/1101.3949>.





Ehrenborg, Richard, Sergey Kitaev, and Peter Perry. 2011. “A Spectral Approach to Consecutive Pattern-Avoiding Permutations.” *Journal of Combinatorics* 2 (3). <https://doi.org/10.4310/joc.2011.v2.n3.a1>.





Elizalde, Sergi, and Marc Noy. 2003. “Consecutive Patterns in Permutations.” *Advances in Applied Mathematics* 30: 110–25. <https://doi.org/10.1016/S0196-8858(02)00527-4>.





Kitaev, Sergey. 2007. “Introduction to Partially Ordered Patterns.” *Discrete Applied Mathematics* 155 (8): 929–44. <https://doi.org/10.1016/j.dam.2006.09.011>.





Zhuang, Yan. 2016. “Counting Permutations by Runs.” *Journal of Combinatorial Theory, Series A* 142: 147–76. <https://arxiv.org/abs/1505.02308>.




