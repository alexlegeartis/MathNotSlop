::: slopquestion
The coefficients of $t_n(u)/(1+u)^{\lfloor n/2\rfloor}$ seem to be nonnegative, but we are not able to prove this.
:::

# Result

The quotient $v_n(u)=t_n(u)/(1+u)^m$, $m=\lfloor n/2\rfloor$, is the descent enumerator of strong tournaments in which all matched edges $(1,2),(3,4),\ldots,(2m-1,2m)$ point from smaller to larger endpoint. In fact this holds for every relabeling-invariant family of tournaments, not only strong ones.

For each $n\ge3$, the multiplicity of the zero $u=-1$ of $t_n$ is $$m+2\mathbf1_{\{n\equiv2\pmod3\}}.$$ At n=1, $t_1=1$; n=2, $t_2=0$ identically (no finite root multiplicity).

# Positive quotient

The elementary abelian group of order $2^m$ freely acts on tournaments by independently interchanging the two labels of each indicated adjacent pair. A nontrivial interchange reverses the relative direction of the arc within at least one pair, so cannot fix a tournament. Strong connectivity is invariant. Each orbit has exactly one member in which all m pair arcs are ascending, by uniquely choosing whether to swap each label pair. Swapping any labels within such pairs preserves the *total number* of descents on edges between different pairs (or between a pair and an unpaired vertex), because every element of one pair is less than every element of each later pair. The sole descent toggle for any individual swap lies within that pair; all m toggles are independent. If the unique representative has d descents, the orbit contributes $u^d(1+u)^m$. Summing establishes the positivity and the exact quotient interpretation.

# Sharp root order

Use the source [@archer2020counting]'s Theorem 2/Eq.(4): $$t_n(u)=(1+u)^{\binom n2}-\sum_{r=1}^{n-1}{n\brack r}_u t_{n-r}(u)(1+u)^{\binom r2}.$$ It follows from the unique source strong component of a tournament. The Gaussian coefficients use ordinary q-factorials. Put $w=1+u$, $h_n=(\binom n2-\lfloor n/2\rfloor)/2$; thus $h_{2m}=m(m-1)$ and $h_{2m+1}=m^2$. The source also notes reversal of all arcs gives palindromicity. Therefore $v_n(u)=u^{2h_n}v_n(1/u)$ (also valid for the zero polynomial). At u=-1 this implies $v'_n(-1)=-h_n v_n(-1)$, so the series $$R_n(w)=(1-w)^{-h_n}v_n(w-1)$$ has no linear term. Write $$R_{2m}(w)/m!=e_m+b_mw^2+O(w^3),\quad
 R_{2m+1}(w)/m!=o_m+c_mw^2+O(w^3).$$ Here $e_1=b_1=0,\ o_0=1,c_0=0,\ o_1=-1,c_1=0$, from $t_1=1,t_2=0,t_3=u+u^2$.

For $n\ge4$ the normalized source recurrence is $$\begin{aligned}R_n(w)&=-\sum_{r=1}^{n-1} L_{n,r}(w) R_{n-r}(w)+O(w^3),\\
 L_{n,r}(w)&=(1-w)^{-(h_n-h_{n-r})}w^{\lfloor(n-r)/2\rfloor+\binom r2-\lfloor n/2\rfloor}{n\brack r}_{w-1}.\end{aligned}$$ The term from all tournaments is $O(w^4)$ since $2h_n\ge4$. For r$\ge$`<!-- -->`{=html}4 the exponent of w is at least $\binom r2-\lceil r/2\rceil\ge4$, so their contributions vanish through order two. For r=1,2,3 the six needed coefficients are explicitly $$\begin{array}{c|ccc}
 &r=1&r=2&r=3\\ \hline
n=2m&
m(1+A_mw^2)&m(1+B_mw^2)&m(m-1)w^2\\
n=2m+1&
1+C_mw^2&m(1+D_mw^2)&mw^2
\end{array}
\quad \pmod{w^3}$$ where $$\begin{gathered}A_m=(m^2-1)/6,\quad B_m=(m-1)(4m+1)/6,\\
 C_m=m(m+1)/2,\quad D_m=(4m^2+3m-1)/6.\end{gathered}$$ Derivation: $[2m]_u/w=\sum_{i=0}^{m-1}(1-w)^{2i}=m[1-(m-1)w+(m-1)(4m-5)w^2/6]+O(w^3)$; $[2m+1]_u=1-mw+m^2w^2+O(w^3)$. For r=2 use ${n\brack 2}_u=[n]_u[n-1]_u/w$, then divide by $(1-w)^{h_n-h_{n-2}}$, whose exponent difference is $2m-2$ or $2m-1$. This yields respectively B,D after subtracting the corresponding binomial second coefficient. For r=1 difference is $m-1$ or m, giving A,C. For r=3 use ${n\brack3}_u=[n]_u[n-1]_u[n-2]_u/(w[3]_u)$, where $[3]_{-1}=1$; multiplying by its explicit w power gives the displayed $w^2$ terms. No other terms survive. All these identities are ordinary finite polynomial expansions at w=0, including the removable w-factor at even n,r=1.

Divide the even/odd recurrence by m!. For $m\ge2$, $$e_m=-o_{m-1}-e_{m-1},\qquad o_m=-e_m-o_{m-1}.$$ Together with initial values this gives $o_m=1,-1,0$ for $m\equiv0,1,2\pmod3$, and $e_m=-1,0,1$ for those residues respectively, valid for $m\ge1$; $e_m=o_{m-2}$ for $m\ge2$. Hence $R_n(0)\ne0$ except even n with $m\equiv1$ or odd n with $m\equiv2$, exactly $n\equiv2\pmod3$. In the exceptional classes evaluate the second coefficient: $$b_m=-c_{m-1}-b_{m-1}+U_m,\quad c_m=-b_m-c_{m-1}+V_m,$$ $$U_m=-A_mo_{m-1}-B_me_{m-1}-o_{m-2},\qquad
 V_m=-C_me_m-D_mo_{m-1}-e_{m-1}.$$ The terms r=3 give the final terms $-o_{m-2}$ and $-e_{m-1}$, using the factorial ratios. For $m\ge2$ the forcing values by residues are $$\begin{array}{c|ccc}
m\bmod3&0&1&2\\ \hline
U_m&1-B_m&C_{m-1}&A_m-1\\
V_m&C_m-1&1-D_m&A_m.
\end{array}$$ The base recurrence gives $b_2=-1/2$, $c_2=1$. For $m\ge3$ eliminate $b_{m-1}$ via the equation for $c_{m-1}$: $$b_m=c_{m-2}-V_{m-1}+U_m,\quad
 c_m+c_{m-1}+c_{m-2}=W_m,\quad W_m=V_{m-1}-U_m+V_m.$$ Consequently $c_m-c_{m-3}=W_m-W_{m-1}$ for $m\ge4$. When $m\equiv2$, $m\ge5$, set the residue formulas above: $W_m=2-D_{m-1}$ and $W_{m-1}=-D_{m-1}$, using $C_{m-2}=(m-2)(m-1)/2=U_{m-1}$. Thus $c_{3k+2}=2k+1$ by induction from $c_2=1$. When $m\equiv1$, $m\ge4$, $U_m=C_{m-1}$, $V_{m-1}=C_{m-1}-1$, so $b_m=c_{m-2}+1$, giving $b_{3k+1}=2k$ for $k\ge1$. Both are positive. As the linear terms were zero, the exceptional roots have exactly two additional powers of w; all others have none. Multiplication by the analytic nonzero centering factor does not change order. This proves the claimed sharp multiplicities.

Independent arithmetic check, not used in proof: direct exact polynomial recurrence, using Gaussian q-binomial recurrence and exact derivatives at -1, verified n=3..16. In particular n=5,8,11,14 vanishing order 4,6,7,9, with leading Taylor coefficients 2,48,360,20160, respectively, in agreement with the exceptional formula.

# Related work and priority scope

The source proves divisibility (Theorem 3), reciprocity and the recurrence (Theorem 2). The new contributions here are the orbit positivity and exact multiplicity. Searches of the project main index, LTS, VibeMathed, Eve and targeted mathematical archives found no exact match, but do not establish absolute priority. This does not address the separate cyclic strong-tournament and strong-digraph correspondence.

# AI Usage {#ai-usage .unnumbered}

OpenAI Dot developed the orbit proof, Taylor recurrence and exact finite sanity checks, and prepared the exposition. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

Independent root-agent mathematical review passed the free action, centering, six recurrence terms and mod-3 forcing. No human or Lean review.

# Citation {#citation .unnumbered}

Part of SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale [@kravatskiy2026slop].
