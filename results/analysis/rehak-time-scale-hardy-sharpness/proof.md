# Question and answer

Let $\mathbb T\subset\mathbb R$ be closed and unbounded above, $a\in\mathbb T$, and $\sigma$ its forward jump operator. The time-scale Hardy inequality (Řehák 2005, Theorem 2.1) is $$\int_a^\infty \left(\frac1{\sigma(t)-a}
 \int_a^{\sigma(t)}f(s)\,\Delta s\right)^p\Delta t
 \le (p')^p\int_a^\infty f(t)^p\,\Delta t,\qquad
 p'=\frac{p}{p-1},\quad p>1.$$ Řehák proved sharpness if $(\sigma(t)-t)/t\to0$ at infinity, and asked in Remark 2.2(ii) whether the same constant can be sharp on other time scales:

> Which additional time scales have the classical sharp constant?

The question is restated in (Saker and Graef 2014) as whether sharpness holds on all scales or only those with the indicated limit.

Translate $a$ to $0$ and set $S=(\mathbb T-a)\cap[0,\infty)$. For $\varepsilon>0$, let $G_\varepsilon$ denote the union of open logarithmic intervals $(\log l,\log r)$ for gaps $(l,r)$ of $S$ satisfying $\log(r/l)\ge\varepsilon$, including any initial gap with $l=0$ and $\log0=-\infty$.



**Theorem 1**. *The time-scale Hardy operator has norm $p'$ if and only if *For every $\varepsilon,R,\eta>0$, some interval $I\subset\mathbb R$ of length $R$ satisfies $\lvert I\cap G_\varepsilon\rvert<\eta R$.* Here length is ordinary Lebesgue measure in logarithmic coordinates. Consequently, sharpness either holds for every $p>1$ or fails for every $p>1$.*



The criterion characterizes sharpness of the classical constant, not the numerical value of the smaller norm on each nonsharp scale.

# An exact deficit identity

Delta integration corresponds to Lebesgue integration of the extension $g$ of $f$ which is constant with value $f(l)$ on each gap $[l,r)$, and equals $f$ on the residual set. In particular delta and extended $L^p$ norms agree. This is the usual delta measure formula: Lebesgue measure on $S$ plus an atom of mass $r-l$ at each left gap endpoint. Continuous compactly supported functions on $S$ are dense for this locally finite Radon measure. The given Hardy bound extends by density and Fatou to delta-measurable $L^p$ inputs: their cumulative integrals converge on compact intervals by Hölder, so the associated averages converge pointwise away from zero. Thus we may use the measurable $L^p$ formulation even if the original integral is interpreted in the delta-Riemann sense.

Put $F(x)=\int_0^x g(s)\,ds$, $A(x)=F(x)/x$. Write $\widetilde A$ for the time-scale output extended in the same manner: it equals $A(r)$ on a gap $(l,r)$, and $A(x)$ elsewhere. Both $A,\widetilde A$ are in $L^p$ by the classical and time-scale inequalities. The function $B(x)=xA(x)^p$ is locally absolutely continuous on $(0,\infty)$, with $$B'=pA^{p-1}g-(p-1)A^p,\qquad B(0+)=B(\infty)=0.$$ The endpoint limits follow by Hölder, splitting $g$ at a finite radius for the limit at infinity. Its derivative is integrable by Hölder and the classical bound.

On a gap with $l>0$, set $w=r-l$, $v=A(l)$, $u=A(r)$, and $c=g|_{(l,r)}$. Then $ru=lv+wc$. For the nonnegative Bregman difference $$R_p(v,u)=v^p-u^p-pu^{p-1}(v-u),$$ direct substitution gives $$B(r)-B(l)=pwu^{p-1}c-(p-1)wu^p-lR_p(v,u).$$ On an initial gap with $l=0$ one has $u=c$ and the defect is zero. Integrating over the residual set and summing the gap identities yields $$\boxed{(p-1)\|\widetilde A\|_p^p+\sum_{(l,r):l>0}lR_p(v,u)
 =p\int_0^\infty \widetilde A^{p-1}g\,dx .}$$ All integrals and the nonnegative defect sum are finite by the preceding bounds.

# Necessity

If the norm is $p'$, choose nonnegative extensions $g_j$ with norm one and $\|\widetilde A_j\|_p\to p'$. The identity and Hölder imply $$\sum lR_p(v_j,u_j)\longrightarrow0,\qquad
 \|g_j-\widetilde A_j/p'\|_p\longrightarrow0.$$ The second statement follows from uniform convexity of $L^p$, since the unit vectors $g_j,\widetilde A_j/\|\widetilde A_j\|_p$ asymptotically attain equality against the same normalized dual vector.

Fix $\varepsilon>0$, and call the physical gaps corresponding to $G_\varepsilon$ coarse. On a coarse gap with $l>0$ and $u>0$, either $\lvert c/u-1/p'\rvert\ge1/(2p)$, in which case $wu^p$ is bounded by a constant times $w|c-u/p'|^p$, or $$v/u=1+(w/l)(1-c/u)\ge1+(w/l)/(2p).$$ In the latter case $lR_p(v,u)\ge C_{p,\varepsilon}wu^p$, because $w/l\ge e^\varepsilon-1$ and $R_p(1+s/(2p),1)/s$ has strictly positive infimum over that range. The zero-output case is trivial; on an initial gap $c=u$ and the mismatch controls $wu^p$ directly. Thus the $p$-energy of $\widetilde A_j$, and hence of $g_j$, on coarse gaps tends to zero.

On any coarse gap with $l>0$, $A(x)\le lv/x+c$ and therefore $$\int_l^r A^p\le 2^{p-1}\left(\frac{lv^p}{p-1}+wc^p\right).$$ Also $v^p\le C_p(R_p(v,u)+u^p)$ by homogeneity and growth of the Bregman difference, and $l\le w/(e^\varepsilon-1)$. Hence the $p$-energy of $A_j$ on coarse gaps tends to zero. On the initial gap $A=g$, as needed. On fine gaps, $$|A(x)-u|=(r-x)|u-c|/x\le(e^\varepsilon-1)(u+c).$$ Off gaps the outputs coincide. Letting $j\to\infty$ and then $\varepsilon\downarrow0$ gives $\|A_j-\widetilde A_j\|_p\to0$.

In logarithmic coordinates set $W_j(z)=e^{z/p}A_j(e^z)$. Then $$\|W_j\|_p\to p',\qquad
 W'_j(z)=e^{z/p}g_j(e^z)-W_j(z)/p',
 \qquad\|W'_j\|_p\to0,$$ and $\int_{G_\varepsilon}|W_j|^p\to0$ for every fixed $\varepsilon>0$.

Suppose the criterion fails, so that for some $\varepsilon,R,\eta>0$ every interval of length $R$ meets $G_\varepsilon$ in measure at least $\eta R$. Partition the real line into intervals of length $R$. In each interval choose a point in its coarse portion where $|W_j|^p$ is at most the average over that portion, or arbitrarily close to it. Absolute continuity and Hölder, followed by integration on the interval and summation, give $$\|W_j\|_p^p\le 2^{p-1}\left(\eta^{-1}\int_{G_\varepsilon}|W_j|^p
 + R^p\|W'_j\|_p^p\right)\longrightarrow0.$$ This contradicts $\|W_j\|_p\to p'$.

# Sufficiency

Under the criterion choose $\varepsilon_j,\eta_j\to0$, $R_j\to\infty$ and $I_j=[b_j,b_j+R_j]$ with $|I_j\cap G_{\varepsilon_j}|<\eta_jR_j$. Suppress $j$ in the notation and put $J=[e^b,e^{b+R}]$, $g_0(x)=x^{-1/p}1_J(x)$, so $\|g_0\|_p^p=R$.

Define an admissible extension $g$ by setting it to $r^{-1/p}$ on fine gaps fully contained in $J$, zero on other gaps, and $g_0$ elsewhere. At gap endpoints use the value assigned to their atom. The relative approximation error on the retained fine gaps is at most $e^{\varepsilon/p}-1$. Discarded coarse parts cost at most $\eta R$ in the $p$-energy of $g_0$; the at most two fine gaps crossing the ends cost at most $2\varepsilon$. Thus $\|g-g_0\|_p=o(R^{1/p})$ and $\|g\|_p=(1+o(1))R^{1/p}$.

The ordinary average $A_0$ of $g_0$ on $J$ satisfies $$e^{(b+t)/p}A_0(e^{b+t})=p'(1-e^{-t/p'}),\quad 0\le t\le R.$$ Its $L^p$ norm on $J$ is $(p'-o(1))R^{1/p}$; the coarse portion contributes at most $p'^p\eta R$ to its $p$-energy. The ordinary Hardy inequality gives $\|A-A_0\|_p=o(R^{1/p})$. On the good portion of $J$, the fine-gap comparison above and the time-scale bound give $\|A-\widetilde A\|_{p,\,{\mathrm{good}}}=o(R^{1/p})$. Therefore $\|\widetilde A\|_p\ge(p'-o(1))R^{1/p}$, proving sharpness. $\square$

# Examples and related work

If graininess divided by the coordinate tends to zero at infinity, then for every $\varepsilon>0$ there are no sufficiently late coarse gaps in logarithmic coordinates; the criterion recovers Řehák’s result. It also permits irregular scales with arbitrarily large relative gaps. For instance, take $S=[0,1]\cup\{2^k:k\ge1\}$, where the negative log half-line is gap-free. Alternatively, adjoin zero to the union of intervals $[R_k,R_k^2]$ with $R_1>1$ and $R_{k+1}=R_k^3$; these give arbitrarily long gap-free logarithmic intervals despite large relative gaps.

For the geometric scale $S=\{0\}\cup q^{\mathbb Z}$, $0<q<1$, the criterion fails. In fact its exact smaller norm $(1-q)/(1-q^{1-1/p})$ follows already from the sharp $q$-Hardy inequality of Maligranda, Oinarov and Persson (Maligranda, Oinarov, and Persson 2014), with an alternative proof in (Gao 2014). Here the new result is the full necessary and sufficient criterion on arbitrary time scales, not that geometric counterexample. No claim is made about Řehák’s separate oscillation problem in Remark 3.10, or of absolute priority beyond the literature and public problem collections checked.

# AI Usage

OpenAI Dot’s independent mathematics research agent developed the Bregman gap identity, logarithmic near-extremizer argument and sharpness criterion.

# AI Reviewers

A separate OpenAI Dot agent independently reviewed the original question, delta measure representation, exact identity, coarse-gap mass and interval obstruction, and converse construction. No formal verification is claimed.





Gao, Peng. 2014. “A Note on Hardy $q$-Inequalities.” <https://arxiv.org/abs/1412.5274>.





Maligranda, Lech, Ryskul Oinarov, and Lars-Erik Persson. 2014. “On Hardy $q$-Inequalities.” *Czechoslovak Mathematical Journal* 64 (3): 659–82. <https://doi.org/10.1007/s10587-014-0125-6>.





Řehák, Pavel. 2005. “Hardy Inequality on Time Scales and Its Application to Half-Linear Dynamic Equations.” *Journal of Inequalities and Applications* 2005 (5): 495–507. <https://doi.org/10.1155/JIA.2005.495>.





Saker, Samir H., and John R. Graef. 2014. “A New Class of Dynamic Inequalities of Hardy’s Type on Time Scales.” *Dynamic Systems and Applications* 23 (1): 83–93. <https://www.dynamicpublishers.com/DSA/dsa2014pdf/DSA-2014-1/07-dsa-33-30.pdf>.




