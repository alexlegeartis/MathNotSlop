# The question

Banakh, Cauty, and Zarichnyi ask in Question 9.16 (Banakh, Cauty, and Zarichnyi 2007), *Is $\mathrm{Bdd}_H(\ell_2)$ an absolute neighborhood uniform retract?* The values include all nonempty closed bounded sets, not just convex sets. The answer is yes.



**Theorem 1**. *If $X$ is a nonempty complete length space, its Hausdorff hyperspace $Y$ of nonempty closed bounded sets admits an $8$-Lipschitz retraction from every metric space containing $Y$ isometrically.*





*Proof.* Write $A^r=\{x:d_X(x,A)\le r\}$ for $r\ge0$. With $e$ denoting directed excess, $$e(A^r,B^s)\le [d_H(A,B)+r-s]_+.$$ Indeed $d_X(x,B)\le d_H(A,B)+r$ on $A^r$, and, if $d_X(x,B)>s$, an almost shortest path to $B$ can be stopped with remaining length $s$. Thus $d_X(x,B^s)\le[d_X(x,B)-s]_+$; the case $d_X(x,B)\le s$ follows by membership.

Let $Z$ contain $Y$ isometrically and let $\delta(y)=d_Z(y,Y)$. Completeness of the Hausdorff metric makes $Y$ closed in $Z$. When $y\notin Y$, call a term $A\in Y$ active at $y$ if $d_Z(y,A)<3\delta(y)$ and put $$r_y(A)=2(3\delta(y)-d_Z(y,A)),\qquad
 R(y)=\overline{\bigcup_{A\ \mathrm{active\ at}\ y} A^{r_y(A)}}.$$ There is an anchor within $2\delta(y)$ of $y$; active sets lie within Hausdorff distance $5\delta(y)$ of it, and added radii are at most $6\delta(y)$. Thus $R(y)\in Y$. When $y\in Y$, use the sole active term $A=y$ of radius zero.

Let $t=d_Z(y,z)$. For any $y$-active term $A$ still active at $z$, the difference in radii is at most $8t$, so $e(A^{r_y(A)},R(z))\le8t$. Otherwise $d_Z(y,A)\ge3\delta(z)-t$, including when $z\in Y$. Choose a $z$-active anchor $B$ with $d_Z(z,B)\le\delta(z)+\varepsilon$ for arbitrarily small $\varepsilon>0$, or $B=z$ when $z\in Y$. Then $$\begin{aligned}
 d_H(A,B)+r_y(A)-r_z(B)
 &\le6(\delta(y)-\delta(z))+t-d_Z(y,A)+3d_Z(z,B)\\
 &\le 8t+3\varepsilon .
\end{aligned}$$ The excess estimate and $\varepsilon\downarrow0$ give the same bound $8t$. Take the union and closure, then exchange $y,z$. The resulting retraction is $8$-Lipschitz. ◻



# Related work

Kurihara–Sakai–Yaguchi (Kurihara, Sakai, and Yaguchi 2005) and Banakh–Voytsitskyy (Banakh and Voytsitskyy 2007) study the weaker uniform-ANR notion, requiring uniform continuity at the embedded hyperspace. The latter explicitly distinguish it from ANUR. Kovalev’s sharp Lipschitz estimates (Kovalev 2026) concern convex values. No optimality of the constant $8$ is asserted here.

# AI Usage

OpenAI Dot developed the active-offset retraction and the directed-excess proof, investigated the literature, and drafted the note.

# AI Reviewers

A separate OpenAI research agent checked the original question, the length-space offset estimate, the treatment of disappearing active terms and points of the embedded hyperspace, and the related-work distinctions.





Banakh, Taras, Robert Cauty, and Mykhailo Zarichnyi. 2007. “Open Problems in Infinite-Dimensional Topology.” In *Open Problems in Topology II*, edited by Elliott Pearl, 601–24. Elsevier. <https://doi.org/10.1016/B978-044452208-5/50056-9>.





Banakh, Taras, and Rostyslav Voytsitskyy. 2007. “Characterizing Metric Spaces Whose Hyperspaces Are Absolute Neighborhood Retracts.” *Topology and Its Applications* 154: 2009–25. <https://arxiv.org/abs/math/0509395>.





Kovalev, Leonid V. 2026. “Lipschitz Retractions onto Hyperspaces of Convex Sets.” <https://arxiv.org/abs/2612.09350>.





Kurihara, Masato, Katsuro Sakai, and Masato Yaguchi. 2005. “Hyperspaces with the Hausdorff Metric and Uniform ANR’s.” *Journal of the Mathematical Society of Japan* 57: 523–35. <https://doi.org/10.2969/jmsj/1158242069>.




