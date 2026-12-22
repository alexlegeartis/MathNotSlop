# Original question

Write $c(X_i\mid\Phi_n)$ for the Voronoi cell of a nucleus $X_i$ in a Poisson process $\Phi_n$ of intensity $n f(x)\,dx$, and $|\cdot|$ for Lebesgue volume. The publisher’s abstract of Khmaladze and Toronjadze (Khmaladze and Toronjadze 2001) asks:

> For all bounded measurable $B\subset\mathbb R^d$, does almost-sure convergence $\sum_{X_i\in B}|c(X_i\mid\Phi_n)|\to|B|$ require $f>0$ almost everywhere? *Khmaladze and Toronjadze (2001), publisher’s abstract (Khmaladze and Toronjadze 2001); paraphrased.*

They treat $d=1$. The later accounts of Penrose (Penrose 2007, sec. 5.1) and Reitzner, Spodarev and Zaporozhets (Reitzner, Spodarev, and Zaporozhets 2012, sec. 1) explicitly discuss reconstruction in symmetric difference. For the law to hold for every fixed $B$, the necessity of positivity follows by choosing a set of positive volume where $f=0$. We prove sufficiency in the stronger symmetric-difference form.

# Exponential deviations



**Theorem 1**. *Let $d\ge1$ and let $f$ be nonnegative and locally integrable on $\mathbb R^d$, with $f>0$ almost everywhere. For $t>0$, let $B_t$ be the union of the cells whose nuclei in a Poisson process of intensity $t f(x)\,dx$ lie in a fixed bounded measurable set $B$. For each $\epsilon>0$ there exist $c,C>0$ such that, for all sufficiently large $t$, $$\mathbb P(|B_t\triangle B|>\epsilon)\le C e^{-ct}.$$ Thus $|B_n\triangle B|\to0$ almost surely for any joint coupling of the integer-indexed processes. In the increasing space-time Poisson coupling the limit also holds along all real $t\to\infty$. On a unit cube the same exponential deviation bound holds for clipped cells formed by $n$ independent nuclei with density $f>0$ almost everywhere on the cube.*



Label every nucleus by $\mathbf1_B$. The nearest nucleus determines membership in $B_t$ outside the null set of ties. The union is empty if $B$ contains no nuclei. By absolute continuity, a Borel representative of $B$ has the same error volume almost surely.

#### Restricting to a fixed window.

Choose $R\ge1$ with $B\subset B(0,R)$. Select finitely many unit vectors $v_i$ so that each unit vector $u$ has $u\cdot v_i\ge1-1/[4(R+2)]$ for some $i$. Place a guard ball of radius $1/4$ about each $(R+2)v_i$. All guard balls have positive intensity mass before multiplication by $t$, so the probability that any is empty is at most $C_0e^{-c_0t}$. If all are occupied, for each $u$ a guard nucleus $y$ has $u\cdot y\ge R+3/2$ and $|y|\le R+3$. Writing $x=su$ gives $$|x-y|^2-(s-R)^2\le -3s+(R+3)^2-R^2<0$$ for $s$ larger than a fixed $M>R$. Every nucleus in $B$ is at distance at least $s-R$ from $x$. Thus on the guard event $B_t$ is contained in the fixed cube $K=[-M,M]^d$. For the clipped model, take $K$ to be the observation cube without any guard.

#### Localizing the error.

For a constant $b>0$, set $r=b t^{-1/d}$ and put $I_t(x)=1$ when the ball $B(x,r)$ is empty or its nearest nucleus to $x$ has the wrong label for $x$. Otherwise put $I_t(x)=0$. This convention bounds the true label error from above and makes $I_t(x)$ depend only on this ball. At almost every $x\in K$, differentiation of $f$ and $f\mathbf1_B$ gives $$\begin{aligned}
 t\int_{B(x,r)} f(y)\,dy &\longrightarrow v_d b^d f(x),\\
 t\int_{B(x,r)} f(y)|\mathbf1_B(y)-\mathbf1_B(x)|\,dy
 &\longrightarrow0,
\end{aligned}$$ where $v_d$ is the volume of the unit ball. The empty-ball probability is the exponential of minus the first integral with its factor $t$. If the nearest nucleus in a nonempty ball is wrong, the ball contains at least one wrong nucleus, so the second integral bounds this probability. Consequently, for $Z_t=\int_K I_t(x)\,dx$, $$\limsup_{t\to\infty}\mathbb E Z_t
 \le \int_K e^{-v_d b^d f(x)}\,dx .$$ Choose $b$ so large that the last integral is less than $\epsilon/4$, using positivity almost everywhere. This $b$ is now fixed. For sufficiently large $t$, $\mathbb E Z_t\le\epsilon/2$. The argument on the cube with $n$ independent points is identical with $t=n$: the empty-ball probability is at most the exponential bound above, and the expected count of wrong nuclei has the same formula.

#### Concentration.

Divide space into half-open grid cubes of side $r$. For $r\le1$, only $O_K(r^{-d})$ restrictions of the Poisson process determine $Z_t$, and those restrictions are independent. Changing one of them can change $I_t(x)$ only within distance $r$ of its cube, a region of volume at most $3^d r^d$. Thus the sum of the squared bounded differences is $O_K(r^d)=O_{K,b}(t^{-1})$. McDiarmid’s inequality (McDiarmid 1989) gives $\mathbb P(Z_t>\epsilon)\le e^{-ct}$. In the independent sample model, changing one nucleus affects at most two balls of radius $r$, so the sum of squares is at most $n(2v_d r^d)^2=O_b(n^{-1})$, with the same conclusion. Adding guard failure in the whole-space model proves the stated bound.

# Almost-sure limits and scope

For integer intensities the exponential bounds and Borel–Cantelli give the almost-sure limit, with no restriction on the dependence between processes. The Voronoi cells overlap only on null sets, so this also proves convergence of the sum of their volumes. If the zero set of $f$ has positive measure, a bounded positive-volume subset of it has no nuclei almost surely for all integer $n$, proving necessity for the universal strong law.

For the increasing space-time coupling, choose $b$ as in the proof for tolerance $\epsilon/2$. Almost surely, for all sufficiently large integer $n$, the guards are occupied and $Z_n\le\epsilon/2$. Across $[n,n+1]$, a point with $I_n(x)=0$ can be relabelled only if a new nucleus falls within radius $r_n=b n^{-1/d}$ of it. Let $J_n$ count the new nuclei in the fixed $1$-neighborhood of $K$ during this unit time interval. The $J_n$ have a fixed Poisson marginal with finite mean, so an exponential-moment bound gives $J_n=O(\log n)$ almost surely. For every $t\in[n,n+1]$, the error volume is at most $Z_n+v_d r_n^dJ_n$ since the guards remain occupied. The additional term tends to zero. Intersecting these events for a sequence $\epsilon\downarrow0$ proves the real-time convergence. The probability-one event is for each fixed $B$, not simultaneous over all measurable sets.

# Related Work

Penrose (Penrose 2007, Theorem 5.1) proves almost-sure convergence for arbitrary Borel sets in a unit cube when the sampling density is bounded away from zero. Reitzner, Spodarev and Zaporozhets (Reitzner, Spodarev, and Zaporozhets 2012) analyze exact mean asymptotics for homogeneous input and sets of finite perimeter. Heveling and Reitzner (Heveling and Reitzner 2009, Theorem 2) use cube-wise bounded differences for homogeneous Poisson input and convex bodies. Here empty balls are charged as errors rather than excluded by a covering event. This allows localization at the scale $b t^{-1/d}$ under pointwise positivity alone.

# AI Usage

OpenAI Dot developed the local error bound, concentration proof and space-time coupling extension, and compared the hypotheses with the original question and earlier strong laws.

# AI Reviewers

An independent OpenAI reviewer checked the guard, differentiation, concentration, coupling, necessity and prior results.





Heveling, Matthias, and Matthias Reitzner. 2009. “Poisson–Voronoi Approximation.” *Annals of Applied Probability* 19 (2): 719–36. <https://doi.org/10.1214/08-AAP561>.





Khmaladze, Estate, and N. Toronjadze. 2001. “On the Almost Sure Coverage Property of Voronoi Tessellation: The $\mathbb R^1$ Case.” *Advances in Applied Probability* 33 (4): 756–64. <https://doi.org/10.1239/aap/1011994027>.





McDiarmid, Colin. 1989. “On the Method of Bounded Differences.” In *Surveys in Combinatorics, 1989*, edited by J. Siemons, 148–88. Cambridge University Press. <https://doi.org/10.1017/CBO9781107359949.008>.





Penrose, Mathew D. 2007. “Laws of Large Numbers in Stochastic Geometry with Statistical Applications.” *Bernoulli* 13 (4): 1124–50. <https://doi.org/10.3150/07-BEJ5167>.





Reitzner, Matthias, Evgeny Spodarev, and Dmitry Zaporozhets. 2012. “Set Reconstruction by Voronoi Cells.” *Advances in Applied Probability* 44 (4): 938–53. <https://www.uni-ulm.de/fileadmin/website_uni_ulm/mawi.inst.110/forschung/preprints/pvapprox.pdf>.




