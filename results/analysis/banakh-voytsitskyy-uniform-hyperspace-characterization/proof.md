# Question and characterization

Write $H=2^X$, with metric $\min\{1,d_H\}$; the untruncated Hausdorff distance can be infinite. We assume $X\ne\varnothing$.

> *“Characterize metric spaces whose hyperspace is an absolute (neighborhood) uniform retract.”* *Banakh and Voytsitskyy, Problem 1, p. 6 of the 2005 preprint (Banakh and Voytsitskyy 2007).*

An absolute neighborhood uniform retract (ANUR) admits a uniformly continuous retraction from a fixed-width tube around each isometric copy in a metric space; for an absolute uniform retract (AUR) the retraction must be defined on the entire ambient space. We distinguish quantification over closed copies from quantification over arbitrary copies, the literal wording on p. 4 of (Banakh and Voytsitskyy 2007).

An $\eta$-chain is a finite sequence with successive distances less than $\eta$; its length counts steps. Consider two conditions on $X$:

- For each $\varepsilon>0$ there is $\delta>0$ such that, for each $\eta>0$, some $m$ suffices to join every pair at distance less than $\delta$ by an $\eta$-chain of at most $m$ steps and diameter less than $\varepsilon$.

- For each $\eta>0$, some $m$ suffices to join every pair in $X$ by an $\eta$-chain of at most $m$ steps.



**Theorem 1**. *For closed isometric copies, $H$ is an ANUR if and only if (L) holds, and an AUR if and only if (L) and (G) hold. For arbitrary isometric copies, add completeness of $X$ in each characterization.*



# Radial control from weak convexification

By the weak convexification theorem of Banakh and Voytsitskyy (Banakh and Voytsitskyy 2007, Theorem 1 and Lemma 5), (L) gives a uniformly equivalent metric $p$ on $X$, a constant $c>0$ separating distinct chain components, and a modulus $\omega$ such that in each component $$p(x,a)<\omega(u+v)\quad\Longrightarrow\quad
 \exists z:\ p(a,z)<\omega(u),\quad p(z,x)<\omega(v)
 \qquad(u,v>0).$$ In their theorem the modulus can be chosen to be the required concave majorant plus the identity. Thus $\omega$ may be taken to be an increasing homeomorphism of $[0,\infty)$ onto itself. Uniformly equivalent base metrics give the same Hausdorff uniformity, by transferring the defining small-distance inclusions in both directions. Write $p_H$ for the untruncated Hausdorff distance and $N_r(A)=\{x:p(x,A)\le r\}$.



**Lemma 1**. *For $0\le r\le R<c$ and $A\in H$, $$p_H(N_R(A),N_r(A))\le
 \omega\big(\omega^{-1}(R)-\omega^{-1}(r)\big).$$ If there is only one chain component, the bound holds without $R<c$.*





*Proof.* For $r=0$ use $N_0(A)=A$. Otherwise fix $x\in N_R(A)$, and for small $h>0$ choose $a\in A$ with $p(x,a)<\omega(\omega^{-1}(R)+h)$, still below $c$ if necessary. Split at $u=\omega^{-1}(r)$, $v=\omega^{-1}(R)+h-u$. The intermediate point lies in $N_r(A)$. Let $h$ decrease to zero; the reverse inclusion is automatic. ◻



# Uniform extension on a tube

Let $D$ be a nonempty closed subset of a metric space $(M,d)$ and let $f:D\to H$ be uniformly continuous. Choose $s_0>0$ and a continuous nondecreasing $\theta:[0,6s_0]\to[0,\infty)$, zero at zero and positive elsewhere, such that $$p_H(f(a),f(b))\le\theta(d(a,b))\quad(d(a,b)\le 6s_0),
 \qquad 2\theta(6s_0)<c/2 .$$ Indeed, at small scales the untruncated modulus is finite and tends to zero; bound it by piecewise linear interpolation of a dyadic sequence of upper bounds, then decrease $s_0$.

Set $F=f$ on $D$. For $0<s=d(y,D)<s_0$, put $$\begin{split}
 r_y(a)&=2\theta(6s)\min\{1,\,3-d(y,a)/s\}\qquad(d(y,a)\le3s),\\
 F(y)&=\overline{\bigcup_{a\in D:\ d(y,a)\le3s}N_{r_y(a)}(f(a))}^{\,X}.
\end{split}$$ Choose $a_y\in D$ with $d(y,a_y)<3s/2$. Its radius is $2\theta(6s)$; every eligible label $a$ has $d(a,a_y)<9s/2$. Consequently $p_H(F(y),f(a_y))\le3\theta(6s)$.

Consider pairs $y,z$ whose distances $h=d(y,z)$ tend to zero; write $t=d(z,D)$, so $|s-t|\le h$. If $s,t\to0$, the last bound and $d(a_y,a_z)\le3(s+t)/2+h$ suffice, using $a_y=y$ for $y\in D$. On a subsequence with $s,t\ge\sigma>0$, common labels have radii differing by $o(1)$ uniformly, by uniform continuity of the scalar formula on this bounded band. The lemma controls their Hausdorff distances uniformly.

A label $a$ eligible at $y$ but not at $z$ satisfies $d(y,a)>3s-4h$, so $r_y(a)=o(1)$ uniformly. Choose $b\in D$ with $d(z,b)<3t/2$. Then $d(a,b)\le9t/2+4h\le 6t$ for small $h$; the radius of $b$ at $z$ is $2\theta(6t)$. Since $\theta(6t)\ge\theta(6\sigma)>0$, for all sufficiently small $h$, $$N_{r_y(a)}(f(a))\subseteq N_{2\theta(6t)}(f(b))\subseteq F(z).$$ Reverse the roles and take unions and closures. Every subsequence has a further subsequence of one of these two types, proving uniform continuity. Taking $f$ to be the identity on a closed copy gives the neighborhood retraction.

# Global extension and necessity

Assume also (G), which is invariant under uniform equivalence. There is only one chain component, and $L=\operatorname{diam}_p X<\infty$ by (G) with mesh one. Thus $\Gamma(A,v)=N_{vL}(A)$, $0\le v\le1$, is a uniformly continuous contraction to $X$. To see joint uniformity, $p_H(A,B)\le e$ gives $N_r(A)\subseteq N_{r+e}(B)$; apply the lemma with no restriction on radii and use uniform continuity on compact radius intervals. The case $L=0$ is immediate. Extend $F$ globally by using $F(y)$ for $s\le s_0/2$, then $\Gamma(F(y),2s/s_0-1)$ for $s_0/2<s<s_0$, then $X$. Uniformity at the outer boundary follows from uniform convergence $\Gamma(A,v)\to X$ as $v\to1$.

Conversely, embed the bounded metric space $H$ as a closed isometric subset of a normed linear space by the Arens–Eells embedding (one may use an incomplete ambient normed space, as in (Banakh and Voytsitskyy 2007, 4)). In a uniform tube interpolate nearby singleton endpoints by straight segments, then retract. For each requested $\varepsilon$, choose the endpoint distance small enough that the whole segment lies in the tube and the retracted path stays at Hausdorff distance less than $\min(1/2,\varepsilon/3)$ of the first singleton. The segments have speed at most one; uniform continuity gives a common finite subdivision with successive images at Hausdorff distance less than $\min(1/2,\eta/2)$. Pick points in the successive images, beginning and ending at the prescribed singletons and moving less than $\eta$ each time. This gives (L). A global retraction works for every segment of speed at most one regardless of its endpoints, giving (G) without a diameter constraint.

Finally, if nonclosed isometric copies are allowed, test the dense copy of $H$ in its completion. A uniform tube contains the completion, and a retraction fixing a dense set must be the identity. Completeness of $H$ is equivalent to that of $X$: incompleteness is detected by Cauchy sequences of singletons; in a complete $X$ the standard summable-subsequence proof for Hausdorff Cauchy sequences applies also to unbounded closed sets, since all sufficiently late pairwise Hausdorff distances are finite. In the complete case all isometric copies are closed.

# Related Work

Kurihara, Sakai and Yaguchi (Kurihara, Sakai, and Yaguchi 2005) and Banakh and Voytsitskyy (Banakh and Voytsitskyy 2007) obtained uniform retract results in Michael’s weaker sense: the retraction is controlled at the embedded hyperspace. The latter authors characterized ordinary ANR/AR by (L) and (L)+(G). The extension above controls the retraction at *every* pair of nearby domain points. Our theorem concerns the full hyperspace with truncated Hausdorff distance, not just its bounded members with untruncated Hausdorff metric. It does not settle the separate almost-convex remetrization question.

# AI Usage

OpenAI Dot developed the tapered extension and its absorption argument, investigated the literature, and drafted the proof. Weak convexification is the cited input. No formal verification is claimed.

# AI Reviewers

A second OpenAI Dot agent independently checked the original definitions, radial estimate, disappearing-label argument, global contraction, and the two completeness conventions.





Banakh, Taras, and Roman Voytsitskyy. 2007. “Characterizing Metric Spaces Whose Hyperspaces Are Absolute Neighborhood Retracts.” *Topology and Its Applications* 154 (10): 2009–25. <https://doi.org/10.1016/j.topol.2006.02.009>.





Kurihara, Masayuki, Katsuro Sakai, and Masato Yaguchi. 2005. “Hyperspaces with the Hausdorff Metric and Uniform ANR’s.” *Journal of the Mathematical Society of Japan* 57 (2): 523–35. <https://doi.org/10.2969/jmsj/1158242069>.




