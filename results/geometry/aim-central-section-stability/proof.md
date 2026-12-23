# The question

Write $F_K(\theta)=|K\cap\theta^\perp|_{d-1}/|K|_d$, where $\theta$ is a unit vector. The 2013 AIM workshop problem list asks in §10(2) whether, for centrally symmetric isotropic polytopes with at most $d^t$ facets, the bound $\|F_P-F_Q\|_\infty\le d^{-t'}$ forces $d_H(P,Q)\le 1/10$ for some exponent $t'$ depending only on $t$ (American Institute of Mathematics 2013, 6). This is the section-stability question, not the exact moment-identification question of §10(1).



**Theorem 1**. *For all sufficiently large $d$, there are such polytopes $P,Q'$ with at most $2d+2$ facets, with $d_H(P,Q')>1/4$, and with $$\|F_P-F_{Q'}\|_\infty
       \le \exp\bigl[-\tfrac12 d\log d+O(d)\bigr].$$ This holds both for covariance $I$ and for unit volume with scalar covariance.*



# Two small caps

Set $a=\sqrt3$ for the covariance-$I$ convention and $a=1/2$ for unit volume. Let $P=[-a,a]^d$, $u=d^{-1/2}(1,\ldots,1)$, and $c=1/3$. Clip two opposite corners: $$Q=P\cap\{x:|\langle u,x\rangle|\le a\sqrt d-c\}.$$ This adds at most two facets and preserves origin symmetry. We have $\tfrac12 P\subset Q\subset P$ for large $d$, and $h_P(u)-h_Q(u)=c$, by the intersection of the clipping plane with the diagonal ray. In the positive cap the variables $y_i=a-x_i$ satisfy $y_i\ge0$, $\sum y_i<c\sqrt d$. Consequently the removed volume fraction $\eta=|P\setminus
Q|_d/|P|_d$ is at most $$\eta_d=\frac{2(c\sqrt d)^d}{d!(2a)^d}.$$ For a unit normal $\theta$ choose a coordinate $i$ with $|\theta_i|\ge d^{-1/2}$. On $\theta^\perp$, deleting that coordinate has $(d-1)$-Jacobian $|\theta_i|$. The projected cap slice lies in the same nonnegative simplex constraint in $d-1$ variables. Applying this to both caps gives $$\frac{|(P\setminus Q)\cap\theta^\perp|_{d-1}}{|P|_d}
   \le \delta_d=\frac{2\sqrt d(c\sqrt d)^{d-1}}
                 {(d-1)!(2a)^d}.$$ The same projection gives $F_P(\theta)\le\sqrt d/(2a)$, since the projected whole slice is in a $(d-1)$-cube of side $2a$. Subtracting the cap area and dividing by $1-\eta$ therefore gives $$\|F_P-F_Q\|_\infty
   \le\frac{\delta_d+\eta_d\sqrt d/(2a)}{1-\eta_d}.$$

# Restoring isotropy

The covariance of $P$ is $\Sigma_P=(a^2/3)I$. By symmetry both centroids vanish, so subtracting the removed second moment and renormalizing gives $$\|\Sigma_Q-\Sigma_P\|_{\mathrm{op}}\le
 \frac{\eta}{1-\eta}(a^2d+\|\Sigma_P\|_{\mathrm{op}}).$$ Here $a\sqrt d$ bounds all norms in $P$. The linear map $T=(a/\sqrt3)\Sigma_Q^{-1/2}$ gives covariance $\Sigma_P$ to $TQ$ and satisfies $\|T-I\|_{\mathrm{op}}=O(d\eta_d)$ by the scalar bound for the inverse square root near the fixed eigenvalue $a^2/3>0$. For $a=\sqrt3$ take $S=T$. For $a=1/2$ take $S=|TQ|_d^{-1/d}T$ so that the volume is one and the covariance remains scalar. Since $$|TQ|_d^{-1/d}=(\det T)^{-1/d}(1-\eta)^{-1/d}
              =1+O(d\eta_d)$$ in the second case, $S-I=O(d\eta_d)$ in both cases. The determinant estimate follows by summing the logs of the eigenvalues of $T$, all within $O(d\eta_d)$ of one. Set $Q'=SQ$.

On the unit sphere, $|h_{Q'}-h_Q|\le a\sqrt d\,\|S-I\|_{\mathrm{op}}$ by the circumradius bound. Thus $h_P(u)-h_{Q'}(u)\ge c-o(1)>1/4$. Also $h_Q\ge a/2$, so with $\varepsilon=2\sqrt d\,\|S-I\|_{\mathrm{op}}$ we have $(1-\varepsilon)Q\subset Q'\subset(1+\varepsilon)Q$. Comparing section areas and volumes separately, $$\frac{(1-\varepsilon)^{d-1}}{(1+\varepsilon)^d}F_Q
 \le F_{Q'}\le
 \frac{(1+\varepsilon)^{d-1}}{(1-\varepsilon)^d}F_Q.$$ Both prefactors are $1+O(d\varepsilon)$, since $d\varepsilon=o(1)$. Also $F_Q\le\sqrt d/[2a(1-\eta_d)]$. We obtain $\|F_P-F_{Q'}\|_\infty=O(\delta_d+d^3\eta_d)$. The factorial estimates for $\eta_d,\delta_d$ give the asserted decay. Linear normalization leaves the facet count unchanged.

#### Scope.

The bound contradicts every fixed polynomial precision exponent already for a quadratic facet allowance. Independently of computational time, the midpoint of the two section functions can be an admissible additive-error oracle for either polytope. Their $1/10$-Hausdorff balls are disjoint, so that oracle cannot identify a correct approximation in both cases.

The UnsolvedMath analysis of the same question (UnsolvedMath, n.d.) gives conditioned harmonic and fixed-dimensional stability, and a scaled-cube obstruction if isotropic is interpreted without fixing scale. It explicitly leaves the scale-normalized question open. Here the clipping construction works even after fixing scale under either convention. It does not contradict exact reconstruction from noiseless central-section data.

# AI Usage

OpenAI Dot developed the two-cap construction, derived the uniform projection and normalization estimates, checked the source and the conditional antecedent, and drafted the note. No computer certificate or formal proof language is used.

# AI Reviewers

An independent OpenAI reviewer checked the fixed-scale construction, uniform cap-slice estimates and isotropic perturbation argument.





American Institute of Mathematics. 2013. “List of Proposed Problems for the Workshop on Sections of Convex Bodies.” August 2013, §10(2), p. 6. <https://aimath.org/pastworkshops/sectionsconvexproblems.pdf#page=6>.





UnsolvedMath. n.d. “Explicit Conditioned Stability for Relative Central Sections.” Research notes for AIM-CONVEX_GEOMETRY-0010, v1.4. <https://www.unsolvedmath.com/problems/AIM-CONVEX_GEOMETRY-0010>.




