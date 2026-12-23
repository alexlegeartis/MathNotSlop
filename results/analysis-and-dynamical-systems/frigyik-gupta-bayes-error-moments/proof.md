# The question

Frigyik and Gupta (Frigyik and Gupta 2012, final paragraph of §VI) ask:

> *Given constraints on the first $n$ moments for each of the class-conditional distributions, how small could the Bayes error be?*

They suggest seeking discrete class laws with disjoint supports. This always works for nonsingular univariate moment data, but cannot always work: two classes with variance zero and identical mean have exactly the same observation. We characterize all the exceptions.

Write $p_i>0$ for the prior of class $i$, $1\le i\le G$, with $\sum_i p_i=1$. If its conditional law is $\nu_i$, put $\lambda=\sum_i p_i\nu_i$ and $\alpha_i=d(p_i\nu_i)/d\lambda$. The Bayes error is $$e=1-\int\max_i\alpha_i\,d\lambda.$$ At a common atom with weighted class masses $a=(a_i)$ the contribution is $L(a)=\sum_i a_i-\max_i a_i$. This function is coordinatewise nondecreasing. All given moment lists are assumed feasible.

# An attained minimum on the line

For class $i$ suppose the raw moments $m_{i,0}=1,\ldots,m_{i,n_i}$ on $\mathbb R$ are given. Set $k_i=\lfloor n_i/2\rfloor$ and let $D$ consist of the classes whose Hankel matrix $(m_{i,r+s})_{0\le r,s\le k_i}$ is singular.



**Theorem 1**. *Each $i\in D$ has a unique representing law $\eta_i$ with finite support. Put $a_i(x)=p_i\eta_i(\{x\})$ for $i\in D$ and $a_i(x)=0$ otherwise. Then $$\min e=\sum_{x\in\bigcup_{i\in D}\operatorname{supp}\eta_i}L(a(x)).$$ Finitely supported class laws attain the minimum.*





*Proof.* A null vector of a singular Hankel matrix gives a nonzero polynomial $q$ of degree at most $k_i$ with $\mathbb E q(X)^2=0$. Every representing measure is concentrated on its real roots; a Vandermonde system gives their unique weights. This is the familiar determinate boundary case of the truncated moment problem.

For a positive definite Hankel matrix, write $v(x)=(x,\ldots,x^n)$, suppressing the class index. For any dense set $A\subset\mathbb R$, the closures of $\operatorname{conv}v(A)$ and $\operatorname{conv}v(\mathbb R)$ agree. This closed convex set is full-dimensional by Vandermonde and contains the prescribed mean vector $b=\mathbb E v(X)$. Were $b$ on its boundary, a supporting hyperplane would give a nonconstant polynomial $h\ge0$ on $\mathbb R$ with degree at most $n$ and $\mathbb E h(X)=0$. Every real root has even multiplicity, so the support has at most $\lfloor n/2\rfloor$ points, contradicting positive definiteness. Thus $b$ belongs to the interior of $\operatorname{conv}v(A)$, since a convex set and its closure have the same interior. Carathéodory gives a representation with at most $n+1$ atoms in $A$. For $n=0$, one point suffices.

Choose the flexible classes in turn, deleting the forced supports and all previously chosen atoms. No new collision occurs. Conversely, adding other class masses cannot reduce the contribution of the forced ones at any point. ◻



For specified means $\mu_i$ and covariance matrices $\Sigma_i$ in any Euclidean dimension, the same formula holds with $D=\{i:\Sigma_i=0\}$ and $\eta_i=\delta_{\mu_i}$. Indeed a law of positive-rank covariance is supported in $\mu_i+\operatorname{ran}\Sigma_i$. In coordinates on that affine space the prescribed first and second moments also have a full-support Gaussian representative. Every nonzero nonnegative quadratic polynomial there has positive Gaussian integral. The preceding supporting-hyperplane argument applied to the vector of all distinct linear and quadratic monomials therefore permits deletion of any finite forbidden set.

# Which atoms matter in several variables?

Class $i$ may now prescribe the expected values $b_i$ of a finite vector $v_i$ of polynomial features on $\mathbb R^d$, including $1$, with finite absolute integrals. Define its *possible atoms* $S_i$ to be the points occurring with positive weight in at least one finite representing law. This set is the moment core variety (Blekherman and Fialkow 2020). Denote by $J_i$ its isolated points and put $J=\bigcup_i J_i$.



**Theorem 2**. *For each feasible tuple of laws, put $a_i(x)=p_i\nu_i(\{x\})$ if $x\in J_i$, and $a_i(x)=0$ otherwise. Then $$\inf e=\inf_{\nu_1,\ldots,\nu_G}\sum_{x\in J}L(a(x))
 =\min_{h:J\to\{1,\ldots,G\}}\sum_i p_i
       \inf_{\nu_i}\nu_i\bigl(\{x\in J_i:h(x)\ne i\}\bigr).$$ Here $J$ is finite, and each inner problem has finitely atomic representations preserving the masses in question. In particular, if no point is isolated for two different classes, zero error can be attained.*





*Proof.* Suppress the class index. By positive quadrature (Bayer and Teichmann 2006, Cor. 2), $x\in S$ exactly when $b$ is a convex combination of $v(x)$ with positive weight and finitely many further evaluation vectors; their number is uniformly bounded by Carathéodory. Thus $S$ is semialgebraic, and has only finitely many isolated points. Every representing law is concentrated on $S$: otherwise quadrature on $S$ and its complement separately gives a forbidden positive atom. Furthermore $b\in\operatorname{ri}\operatorname{conv}v(S)$. Indeed any supporting affine functional at $b$ would be constant on the evaluations at the atoms of every representation, hence on $v(S)$. A finite set of anchors in $S$ has evaluations whose convex hull contains a relative neighborhood of $b$: take representations of points $b\pm r e_j$ in an affine basis, for sufficiently small $r$. In affine dimension zero take one anchor.

Monotonicity of $L$ gives the lower bound. Quadrature, now including the indicators of the isolated singletons, reduces any chosen class laws to finite ones preserving all isolated masses. Replace every atom not in its own $J_i$ by an arbitrarily near point of $S_i$, keeping all replacements distinct across classes and outside $J$. Every neighborhood of a nonisolated atom permits infinitely many choices. Leave isolated atoms unchanged. The resulting laws have precisely the displayed collision error and moment vectors $b_i'$ arbitrarily close to $b_i$ in the correct affine hulls. Fix $0<\varepsilon<1$ and make the moves so small that $b_i+(1-\varepsilon)(b_i-b_i')/\varepsilon$ belongs to the anchor polytope. Mixing weight $1-\varepsilon$ of each perturbed law with weight $\varepsilon$ of that anchor law restores all moments. The classifier optimal for the perturbed laws now incurs error at most $1-\varepsilon$ times its old error plus $\varepsilon$. Let $\varepsilon\downarrow0$. Minimizing over the winning label at each point gives the second formula.

For the last assertion reserve each isolated atom for its own class. For each class in turn remove the other classes’ isolated points and previously used atoms not reserved for it. No removed point is isolated in its $S_i$, so the remaining evaluations have unchanged closed convex hull. Its relative interior still contains $b_i$, giving a finite exact representation. The resulting supports are pairwise disjoint. ◻



#### Exact attainment test.

If $v_i$ has $m_i$ entries, every attainable error has a witness with at most $1+\sum_i m_i$ common observation nodes. Apply positive quadrature to all scalar entries of $\alpha_i v_i$ and to $\max_i\alpha_i$, on a full-measure set where the posterior is defined. The atomic weighted mass at node $x_l$ is its quadrature weight times $\alpha_i(x_l)$; equal nodes can be merged because their posteriors agree. Conversely the possible errors are precisely $1-\sum_l\max_i w_{il}$ for distinct nodes $x_l$ and nonnegative masses with $\sum_l w_{il}v_i(x_l)=p_i b_i$. This is a finite semialgebraic description, including endpoint attainment, and admits quantifier elimination for algebraic data. No efficiency guarantee is intended. Classwise convex interpolation preserves the constraints and varies error continuously in total variation, so the attainable set is an interval.

# Companion: the worst error for given covariances

Set $z(x)=(1,x)^\top$ in augmented-coordinate notation and $M_i=p_i\mathbb E_{\nu_i}[zz^\top]$. Thus $M_i$ records the prior, mean and covariance. Index symmetric $(d+1)$-square matrices $Q_S$ by subsets $S$ of the class set with $|S|\ge2$.



**Theorem 3**. *The supremum of the attainable Bayes errors is the *maximum* in the finite semidefinite program $$\max\ \sum_{|S|\ge2}(|S|-1)(Q_S)_{00},
 \qquad Q_S\succeq0,\quad\sum_{S\ni i}Q_S\preceq M_i .$$ The risk supremum itself is attained precisely when an optimal decomposition exists in which each zero-mass block, including each singleton residual, is zero.*





*Proof.* For $S\ne\varnothing$ let $\beta_S(x)$ be the length of the set of thresholds $t\in(0,1]$ for which $\{i:\alpha_i(x)\ge t\}=S$. Then $\sum_{S\ni i}\beta_S=\alpha_i$ and $\sum_S\beta_S=\max_i\alpha_i$. Integrate $\beta_Szz^\top$ to obtain feasible blocks, with singleton blocks as residuals. The objective equals the actual error. The matrix feasible set is compact since each block is bounded above by each incident $M_i$.

Conversely every positive semidefinite block with positive mass (top-left entry) is realized by a finite measure: normalize it, then realize its Schur-complement covariance by symmetric pairs in eigendirections. Delete zero-mass nonsingleton blocks, then scale the others by $1-\varepsilon$. Each singleton residual now has mass at least $\varepsilon p_i$ and is positive semidefinite. Realize all blocks, giving the same measure to all weighted classes in its index set. The sum of the measures over distinct layers dominates each class and hence their pointwise maximum. Thus the error is at least the scaled objective. Let $\varepsilon\downarrow0$. The same argument without scaling proves sufficiency of the endpoint criterion; the threshold decomposition proves necessity. ◻



For two classes a common weighted mass $0<c<\min_i p_i$ is possible exactly when the two ellipsoids $$\mu_i+\sqrt{(p_i-c)/c}\,\Sigma_i^{1/2}B_2$$ intersect. A common block with mean $z$ dominates the block for $c\delta_z$. The latter leaves positive semidefinite residuals precisely if $(z-\mu_i)(z-\mu_i)^\top\preceq (p_i-c)\Sigma_i/c$, equivalent to the ellipsoid condition also for singular $\Sigma_i$. Both residual masses are positive. At equal priors define $\kappa$ as the gauge of $\mu_1-\mu_2$ in $\Sigma_1^{1/2}B_2+\Sigma_2^{1/2}B_2$. The sharp infimum of total variation is therefore $\kappa^2/(1+\kappa^2)$, interpreted as $1$ when $\kappa=\infty$. Equal means but unequal covariances give infimum zero without attainment.

# Related Work

Frigyik and Gupta (Frigyik and Gupta 2012) bound the worst error and ask separately about its minimum. We use classical truncated-moment and positive cubature theory (Bayer and Teichmann 2006; Blekherman and Fialkow 2020). Nishiyama (Nishiyama 2022) already gives the sharp real-line, equal-prior minimum-TV formula, which concerns the opposite extreme from the question. Lanckriet et al. (Lanckriet et al. 2002) use the same ellipsoid contact geometry for a robust linear classifier with a different criterion. Mazuelas et al. (Mazuelas, Romero, and Grünwald 2023) use label-subset constraints for minimax classification with bounded moment features; here the primal blocks represent unbounded quadratic features and handle singular endpoint behavior. No general minimax principle is claimed.

# AI Usage

OpenAI Dot developed the support-avoidance argument, the isolated-atom characterization, the posterior quadrature and the subset-moment program, checked their relationship to the literature, and drafted this note.

# AI Reviewers

An independent OpenAI Dot review checked the source question, Hankel dichotomy, arbitrary-dimensional isolated-atom argument, exact posterior quadrature, and the distinction between the program maximum and an attained Bayes error. No human or proof-assistant verification is claimed.





Bayer, Christian, and Josef Teichmann. 2006. “The Proof of Tchakaloff’s Theorem.” *Proceedings of the American Mathematical Society* 134: 3035–40. <https://doi.org/10.1090/S0002-9939-06-08249-9>.





Blekherman, Grigoriy, and Lawrence Fialkow. 2020. “The Core Variety and Representing Measures in the Truncated Moment Problem.” *Journal of Operator Theory* 84. <https://arxiv.org/abs/1804.04276>.





Frigyik, Bela A., and Maya R. Gupta. 2012. “Bounds on the Bayes Error Given Moments.” *IEEE Transactions on Information Theory* 58 (6): 3606–12. <https://doi.org/10.1109/TIT.2012.2187634>.





Lanckriet, Gert R. G., Laurent El Ghaoui, Chiranjib Bhattacharyya, and Michael I. Jordan. 2002. “A Robust Minimax Approach to Classification.” *Journal of Machine Learning Research* 3: 555–82. <https://jmlr.org/papers/v3/lanckriet02a.html>.





Mazuelas, Santiago, Mauricio Romero, and Peter D. Grünwald. 2023. “Minimax Risk Classifiers with 0–1 Loss.” *Journal of Machine Learning Research* 24. <https://jmlr.org/papers/v24/22-0339.html>.





Nishiyama, Tomohiro. 2022. “Lower Bounds for the Total Variation Distance Given Means and Variances of Distributions.” <https://arxiv.org/abs/2212.05820>.




