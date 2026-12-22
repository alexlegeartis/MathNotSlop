# Original questions

In the model of (Frongillo, Chen, and Kash 2014, 2015), several agents see private samples from one unknown parameter. The prior is common knowledge. The aim is to use scored predictive reports to recover the posterior predictive law obtained by pooling all agents’ data. The authors ask:

> Does a single predictive sample suffice for optimal aggregation exactly when $|\mathcal X|>\dim\phi+1$ for a minimal statistic $\phi$? Do the two reports $\mathbb E\phi(X_1)$ and $\mathbb E[\phi(X_1)\phi(X_2)^\top]$ always suffice? *[Frongillo, Chen, and Kash, §5, Conjectures 1 and 2 (2014)](https://arxiv.org/pdf/1410.0375v1#page=6); [AAAI version (2015)](https://econcs.seas.harvard.edu/sites/g/files/omnuum6346/files/econcs/files/frongillo_aaai15.pdf#page=7)*

Here $X_1,X_2$ are fresh draws, independent given the same latent parameter. Both questions already appear in the 2014 preprint; the 2015 formulation of the first explicitly requires minimality. Our second counterexample concerns the two stipulated reports, not the entire joint predictive law of $X_1,X_2$.

# A four-outcome counterexample

Take $\mathcal X=\{0,1\}^2$ with $\phi(x)=x$, the full family of two independent Bernoulli bits. Its statistic is injective and minimal, and $4>2+1$. Begin with independent uniform priors on the two bit probabilities. One agent observes either the pair $(0,0),(1,1)$ or two copies of that pair. In both cases the single-draw prediction is a pair of independent fair bits: the posterior bit probabilities are independent and both have mean $1/2$. The other agent observes $(1,1)$ in both cases. The two pooled bit means are respectively $(3/5,3/5)$ and $(4/7,4/7)$. A score based on one draw can elicit no distinction between identical single-draw predictions (Frongillo, Chen, and Kash 2014, Lemma 1). Thus the proposed dimension criterion is not sufficient.

# Two feature moments can agree

For an integer $d\ge2$, let $s=d^{-3/4}$, $r^2=ds^2=d^{-1/2}$, and $\kappa=\log 2+1/2$. Use the finite feature set $$\{0,\pm e_i:1\le i\le d\}
     \ \cup\ \{s\sigma:\sigma\in\{-1,1\}^{d}\}.$$ It affinely spans $\mathbb R^d$, so the identity statistic is minimal. Give weight 1 to zero and the axis points, and weight $e^{-\kappa d}$ to each cube point. The log partition $A$ splits as $$\begin{split}
 A_0(\theta)&=\log\!\left(1+2\sum_i\cosh\theta_i\right),\\
 A_1(\theta)&=-\kappa d+\sum_i\log(2\cosh(s\theta_i)),\\
 A(\theta)&=\log(e^{A_0(\theta)}+e^{A_1(\theta)}).
 \end{split}$$ Write $\mu=\nabla A$, $b=e^{A_1-A}$, and $p_0=e^{-A}$; $b,p_0$ are respectively the cube and zero probabilities. Let $\mathbb E_n$ denote expectation under the centered conjugate posterior proportional to $e^{-nA(\theta)}d\theta$, for $n>0$, and put $T_d(n)=\mathbb E_n\|\mu\|^2$. Signed permutations give $\mathbb E_n\mu=0$ and $\mathbb E_n[\mu\mu^\top]=T_d(n)I/d$. These are the two stipulated reports, since the fresh draws are independent given $\theta$.

We have $A\ge\|\theta\|_\infty$, while $\mu$ and its first derivatives are bounded. Integrating the divergences of $\mu e^{-nA}$ and $\theta e^{-nA}$ over expanding boxes gives $$nT_d(n)=\mathbb E_n\Delta A,\qquad
 d=n\mathbb E_n[\theta\cdot\mu].$$ The Hessian of $A$ is the conditional feature covariance, and so $$\label{eq:trace}
 T_d(n)=\frac{1-(1-r^2)\mathbb E_n b-\mathbb E_n p_0}{n+1},
 \qquad 0\le p_0\le\frac{1}{2d+1}.$$

#### Precision 1.

Use the reference law $Q_d$ proportional to $e^{-A_1}d\theta$. Then $U_i=s\theta_i$ are independent with density $1/(\pi\cosh u)$. If $V=\log(2\cosh U)$, the substitution $t=\arctan(\sinh U)$ makes $t$ uniform on $(-\pi/2,\pi/2)$. The integral of $\log\cos t$ on $(0,\pi/2)$ is $-(\pi/2)\log 2$, hence $\mathbb EV=2\log2$. The law of large numbers gives $A_1/d\to \log 2-1/2>0$ in $Q_d$-probability. The tails of $U_i$ give $\max_i |U_i|=O_{\mathbb P}(\log d)$, hence $$A_0\le \log(2d+1)+s^{-1}\max_i|U_i|=o_{\mathbb P}(d).$$ Thus $b\to1$ in $Q_d$-probability. The actual precision-1 density relative to $Q_d$ is $b/\mathbb E_{Q_d}b$; therefore $\mathbb E_1 b=\mathbb E_{Q_d}b^2/\mathbb E_{Q_d}b\to1$. By (1), $T_d(1)\to0$.

#### Precision 3.

Both dot derivatives $\theta\cdot\nabla A_j$ are nonnegative. By convexity of $\log\cosh$, $$\theta\cdot\nabla A_1
    =\sum_i U_i\tanh U_i\ge A_1+d/2.$$ On $G=\{A_1\ge-d/12\}$ the last bound is at least $5d/12$; off $G$, $b\le e^{-d/12}$ since $A_0\ge0$. Using $\mu=(1-b)\nabla A_0+b\nabla A_1$ gives $d=3\mathbb E_3[\theta\cdot\mu]\ge (5d/4)\mathbb E_3[b1_G]$. Thus $\mathbb E_3 b\le4/5+e^{-d/12}$, and (1) gives $\liminf_d T_d(3)\ge1/20$.

#### Equal moments and unequal pooled predictions.

Fix one finite $d$ for which $T_d(1)<T_d(3)$. At this fixed $d$, $T_d$ is continuous on $n>0$ by dominated convergence. As $n\to\infty$ the conjugate laws concentrate at the unique minimizer $0$ of the strictly convex, coercive $A$. Indeed, if $c>0$ is the gap in $A$ outside a neighborhood of $0$, compare the integral there of $e^{-n(A-A(0))}$, bounded by $e^{-(n-1)c}\int e^{-(A-A(0))}$, with its integral on a ball where $A-A(0)\le c/2$. Since $\mu(0)=0$, $T_d(n)\to0$. The sequence at $n=1,3,5,\ldots$ first increases but cannot remain nondecreasing. By continuity there exists $n_*>1$ such that $T_d(n_*)=T_d(n_*+2)$.

Take the common conjugate prior $(\nu_0,n_0)=(0,n_*-1)$, where observing $x$ adds $(x,1)$ to the parameters. One agent sees either $\{0\}$ or $\{0,e_1,-e_1\}$; both histories have positive probability and produce exactly the same two reports. Another agent observes $e_1$ in both cases. The pooled parameters are $(e_1,n_*+1)$ and $(e_1,n_*+3)$. For these two posteriors, integrating $\nabla e^{\nu\cdot\theta-nA(\theta)}$ gives $\mathbb E\mu=\nu/n$; the exponential boundary decay follows from $|\nu\cdot\theta|\le\|\theta\|_\infty$ and $n>1$. Hence the pooled means differ and the proposed two reports cannot yield the pooled predictive law.

# A repair using one scalar

For a full finite-support minimal family of positive weights with conjugate precision $n>0$, set $$m=\mathbb E\phi(X_1),\qquad S=\mathbb E\|\phi(X_1)\|^2,\qquad
 C=\mathbb E\langle\phi(X_1),\phi(X_2)\rangle.$$ For a proper conjugate posterior, $\nu/n$ lies in the interior of the convex hull of feature values. Otherwise a supporting or separating direction makes the posterior density bounded below on a half-cylinder of fixed width. Interiority gives exponential decay in every direction, using $A(\theta)\ge
\max_x\theta\cdot\phi(x)+\min_x\log w_x$. Gradient integration gives $m=\mathbb E\mu=\nu/n$. Integrating the divergence of $(\mu-m)e^{\nu\cdot\theta-nA(\theta)}$ now gives $$S-C=\mathbb E\Delta A
     =n\mathbb E\|\mu-m\|^2
     =n(C-\|m\|^2).$$ Here $C-\|m\|^2>0$ since strict convexity makes $\mu$ nonconstant and the posterior has full support. Thus $m,S,C$ recover $n$ and $\nu$ exactly. Adding the first-sample square norm suffices, and the cross report can then be reduced to its trace. This gives a sufficient mechanism in this finite setting; it does not assert such a repair on general parameter domains with finite boundary.

# Related work

The conjugate updating, the first-moment identity, and the single-sample information constraint are from Frongillo, Chen, and Kash (Frongillo, Chen, and Kash 2014, 2015) (see also Diaconis and Ylvisaker (Diaconis and Ylvisaker 1979) for conjugate priors). In the authors’ categorical two-draw mechanism, $S=1$ is known without elicitation, and $C$ is the probability of a repeated category. The repair above extends that algebra to general finite support. The second counterexample uses the different feature radii of the cube and axis points to make the trace of the conjugate predictive cross moment nonmonotone in precision.

# AI Usage

An OpenAI research agent found the two counterexamples, proved the trace estimates by integration by parts and obtained the corrected scalar-moment mechanism. It also checked the historical formulations and prepared the note. No simulation or formal proof assistant is needed.

# AI Reviewers

An independent OpenAI research agent reviewed both conjecture refutations and the finite-support repair, including the partition estimates, exact precision collision, feasibility of the observation histories, and the reconstruction identity.





Diaconis, Persi, and Donald Ylvisaker. 1979. “Conjugate Priors for Exponential Families.” *The Annals of Statistics* 7 (2): 269–81. <https://doi.org/10.1214/aos/1176344611>.





Frongillo, Rafael M., Yiling Chen, and Ian A. Kash. 2014. “Elicitation for Aggregation.” <https://arxiv.org/abs/1410.0375v1>. <https://arxiv.org/abs/1410.0375v1>.





———. 2015. “Elicitation for Aggregation.” In *Proceedings of the AAAI Conference on Artificial Intelligence*, 29:900–906. 1. <https://doi.org/10.1609/aaai.v29i1.9315>.




