# Marginal window invariance does not imply mass-stationarity

## Original question

Last and Thorisson, *Invariant transports of stationary random measures and mass-stationarity*, Ann. Probab. 37 (2009), p. 811, Problem 7.4 ([source](https://arxiv.org/pdf/0906.2062#page=23)) ask whether the marginal condition
$$\int Q(dx)\int\lambda_C(dr)\int T_C(x,-r,ds)\mathbf1_A(\theta_s x)=Q(A)$$
> “holds for all $C$ as in Definition 6.1. Is $Q$ mass-stationary for $\xi$?”

The displayed equation transcribes Eq. (7.2). The source explicitly permits sigma-finite $Q$; mass-stationarity requires joint invariance of $(\theta_s x,s+r)$ with the final window position.

## Counterexample

Take $G=\Omega=\mathbb R^d$, $\theta_s x=x+s$, $Q$ Lebesgue measure, and $\xi_x(dt)=\exp(a\cdot(x+t))dt$ for nonzero $a$. The covariant measure is diffuse with smooth positive density and full support. For every relatively compact admissible $C$, if $r$ is uniform in $C$ and $s$ is drawn by normalizing $\xi_x$ on $C-r$, then $y=s+r$ has density proportional to $\exp(a\cdot y)$ on $C$, independent of $x,r$. Tonelli and Haar invariance prove Eq. (7.2) for every measurable $A$. But $a=e_1$, $A=C=[0,1]^d$ and $D=\{y:y_1>1/2\}\cap C$ give joint mass $\sqrt e/(1+\sqrt e)>1/2=(Q\otimes\lambda_C)(A\times D)$. Rotate a box for general nonzero $a$. Therefore the original Problem 7.4 has a negative answer. No finite-$Q$ counterexample claimed.

## Rigidity

For continuous positive $h$, set $\xi_x(dt)=h(x+t)dt$ with the same Haar orbit. Use $C_\varepsilon=B(0,\varepsilon)\cup B(v,\varepsilon)$, $v\ne0$, $\varepsilon<\|v\|/3$; normalized restriction to the two components yields, in the limit, jumps from $x$ to $x+v$ with $p(x)=h(x+v)/(2[h(x)+h(x+v)])$ and to $x-v$ with $q(x)=1/2-p(x-v)$. Continuity gives the probability limits uniformly for $r$ in each shrinking component. Bounded displacements and compact support give dominated convergence for every compactly supported continuous test. Marginal Haar invariance yields $p(x-v)+q(x+v)-p(x)-q(x)=2[p(x-v)-p(x)]=0$ for all $x$. Cross multiplication gives $h(x)^2=h(x-v)h(x+v)$, so continuous $\log h$ is affine. Conversely exponential $h$ has the required marginal invariance by the first argument and satisfies joint invariance exactly for constant $h$. On $\mathbb Z$, window $\{0,1\}$ gives the same exact jump kernel and geometric sequence classification.

## Related Work

The source identifies mass-stationarity with the Palm property. [Kriebel (2026)](https://doi.org/10.5281/zenodo.23180194) answers the distinct Problem 7.3, and [Last–Thorisson (2015)](https://doi.org/10.1016/j.spa.2015.07.006) study further characterizations. No equivalent prior answer to the exact 7.4 question found in targeted current literature and Left to Solve; priority is provisional.

## AI Usage

OpenAI Dot selected and transcribed the original question, derived the example and rigidity, and compared the result to the literature.

## AI Reviewers

Separate OpenAI Dot review verified the exact sigma-finite scope, the example and the rigidity proof. No external peer review or Lean formalization claimed.

