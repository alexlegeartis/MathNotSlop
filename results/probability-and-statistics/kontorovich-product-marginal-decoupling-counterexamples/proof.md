# Original questions

Alexey Kravatskiy

Research led by OpenAI Dot; independently reviewed.


Leonid Kontorovich, *Measure Concentration of Strongly Mixing Processes with Applications*, Ph.D. thesis, Carnegie Mellon University, technical report CMU-ML-07-104, May 2007. Author's full thesis https://www.cs.bgu.ac.il/~karyeh/thesis.pdf . Exact original pages: printed 51 (PDF59), Conjecture 4.3.2 https://www.cs.bgu.ac.il/~karyeh/thesis.pdf#page=59; repeated in §6.2 printed 68 (PDF76), with another explicitly conjectured inequality (6.1) https://www.cs.bgu.ac.il/~karyeh/thesis.pdf#page=76. Source title page dated May 2007, §3.2.1 printed 23/PDF31 equations (3.13)–(3.16) define the mixing coefficients and matrix.

The first conjecture literally reads


$$
\sum_{x\in\Omega^n}\mu(x)\varphi(x)
     \le 1+\|\Delta_n(\mu)\|_\infty
                  \sum_{x\in\Omega^n}\widetilde\mu(x)\varphi(x),
 \tag{C4.3.2}
$$


where $\mu$ is arbitrary on $\Omega^n$, $\widetilde\mu$ is the independent product with the same coordinate marginals, and $\varphi:\Omega^n\to[0,\infty)$ is 1-Lipschitz for the unnormalized Hamming metric. The PDF layout establishes that the $1$ is **additive**, not a factor multiplying the product expectation. The source conjecture is repeated in §6.2 with the same expression.

The immediately succeeding conjecture is, for an event $A\subseteq\Omega^n$ with $\mu(A)\ge1/2$,


$$
(c_0\|\Delta_n(\mu)\|_\infty)^{-1}
 \le \frac{\widetilde\mu(A)}{\mu(A)}
 \le c_0\|\Delta_n(\mu)\|_\infty,
 \tag{6.1}
$$


for a universal constant $c_0$ (the source suggests approximately 2).

We disprove both for full-support binary laws whose mixing matrix has maximum row sum exactly $3/2$ in every even dimension. A single fixed law on a pair, independently repeated, suffices; no increasingly deterministic dependence is needed. This is a response to the stated general decoupling claims, not to the subsequent special application to Rademacher averages (Eq. 4.52), not a claim that the source's earlier concentration theorem fails, nor a proof about other conjectures in Chapter 6.

## Mixing coefficients

For a vector of random variables $X=(X_1,\dots,X_n)$ on $\Omega^n$, write $X_a^b=(X_a,\dots,X_b)$ and, for $i<j$, define


$$
\bar\eta_{ij}
  =\max_{y\in\Omega^{i-1},\,a,b\in\Omega}
     \left\|\mathcal L(X_j^n\mid X_1^{i-1}=y,X_i=a)
       -\mathcal L(X_j^n\mid X_1^{i-1}=y,X_i=b)\right\|_{\mathrm{TV}}.
$$


The norm is total variation of two probability measures, equal to one-half the sum of absolute differences of masses on a finite set. Every conditioning event below has positive mass. The upper triangular matrix $\Delta_n$ has unit diagonal, entries $\bar\eta_{ij}$ above the diagonal, and zero entries below it. Its $\ell^\infty$ operator norm is the largest row sum,


$$
\|\Delta_n\|_\infty=\max_i (1+\sum_{j>i}\bar\eta_{ij}).
$$


These are thesis Eqs. (3.13)–(3.16). The source's Lemma 3.2.1(c), p. 24, already observes that the mixing matrix of independent blocks is block diagonal.

## A fixed pair distribution

For each integer $m\ge1$ set $n=2m$ and $\Omega=\{0,1\}$. Let the pairs $(X_{2r-1},X_{2r})$, $1\le r\le m$, be mutually independent, each with the probabilities


$$
\mathbb P(0,0)=\mathbb P(1,1)=3/8,\qquad
 \mathbb P(0,1)=\mathbb P(1,0)=1/8.
$$


Let $\mu_m$ denote this joint law. It has full support, and every individual coordinate has the fair Bernoulli marginal. Therefore $\widetilde\mu_m$, as defined in the source, is the uniform product measure on $\{0,1\}^{2m}$.

We calculate all its mixing coefficients exactly. When $i=2r-1$ and $j=i+1$, conditioning on $X_i=0$ or $1$ changes the probability that the other coordinate in its pair is one from $1/4$ to $3/4$. All later pairs are independent of these histories and have exactly the same distributions in both conditionings. Taking a product with an identical probability measure preserves total variation, as follows directly by summing absolute mass differences over both coordinates. Thus $\bar\eta_{2r-1,2r}=1/2$. If $i=2r-1$ and $j\ge i+2$, the entire suffix consists of later pairs, so its conditional law is unchanged and $\bar\eta_{ij}=0$. For even $i$, all suffix coordinates belong to later independent pairs for every $j>i$, so again all such coefficients vanish. Hence $\Delta_{2m}(\mu_m)$ is the direct sum of $m$ two-by-two blocks


$$
\begin{pmatrix}1&1/2\\0&1\end{pmatrix},
 \qquad
 \|\Delta_{2m}(\mu_m)\|_\infty=3/2. \tag{1}
$$


In particular these are restrictions of one infinite sequence with uniformly bounded $\eta$-mixing row norm. The blocks have the same fixed distribution for all $m$.

## Refutation of the additive bound

For $x\in\{0,1\}^{2m}$, let


$$
S_m(x)=\sum_{r=1}^m \mathbf{1}\{x_{2r-1}=x_{2r}\},
   \qquad
  \varphi_m(x)=(S_m(x)-5m/8)_+ ,
$$


where $u_+=\max(u,0)$. Flipping a single coordinate changes only its own pair's agreement indicator, by at most one; consequently $S_m$ is 1-Lipschitz for the unnormalized Hamming distance, by a sequence of single-coordinate flips. The positive-part operation after subtracting a constant is also 1-Lipschitz on the real line. Thus $\varphi_m$ satisfies the exact nonnegative Lipschitz requirement.

Under $\mu_m$, the agreements are independent Bernoulli variables of parameter $3/4$; under $\widetilde\mu_m$, independent Bernoulli variables of parameter $1/2$. In particular $\mathbb E_{\mu_m}S_m=3m/4$. Because $u_+\ge u$,


$$
\mathbb E_{\mu_m}\varphi_m\ge 3m/4-5m/8=m/8. \tag{2}
$$


The function vanishes unless $S_m>5m/8$ and it is bounded by $m$. Hoeffding's inequality for sums of independent variables taking values in $[0,1]$ gives under $\widetilde\mu_m$


$$
\mathbb P(S_m\ge 5m/8)\le
   \exp(-2m(1/8)^2)=e^{-m/32}.
$$


 In particular


$$
\mathbb E_{\widetilde\mu_m}\varphi_m\le m e^{-m/32}. \tag{3}
$$


Together with (1), the right-hand side of (C4.3.2) is at most $1+(3/2)m e^{-m/32}$, tending to $1$; its left-hand side is at least $m/8$. The inequality therefore fails for all sufficiently large $m$. The same example rules out any bound replacing the source's additive term and multiplicative factor by finite functions only of $\|\Delta_n\|_\infty$, independent of dimension: that norm is always $3/2$.

The initial observation that a rare event has radically different probabilities under $\mu$ and $\widetilde\mu$ alone would **not** refute this additive inequality if one used the event indicator as $\varphi$, since the indicator is bounded by one. The positive-part count in this proof is crucial, producing an order-$m$ expectation under $\mu_m$ while retaining the exact Lipschitz constant.

## Refutation of the probability-ratio bound

Set $A_m=\{S_m\ge5m/8\}$. The same bounds give


$$
\widetilde\mu_m(A_m)\le e^{-m/32},\qquad
  \mu_m(A_m)\ge 1-e^{-m/32},
$$


where the second is Hoeffding's lower-tail bound for $S_m$ of mean $3m/4$. For all sufficiently large $m$, $\mu_m(A_m)\ge1/2$, and


$$
\frac{\widetilde\mu_m(A_m)}{\mu_m(A_m)}
       \le \frac{e^{-m/32}}{1-e^{-m/32}}\longrightarrow0.
$$


Since $\|\Delta_{2m}(\mu_m)\|_\infty=3/2$ for every $m$, no fixed $c_0>0$ can satisfy the proposed lower bound. Thus (6.1) is false. Its upper bound alone is trivial with $c_0=2$, since $\widetilde\mu(A)\le1$, $\mu(A)\ge1/2$, and $\|\Delta_n\|_\infty\ge1$; we make no separate claim about that half. This is a linked counterexample to the same thesis's product-marginal decoupling proposal.

## Related work and scope

These proofs use only independent pairs, the thesis's definition and a classical independent-sum large-deviation inequality. They do not supply a new general mixing theorem, claim to discover block independence, or contradict concentration around the true dependent expectation in the thesis's Theorem 3.3.1. The failure concerns comparison of expectations/probabilities under two different laws with identical one-dimensional marginals. In particular Eq. (4.52), its much more specialized proposed application to empirical Rademacher averages, is not asserted disproved by this test function, and the general nonproduct Talagrand convex-distance inequality (Eq. 6.3) is not resolved.

L. Kontorovich and K. Ramanan, *Concentration inequalities for dependent random variables via the martingale method*, Annals of Probability 36(6) (2008), 2126–2158, https://doi.org/10.1214/07-AOP384 , earlier arXiv https://arxiv.org/abs/math/0609835, general bounds on dependent-variable martingale differences and concentration; these are compatible. L. Kontorovich, *Constructing processes with prescribed mixing coefficients*, Statistics & Probability Letters 78 (2008), 2910–2915, https://doi.org/10.1016/j.spl.2008.04.016, arXiv https://arxiv.org/abs/0711.0986, answers the separate open matrix-realizability question §6.5.3 (Theorem 6; author's PDF https://www.cs.bgu.ac.il/~karyeh/prescribed.pdf#page=3), not the product comparison. Classical Hoeffding inequality: W. Hoeffding, *Probability inequalities for sums of bounded random variables*, JASA 58 (1963), 13–30.


## AI Usage

OpenAI Dot developed the repeated-pair counterexample, thresholded Lipschitz function and probability-ratio estimates using the source's mixing coefficients and classical concentration.

## AI Reviewers

A separate OpenAI Dot agent independently checked the original inequalities, exact norm, full support, probability estimates and historical scope, and searched for earlier results.
