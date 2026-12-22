# Original conjecture

In the synchronous rotor router on $\mathbb Z^d$, each vertex sends successive chips along a cyclic ordering of its $2d$ directions. The initial chips occupy one lattice parity. Let $\Delta_w$ be the contribution in (6) of Cooper and Spencer (J. N. Cooper and Spencer 2004; J. Cooper and Spencer 2006) from a source with displacement $w$ toward the target. Our physical source is $-w$ when the target is $0$.

> “For any $d$, $\lvert\Delta_w\rvert=O(\lvert w\rvert^{-(d+1)})$.” *[Cooper and Spencer, Conjecture 2 (2004)](https://arxiv.org/pdf/math/0402323v2#page=8).*

We prove the bound uniformly over all histories. The supremum over actual histories is also bounded below by $c_d|w|^{-d-1}$ for all sufficiently large $|w|$, uniformly in direction.

# Reduction to temporal variation

Let $p_t(w)$ be the simple symmetric nearest-neighbor transition probability and $e_j$ a rotor direction. A single departure at time remaining $t\ge1$ contributes, up to the overall choice of sign for the discrepancy, $$T_j(w,t)=p_t(w)-p_{t-1}(w-e_j).$$ Cooper and Spencer decompose $\Delta_w$ into alternating sums of these kernels. Indeed $\sum_jT_j(w,t)=0$, so replace each term of rotor state 0 by the negative sum of all the others. For each fixed state $j\ne0$, appearances of states $0,j$ alternate in its resulting sum. If the target is reachable at the final time, all departures from this one source have time remaining of a single parity, compatible with $w$; otherwise all terms are zero.

In an alternating sum write the retained times in nondecreasing order, pair consecutive terms and telescope differences over the resulting disjoint parity intervals. If the last term is unpaired, telescope it to the zero limit of $T_j(w,t)$. Thus it suffices to bound the sum of $\lvert T_j(w,t+2)-T_j(w,t)\rvert$ over $t\ge1$.

# A mixed heat-kernel estimate

On the $d$-torus put $\phi(\theta)=d^{-1}\sum_{\ell=1}^{d}\cos\theta_\ell$. The inverse Fourier integrand of the time difference, apart from its oscillating factor $e^{-iw\cdot\theta}$, is $$M_j(\theta)\phi(\theta)^{t-1},\qquad
 M_j=(\phi-e^{ie_j\cdot\theta})(\phi^2-1).$$ The only points where $|\phi|=1$ are $0$ and $\boldsymbol\pi=(\pi,\ldots,\pi)$. Near both, writing $\rho$ for distance to the nearer point, we have $|\phi|\le e^{-c\rho^2}$, first derivatives $O(\rho)$, and higher derivatives $O(1)$. Also $M_j$ vanishes to order three: its two factors vanish to order one and two, respectively.

Fix a derivative order $m$. A term with $k$ derivatives on $\phi^{t-1}$ differentiates $\ell$ distinct factors, of which $u$ are differentiated just once. It is $O(t^\ell \rho^u|\phi|^{t-1-\ell})$, with $k\ge2\ell-u$. For $t\ge2m+2$, absorbing the powers of $\sqrt t\,\rho$ into part of the Gaussian bounds it by $Ct^{k/2}e^{-c't\rho^2}$. Away from the two points all these derivatives decay exponentially. Leibniz’s rule, the order-three zero of $M_j$, and Gaussian integration show $$\bigl\|\partial_\ell^m(M_j\phi^{t-1})\bigr\|_{L^1}
   \lesssim_{d,m} t^{(m-d-3)/2}$$ for each coordinate $\ell$, including $m=0$. For example, $l$ derivatives on $M_j$ allow the factor $t^{-\max(3-l,0)/2}$ after Gaussian integration. Finitely many smaller $t$ are absorbed into the constants.

Integrate by parts on the torus in a coordinate with $|w_\ell|\ge |w|/\sqrt d$, using the $m=0$ bound near the origin. This gives $$\lvert T_j(w,t+2)-T_j(w,t)\rvert
 \lesssim_{d,m}t^{-(d+3)/2}(1+|w|/\sqrt t)^{-m}.$$ Take $m>d+1$ and sum on either side of $t=|w|^2$. The result is $O((1+|w|)^{-d-1})$, proving the conjecture.

# Sharpness

Write $g_t(w)=(d/(2\pi t))^{d/2}e^{-d|w|^2/(2t)}$. For compatible $w,t$, Fourier inversion gives $$T_j(w,t)=2(e_j\cdot\nabla)g_t(w)+O_d(t^{-(d+2)/2}),$$ uniformly in $w$. Near $0$ the multiplier $\phi-e^{ie_j\cdot\theta}$ is $-i\,e_j\cdot\theta+O(|\theta|^2)$; its remainder contributes $O(t^{-(d+2)/2})$ in $L^1$. Also $\log\phi=-|\theta|^2/(2d)+O(|\theta|^4)$, so replacing $\phi^{t-1}$ by the Gaussian has a smaller $L^1$ error after multiplication by the order-one multiplier. The second torus point gives an identical contribution because $(-1)^{t+\sum_iw_i}=1$.

Choose $t$ of compatible parity within two units of $|w|^2$ and a direction with $\lvert e_j\cdot w\rvert\ge |w|/\sqrt d$. The Gaussian derivative then has size at least $c_d|w|^{-d-1}$ and dominates the remainder for large $|w|$. To realize this contribution, place one chip at the source and initialize its rotor and those along the forward ray to send it straight. It never departs the source a second time, so that source’s contribution is exactly the first term $T_j(w,t)$ up to sign. If needed, translate the initialization and target together to put the starting chip on the even sublattice.

# Related Work

Cooper and Spencer established the bounded overall discrepancy and the weaker bound for a single source, already without a logarithm in dimension one (J. N. Cooper and Spencer 2004; J. Cooper and Spencer 2006). We use their summation by rotor states. The improvement comes from applying a standard Fourier integration-by-parts estimate to the mixed spatial and parity-time difference, rather than a local limit approximation to each time separately. Their Conjecture 1 on sign changes is not addressed; the distinct temporal-unimodality Conjecture 3 has reported counterexamples (EvidencePress 2026).

# AI Usage

OpenAI Dot developed the Fourier variation estimate and the matching one-chip construction.

# AI Reviewers

An independent OpenAI research agent checked the original rotor contribution, the lattice parity and mixed Fourier estimates, and the legal history realizing the lower bound.





Cooper, Joshua N., and Joel Spencer. 2004. “Simulating a Random Walk with Constant Error.” <https://arxiv.org/abs/math/0402323v2>.





Cooper, Joshua, and Joel Spencer. 2006. “Simulating a Random Walk with Constant Error.” *Combinatorics, Probability and Computing* 15 (6): 815–22. <https://doi.org/10.1017/S0963548306007565>.





EvidencePress. 2026. “Counterexamples to the Cooper–Spencer Temporal-Unimodality Conjecture.” <https://www.evidencepress.org/releases/cooper-spencer-temporal-unimodality/>.




