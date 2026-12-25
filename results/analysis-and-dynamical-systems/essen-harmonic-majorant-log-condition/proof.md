# Harmonic majorants and the logarithmic endpoint (1990)

## Original questions

[Essén, 1990, Remark 2, p.84](https://www.acadsci.fi/mathematica/Vol15/vol15pp083-105.pdf#page=2) asks whether the Euclidean norm can have a harmonic majorant but the logarithmically weighted first coordinate none, and whether the least-majorant linear growth condition is necessary. [Hayman–Lingham, Problem 3.31](https://arxiv.org/pdf/1809.07200#page=70) repeats both questions and asks the relation to the planar criterion (3.8).

**Answer.** For every dimension n ≥ 2 the conformal family below (and its cylinders) gives both regimes, showing existence and nonnecessity. The exact proof, references, and scope are also in the PDF.

## Explicit planar conformal family

Let p>1 (this p is just a family parameter, not Essén’s p in Thm1), choose C>1 so log C is sufficiently large, e.g. log C≥8πp+4. On right half-plane Re w>0 put
$
G_p(w)=w/[\log(C+w)]^p,
\quad F_p(z)= i\{G_p((1+z)/(1-z))-G_p(1)\},\ |z|<1.
$
Use the principal logarithms (both C+w and its logarithm lie in right half-plane, so both analytic). Then G_p'(w)=[log(C+w)]^{−p}(1−p w/[(C+w)\log(C+w)]). Here |w/(C+w)|≤1, Re log(C+w)≥log C, |arg log(C+w)|≤arctan(π/(2log C)), hence |p w/...|≤p/log C≤1/4 and |p arg log(C+w)|≤π/8. Thus real part of G_p' is positive (normalize its magnitude, estimate cos(π/8)−1/4>0). On convex right half-plane, integrating derivative along segment proves G_p univalent. F_p univalent, F_p(0)=0, D_p=F_p(unit disk) is an unbounded simply connected proper domain; along w=R→∞, F_p≈i R/(log R)^p. It is not the whole plane by conformal invariance of hyperbolicity (or Liouville for inverse).

### H1 and boundary Llog threshold

Put s=|1−z|. For s sufficiently small, |w|=|1+z|/s lies between 1/s and 2/s and Re log(C+w)≥log|w| (since Re w>0). For larger s, G_p bounded. Therefore |F_p(z)|≤C_p'(1+1/[s log(A/s)^p]) for some fixed A>2e^p. The function h(s)=1/[s log(A/s)^p] decreases on (0,2]. For z=r e^{iθ}, r≥1/2, |1−z|²=(1−r)²+4r sin²(θ/2)≥c θ² uniformly on θ∈[−π,π], so radial L1 integral uniformly bounded by integrable h(c'|θ|) as p>1. For r≤1/2 compactness suffices. Thus F_p∈H1.

Boundary parameter w=it (t=cot(θ/2), up to sign), with harmonic measure from w=1 equal to dt/[π(1+t²)]. As |t|→∞, log(C+it)=log|t|+i sign(t)π/2+o(1), so
$
|\Re\,i(G_p(it)-G_p(1))|
\sim |t|/(\log|t|)^p.
$
Indeed G_p(1) real and the leading i·it(log|t|)^{−p} is real; relative error O(1/log|t|). Thus Re F_p boundary belongs Llog L iff
$
\int^\infty \frac{dt}{t(\log t)^{p−1}}<∞
\iff p>2.
$
On bounded t all functions continuous. Because F_p∈H1, F_p is the Poisson extension of its L1 boundary values. Jensen for convex norm gives |F_p|≤P|F_p^*|, and Jensen for convex Φ(u)=|u|log⁺|u| gives Φ(Re F_p)≤P Φ(Re F_p^*) when p>2. These are positive harmonic majorants after composition with inverse map. Conversely any harmonic majorant transported to the disk is positive, so Fatou applied to its radial circle means shows boundary Φ must be integrable; for 1<p≤2 this is impossible. In summary, |x| has harmonic majorant in every D_p, while |x1|log⁺|x1| majorant iff p>2. This directly proves Remark2's existence conjecture for the plane.

### ψ growth condition is not necessary

The planar least harmonic majorant ψ_p of |x1| is P|Re F_p^*| pulled to D_p. It is a majorant by Jensen; minimality follows from Poisson representation and Fatou on smaller disks for every positive harmonic majorant, or from harmonic measure/least majorant theory. In right half-plane coordinate at w=R>0, write X_R=i(G_p(R)−G_p(1)), with |X_R|∼R/(log R)^p. The harmonic measure is dt·R/[π(R²+t²)]. Using boundary asymptotic above and t≥R, for sufficiently large R,
$
\psi_p(X_R)\ge c_p R\int_R^\infty\frac{dt}{t(\log t)^p}
=\frac{c_p}{p-1}\frac{R}{(\log R)^{p-1}}.
$
Consequently ψ_p(X_R)/|X_R|≥c log R→∞ for every p>1. For p>2, the conclusion |x1|log⁺ majorant still holds while ψ=O(|x|) fails, proving condition is not necessary. For 1<p≤2 conclusion fails, proving one cannot simply omit it without any replacement. In plane under |x| majorant (F∈H1), original Essén theorem plus Essén–Shea–Stanton gives ψ growth condition ⇒ Eq(3.8); p>2 examples have Re F∈Llog L and thus Eq(3.8), but fail growth condition, establishing strict implication (answers repeated P3.31(a)).

## Extension to all dimensions

Let Ω_{p,n}=D_p×R^{n−2}, n≥3. Use classical Burkholder exit-time/Hardy theorem for planar simply connected domains (D. L. Burkholder, “H^p spaces and exit times of Brownian motion,” Bull. Amer. Math. Soc. 81 (1975), 556–558, and subsequent full paper; cite verified theorem for E_z τ_D^{p'/2} with p'=1 here). F_p∈H1 implies E_z√τ_{D_p}<∞ for every planar starting point z (precompose conformal map by disk automorphism for arbitrary start). Let B be n-dimensional standard Brownian motion started at X=(z,w')∈Ω, τ=first planar exit of D_p, equal to exit of cylinder. This is a stopping time for full Brownian filtration and finite a.s. BDG for p'=1 applied to τ∧t and monotone convergence gives E_X sup_{s≤τ}|B_s−X|≤C_n E_z√τ<∞. Hence stopped Brownian is UI, E_X B_τ=X, and H(X)=E_X|B_τ| finite with H(X)≥|X| by Jensen. H is harmonic: for any small ball compactly inside Ω, exit occurs before τ; strong Markov gives mean value property for H with uniform sphere law (nonnegative expectation, finite at every point); standard mean value theorem gives harmonicity. Thus |X| has harmonic majorant all Ω_{p,n}.

The scalar planar ψ_p lifted to cylinder stays harmonic and majorizes |x1|. For minimality, let h be any harmonic majorant on Ω; it is nonnegative. Stop full Brownian at τ_r (first planar exit from F_p(rD)) for r→1 (r>|F_p^{-1}(z)|); positive local martingale optional sampling via bounded localizations and Fatou gives h(X)≥E_X h(B_{τ_r})≥E|planar first coordinate at τ_r|. The planar law corresponds to Poisson harmonic measure on circle rD from z'=F_p^{-1}(z); H1 radial L1 convergence and bounded convergence of the Poisson kernels as r→1 give limit ψ_p(z). Hence least majorant is exactly ψ_p lifted, and same growth failure at (X_R,0). For p>2, the planar harmonic majorant of |x1|log⁺ lifts to cylinder. For 1<p≤2, if such harmonic majorant existed then optional sampling at τ_r starting planar z=0 yields finite constant ≥ (1/2π)∫Φ(Re F_p(r e^{iθ}))dθ, whose liminf diverges by Fatou and exact boundary threshold. Contradiction. Thus both regimes and technical hypothesis nonnecessity hold for every n≥2.


## Related work and AI usage

Classical Hardy-space theory, Essén–Shea–Stanton (1985), Burkholder (1977), and Essén–Haliste (1984) are credited. We do not claim a new general majorant characterization or absolute priority. Research led by OpenAI Dot; mathematical derivations and primary-source statements independently checked. No formal verification or external peer review.
