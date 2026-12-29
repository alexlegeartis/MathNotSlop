# The signal per spike of Weibull renewal models (2010)

Alexey Kravatskiy

Research led by OpenAI Dot; independently reviewed.

For a multiplicative independent Markov intervals (mIMI) neuron with Weibull interspike intervals of fixed shape p≥2, we derive the exact large-count limit of the signal-per-spike measure based on the count-only maximum likelihood decoder. For a mean-one input X supported on a compact positive interval, the limit is [p² v_p E(X^{1/p}) E(X^{2−1/p})]⁻¹, where v_p is the baseline squared coefficient of variation. Shape two already gives a limit strictly less than one. The result holds for every global likelihood maximizer and both ordinary and equilibrium renewal initialization, refuting Pachitariu's universal exact equality conjecture.

## Status and source

Marius Pachitariu, *Probabilistic models for spike trains of single neurons*, Princeton University Department of Mathematics senior thesis, 2010. The official Princeton 2010 senior-thesis listing https://www.math.princeton.edu/node/9262 and the author's CV https://www.gatsby.ucl.ac.uk/~marius/CV.pdf#page=2 establish the year. Author-hosted PDF https://www.gatsby.ucl.ac.uk/~marius/papers/SpikTrainStats.pdf (55 pages; direct HTTP200 626050 bytes, SHA256 914a4a73c16df0314c4c85bbce60807fc926ed95b9b9b5ac06b839e0b5117df9, direct author-hosted PDF). Printed p19/PDF23 §4.5 explicitly conjectures that SS is exactly 1 for the multiplicative independent Markov intervals (mIMI) model irrespective of the recovery function lambda_2. The mathematical quantity is specified, not a generic information-theoretic claim: §4.3 pp14–15/PDF18–19 normalizes the nonnegative input x to have distribution p_I with mean 1; Eq(4.1) is the maximum likelihood decoder of counts only, without using the input prior; Eq(4.4) integrates its actual squared error with p_I; Eq(4.5) defines SS as the reciprocal of the product of that squared error and the actual expected number of spikes. Section 4.5 p18/PDF22 Eqs(4.10)–(4.11) specifies the conditional hazard lambda_1(t) lambda_2(t-s_*(t)), lambda_1=cx constant over the window; the survival of a subsequent gap is exp[-cx integral_0^u lambda_2(v)dv]. The source matches the baseline interspike-interval law of a time-rescaled renewal model (TRRP) at input x=1. The thesis uses a long-window Gaussian approximation (p19 Eq4.12) and the numerically observed approximate relationship between normalized input-response slope and CV (pp20–21/PDF24–25). Its printed conjecture of equality is stronger than that heuristic; the following refutes exact equality, including the leading asymptotic long-window interpretation. It is not a claim that the specific gamma numerical experiments were inaccurate or that every approximately one result is wrong.

The theorem below holds for both ordinary renewal initialization (a spike at the left endpoint is not counted) and equilibrium/stationary renewal sampling. It uses the actual global likelihood maximizers, not a substituted approximately Gaussian decoder. A smooth nonnegative fixed recovery function lambda_2, independent of x, and a continuous mean-one input uniform on [1/2,3/2] already suffice. The model permits arbitrary fixed recovery functions; there is no bound on lambda_2 in Eq(4.10); the product hazard is finite for every finite age, and the constructed renewal processes are nonexplosive.

## Main theorem

Fix c>0 and Weibull shape p>=2, and write

 a = [c Gamma(1+1/p)]^p,
 lambda_2(u)=ap u^(p-1)/c  (u>=0),
 v_p = Gamma(1+2/p)/Gamma(1+1/p)^2 -1.

For every constant input x>=0 we use the exact mIMI intensity cx lambda_2(u) at age u since the previous spike. Let X have any distribution supported on a fixed compact interval [l,h] in (0,infinity) with E X=1. Let N_x(T) count the spikes in (0,T] conditionally on input x, with either initialization described above. For every integer n>=0 let G_T(n) be any maximizer over y>=0 of P(N_y(T)=n); in the zero-input model the spike count is identically zero. Define

 SS_T = 1/{ E[(G_T(N_X(T))-X)^2] * E[N_X(T)] },

with expectations jointly over X and the process conditional on X. Then the exact limit is

 lim_{T->infinity} SS_T
   = 1 / {p^2 v_p * E[X^(1/p)] * E[X^(2-1/p)]}.                 (1)

In particular for p=2, v_2=4/pi-1, and by Cauchy–Schwarz,

 lim SS_T <= pi/[4(4-pi)] < 1                                  (2)

because pi<22/7<16/5. This covers any compact positive mean-one input distribution, including an ordinary continuous density such as the uniform law on [1/2,3/2]. The same strict inequality holds at x concentrated at 1 (although no such degeneracy is needed). Thus the universal original SS=1 is false. Both choices of initialization yield the same strict limit. At fixed p and input law, the scaling also shows that this applies to the large baseline expected-count regime cT->infinity after rescaling age with c, so the use of relatively short physical observation windows does not rescue an exact universal statement.

The parameter c in the displayed construction is the baseline firing rate at x=1. If instead c is required as the actual mean firing rate over the input law, choose the baseline rate b=c/E[X^(1/p)] in the construction. At rate c the mIMI law has the same Weibull shape with mean interval 1/c; the comparison TRRP can use that law at rate c, and its own mean rate is c because E X=1. The factor involving the scale cancels from (1). For nonconstant X, the baseline at input 1 and the actual average need not coincide. The comparison uses the actual expected count from Eq(4.5), not the source's approximate replacement by cT. Gamma examples are illustrative, rather than a restriction in its explicitly arbitrary-recovery conjecture.

## 1. The exact scale family

An interspike interval W_x at input x>0 has survival

 P(W_x>u)= exp[- integral_0^u cx lambda_2(s) ds ]
          = exp[-a x u^p].

Consequently W_x has the same law as x^(-1/p) W_1. Let W=W_1 at input 1, with survival B(u)=exp(-a u^p) for u>=0 and Lebesgue density f(u)=ap u^(p-1)exp(-a u^p) on u>0, zero on u<0. Its mean is mu=a^(-1/p) Gamma(1+1/p)=1/c, its variance is sigma^2=mu^2 v_p>0. These moment formulas follow by integrating the survival or changing variable a u^p in the density integral. It has exponential moments of every positive order; its density is continuous on the line (f(0)=0), absolutely continuous, bounded and integrable, with integrable derivative. These properties hold for every fixed real p>=2. The gaps are independent by the age-hazard renewal construction, and nonexplosion follows from the strong law for positive gaps of finite positive mean.

With ordinary initialization, let S_n=V_1+...+V_n be a sum of n independent draws V_i from f, with S_0=0, and let N(t)=max{n>=0:S_n<=t}. At equilibrium let D have density d(u)=B(u)/mu on u>=0, independent of all later ordinary gaps. In the equilibrium process the n-th arrival time for n>=1 is D+S_(n-1). The standard equilibrium renewal construction gives exactly this forward gap and independent later gaps; here d also has every positive exponential moment. It can equivalently be obtained by length-biasing the interval containing the observation origin and placing the origin uniformly in it. Indeed for any nonnegative measurable test b, the forward interval integral under this construction is (1/mu) E integral_0^W b(u)du = integral b(u) B(u)/mu du. Since W_x is a scaled version of W, its equilibrium delay distribution scales by the identical factor. Thus in either initialization

                    N_x(T) =d N(T x^(1/p)).                    (3)

This relation is exact, for every input and observation length (with the stated degenerate count at zero input). For n>=0 write L_n(t)=P(N(t)=n). Maximizing the exact likelihood over input y>=0 is equivalent to maximizing L_n(t) over t>=0, with t=T y^(1/p). We will show that every global maximizing time for large n is n mu+o(sqrt n). This is the key probabilistic refinement beyond merely replacing the discrete count distribution by a normal law at its center.

## 2. Uniform local density limit and global likelihood maximizers

Let varphi(z)=exp(-z^2/2)/sqrt(2 pi) be the standard normal density. For ordinary n-gap sums, with f^{*n} the n-fold convolution on the line, we have

 sup_{z in R} | sigma sqrt n f^{*n}(n mu+sigma sqrt n z) -varphi(z) | ->0.       (4)

For completeness, write chi(s)=E exp[i s (W-mu)/sigma]. Since W has a density that is positive on (0,infinity), |chi(s)|<1 for s!=0, by the equality condition of the triangle inequality for random variables on the unit circle. It tends to 0 at infinity; indeed integration by parts using f(0)=0, f(+infinity)=0 and f' integrable gives |chi(s)|=O(1/|s|). Thus integral_R |chi(s)|^2 ds < infinity. Near zero, chi(s)=1-s^2/2+o(s^2), and for some delta>0, |chi(s)|<=exp(-s^2/4) for |s|<=delta (shrinking delta if necessary). The Fourier transform of the density on the left in (4) is chi(s/sqrt n)^n. On |s|<=delta sqrt n, pointwise convergence to exp(-s^2/2) and the integrable domination exp(-s^2/4) yield convergence in L1 after cutting off outside the expanding interval. On its complement, letting rho=sup_{|u|>=delta}|chi(u)|<1, the integral of |chi(s/sqrt n)|^n is at most sqrt n rho^(n-2) integral |chi(u)|^2 du, tending to zero. The normal transform's omitted tail also tends to zero. Fourier inversion gives (4) uniformly on the whole real line. All Fourier transforms under inversion for n>=2 are integrable. This is the classical density local central limit argument, recorded to make the global uniformity explicit.

In the ordinary renewal case, conditional on the n-th arrival time,

 L_n(t)=integral_0^infinity f^{*n}(t-u) B(u) du, n>=1,           (5)

where densities are extended by zero to negative arguments. Since integral_0^infinity B(u) du=mu, (4) implies

 sup_{z in R} |sqrt n L_n(n mu+sigma sqrt n z)
                  -(mu/sigma) varphi(z)| ->0.                  (6)

Indeed substitute (4) in (5); the uniform density error contributes a quantity bounded by its supremum times mu/sigma, tending to zero. For the leading term use the integral of B(u) varphi(z-u/(sigma sqrt n)), and uniform continuity and boundedness of varphi. On a fixed compact u interval the shift tends to 0 uniformly in z, and the integral outside a large compact can be made arbitrarily small. Formula (6) may be extended to negative t by setting L_n(t)=0 for n>=1, which also follows from (5).

For equilibrium renewal and n>=2, the n-th arrival time has density d*f^{*(n-1)}, so

 L_n(t)=integral_0^infinity integral_0^infinity
          d(y) B(u) f^{*(n-1)}(t-y-u) du dy.                   (7)

Use the same argument with n-1 in place of n and the finite-mass product measure d(y)B(u)dy du of mass mu. It gives (6) centered at (n-1) mu and scaled by sqrt(n-1); equivalence to (6) as displayed follows from mu/(sigma sqrt(n-1))->0, sqrt(n/(n-1))->1 and uniform normal continuity under shifts and scale factors approaching 0 and 1, respectively. More explicitly, on each bounded z interval convergence is uniform; for |z| large, both normal densities are uniformly small once the shift is small and scale factor lies, say, in [1/2,2].

For every n>=1 and either initialization, L_n(t) is continuous on [0,infinity), vanishes as t->0 or t->infinity, and is positive somewhere. Continuity follows from the continuous distributions of the n-th and (n+1)-th arrival times and their difference of cdfs; endpoint limits follow from strictly positive gaps and eventual occurrence of every finite arrival. Positivity somewhere follows from positive density of gaps on the positive half-line, or directly from (5)/(7) and the n=1 analogous equilibrium convolution. Therefore L_n attains a strictly positive maximum at at least one finite positive t. For n=0 its maximum is at t=0 (count zero at t=0 and delay survival strictly below 1 at every t>0).

For any maximizing t_n, let z_n=(t_n-n mu)/(sigma sqrt n). Evaluating (6) at z=0 shows sqrt n L_n(n mu)->(mu/sigma) varphi(0)>0. Since varphi(z) has a unique strict maximum at z=0 and is uniformly bounded strictly below that maximum outside every neighborhood of zero, (6) forces z_n->0. This conclusion is uniform over the set of all maximizing t_n; if the conclusion failed there would be a subsequence and a maximizing selection with |z_n|>=epsilon, contradicting (6). Hence one can write

            t_n=n mu+e_n sqrt n,   e_n->0 uniformly
             over every maximizing selection.                  (8)

The errors e_n are uniformly bounded, including finitely many small n: for each such n the maximizing set is compact by continuity and decay. For n=0 take t_0=0 and e_0=0. By (3), the exact maximum likelihood decoder, regardless of ties, is

                    G_T(n)=(t_n/T)^p.                         (9)

If a maximizing choice depends on T, (8) and its uniform bounds apply equally to it. No Gaussian approximation is substituted into the maximization defining G_T.

## 3. Count CLT with all required moment bounds

For either initialization and large t, the ordinary scalar central limit theorem for the sums of independent gaps and inversion of the arrival-time/event-count relationship give

       (N(t)-t/mu)/sqrt t ->d Normal(0,sigma^2/mu^3).          (10)

To verify the inversion, fix real z and take n=ceil(t/mu+z sqrt t) for large t. The event N(t)>=n is exactly that the n-th arrival occurs by t. For ordinary initialization the centered standardized sum at this threshold satisfies (t-n mu)/(sigma sqrt n)->-z mu^(3/2)/sigma. The ordinary central limit theorem determines the limiting tail probability, equivalent to (10). In the equilibrium case use (n-1) independent gaps plus the independent delay D. After subtracting n mu, the extra centered delay and fixed mean difference divided by sqrt n converge in probability to 0; the same calculation applies.

Weak convergence alone would not justify squared-error limits. We now prove, for every fixed q>=1,

            E|N(t)-t/mu|^q <= C_q t^(q/2),      t>=1.          (11)

Since W and D have a moment generating function in a neighborhood of zero, their centered moment generating functions obey E exp(s(W-mu))<=exp(C s²) and E exp(s(D-E D))<=exp(C s²) for |s|<=s0, where C,s0>0 may be chosen common. This follows by the second-order Taylor expansion of the log moment generating function and its vanishing first derivative; compactness gives a bound in a sufficiently small fixed neighborhood. Independence yields for either n-th arrival time U_n a bound E exp[s(U_n-E U_n)]<=exp(C(n+1)s²); ordinary E U_n=n mu, equilibrium E U_n=n mu+E D-mu, a difference bounded independently of n. Exponential Markov and the choice s=min{s0/2,w/[2C(n+1)]} yield, for w>=0,

 P(U_n-E U_n>=w), P(U_n-E U_n<=-w)
             <= exp[-C' min{w²/(n+1), w}],                    (12)

after reducing the constant C'>0 if necessary. For the upper tail of N(t), use U_n<=t with n=ceil(t/mu+u), u>=u0 a sufficiently large constant. Then E U_n-t>=mu u/2 and n+1<=C_1(t+u), so the exponent in (12) is bounded below by a positive multiple of min{u²/t,u}: if u<=t use t+u<=2t, and if u>t use t+u<=2u. For the lower tail take n=floor(t/mu-u)+1 (if it is not positive, the corresponding lower-tail event is empty); use U_n>t, t-E U_n>=mu u/2 and n+1<=C_2 t for t>=1. Thus adjusting constants also to allow u<u0,

 P(|N(t)-t/mu|>=u) <= C_3 exp[-C_4 min{u²/t,u}], t>=1,u>=0.  (13)

Integer endpoint distinctions round by at most two and are absorbed into u0. Integrating the tail formula E|Z|^q=q integral_0^infinity u^(q-1)P(|Z|>u)du, splitting at t, proves (11). The integral up to t is O_q(t^(q/2)) by substituting u/sqrt t, and the remainder is bounded by the integral of a fixed exponentially decreasing function. This also proves E N(t)=t/mu+O(sqrt t), enough for all expectations below. The equilibrium process in fact has exact expected count t/mu by stationarity; we do not need that stronger known fact.

## 4. Actual count-decoder risk

Fix input x in [l,h], t=T x^(1/p), and conditionally realize N=N(t) by (3). As T->infinity, N/t->1/mu in probability by (10), and N tends to infinity in probability. Formula (8) implies

 (t_N-t)/sqrt T
   = mu (N-t/mu)/sqrt T + e_N sqrt(N/T)
          ->d Normal(0, (sigma²/mu) x^(1/p)),                 (14)

since e_N->0 in probability, N/T->x^(1/p)/mu, and (10) holds. The variance in (14) is mu v_p x^(1/p).

Here and below t_N can be any exact maximizer for the observed count. The bound |t_N-N mu|<=C sqrt N from (8) together with (11) gives, for every q>=1 and T sufficiently large,

 sup_{l<=x<=h} E|(t_N-t)/sqrt T|^q < infinity.                 (15)

Indeed t/T=x^(1/p) is uniformly bounded above and away from zero; (11) bounds the centered N term, and E (N/T)^(q/2) is bounded by its mean-scale deterministic contribution plus the centered moment (11). This remains true for 1<=q<2 by elementary Jensen. In particular (15) gives uniform integrability of the squares and any prescribed finite power needed.

The actual maximum-likelihood estimator (9) is (t_N/T)^p. Its centered and rescaled value satisfies

 sqrt T (G_T(N)-x)
 = [( (t_N/T)^p-(t/T)^p ) / (t_N/T-t/T)](t_N-t)/sqrt T,        (16)

with the quotient understood as the derivative when its two arguments coincide. From (14), t_N/T tends to x^(1/p) in probability, and the quotient tends to p x^(1-1/p) by continuity of the derivative of s^p. Slutsky gives the conditional limit

 sqrt T (G_T(N_x(T))-x)
   ->d Normal(0, p² mu v_p x^(2-1/p)).                        (17)

For rigorous convergence of the second moment uniformly bounded over x, use the mean-value inequality

 |s^p-r^p|<=p(s+r)^(p-1)|s-r|  (s,r>=0).

Write Z=(t_N-t)/sqrt T. Since t/T lies in a fixed bounded interval and T>=1, t_N/T+t/T<=C+|Z|. Thus

 |sqrt T(G_T(N)-x)| <= p(C+|Z|)^(p-1)|Z|.

By (15) the fourth power of the right-hand side has a common finite bound for all x in [l,h] and large T (take q>=4p; if needed enlarge to an integer). This proves uniform integrability of the squares in (17) and a uniform bound for their expectations. Therefore at every x in our interval

 T E[(G_T(N_x(T))-x)^2] -> p² mu v_p x^(2-1/p).                (18)

Together with dominated convergence over the actual fixed input law, this gives

 T E[(G_T(N_X(T))-X)^2] -> p² mu v_p E[X^(2-1/p)].            (19)

Similarly E N_x(T)/T -> x^(1/p)/mu with a common boundedness sufficient to integrate over X, by (11), so

 E N_X(T)/T -> E[X^(1/p)]/mu.                               (20)

Multiplying (19) and (20) and taking the reciprocal gives (1). All limits are strictly finite and positive for p>=2 and compact positive input. The identical proof applies to both initializations, including any maximizing tie choices.

## 5. Counterexample and interpretation

Take p=2 (Rayleigh intervals), so lambda_2(u)=pi c u/2 and the exact fixed-input firing rate is c sqrt x. It has a nonnegative continuously differentiable recovery function, independent of x, and finite hazard at each finite age. Its baseline squared coefficient of variation is v_2=(4-pi)/pi. For X uniform on [1/2,3/2], the function x^(1/2) is positive, E X=1 and E X^(1/2) E X^(3/2)>1 by strict Cauchy–Schwarz (equality would imply X constant). Formula (2) follows even without evaluating these moments individually. The exact asymptotic number is bounded by approximately 0.915, hence not 1. The normalized derivative of the long-run firing rate at input 1 is 1/2, while the gap CV is sqrt((4-pi)/pi)>1/2. This explains why the source's observed heuristic equality of gain and CV can be numerically close in simple examples, but is not a universal mathematical identity.

The model is scaled to compare with a TRRP using the same baseline interval law at x=1. If desired, one can take p larger: expression (1) is exact for every fixed p>=2, without any requirement that p be an integer. The leading SS loss at a narrowly distributed input does not arise from count decoder failure or a change to the observation protocol. The proof uses the actual discrete count likelihood, and the global optimizer statement (8) is the distinction between an exact theorem and the normal-approximation calculation in the original thesis.

No claim is made about coding from full spike times, optimal Bayesian decoding, arbitrary time-dependent inputs, or any of the thesis's biological data. This answers exactly the universal equality conjecture for its own count-only no-prior likelihood definition under the natural exact/asymptotic reading; the approximate empirical claim is not a formally quantified conjecture. One historical question only; the general Weibull formula and choice of initialization are linked parts of its refutation.

## Related mathematical and neuroscientific work; priority boundary

- Kass and Ventura, *A spike-train probability model*, Neural Computation 13 (2001) 1713–1720, DOI https://doi.org/10.1162/08997660152469314. Direct author-hosted https://www.stat.cmu.edu/~vventura/imi.pdf printed p1715/PDF3 Eq(2.3) introduces the multiplicative hazard model, citing Berry and Meister and Miller and Mark. This is known model structure, not our novelty. Koyama and Kass, *Spike train probability models for stimulus-driven leaky integrate-and-fire neurons* (2008), author PDF https://www.stat.cmu.edu/~kass/papers/lif.pdf, studies fitting m-IMI and TRRP models to full spike trains.
- Toyoizumi, Aihara and Amari, *Fisher Information for Spike-Based Population Decoding*, Phys Rev Lett 97 (2006) 098102, DOI https://doi.org/10.1103/PhysRevLett.97.098102, author-hosted https://toyoizumilab.riken.jp/taro/papers/toyoizumi06prl.pdf#page=2 p098102-2, subsection Independent neurons. This earlier paper explicitly writes the rate-based Fisher-information formula T (r')²/(r CV²) for a well-behaved renewal under its asymptotically Gaussian rate calculation, and recognizes a gap between rate- and full-spike-based information. It is a close conceptual antecedent, and with the Weibull gain it predicts the same *local* limiting coefficient. It does not establish exact global count-likelihood maximizers or the integrated actual mean-square risk (1). Credit it prominently; no claim to a new Gaussian rate-information formula, the general loss under rate-only observation, or first qualitative observation of spike-timing information.
- The original thesis itself cites Cox, *Renewal Theory* (1967), for the established count CLT and asymptotic Fano factor CV² (§3.2 printed p10/PDF14). The local limit argument in Section 2 is classical Fourier density convergence, not a new local limit theorem. The new mechanism is to use its uniform absolute form after convolution to handle every exact global count-likelihood maximizer and prove the resulting actual Bayes-averaged frequentist risk (with no prior used by the decoder).
- Nesse, Maler and Longtin, *Enhanced signal detection by adaptive decorrelation of interspike intervals*, Neural Computation 33 (2021) 341–375, DOI https://doi.org/10.1162/neco_a_01347, relates rate coding to full patterns and uses the Gaussian fixed-number-of-spikes accumulated-interval information comparison (Sec6, Eqs6.12–6.18). Its setting is distinct from the fixed-time exact count likelihood and integrated MSE here.
- Guédon and Cocozza-Thivent, *Nonparametric estimation of renewal processes from count data*, HAL-00827464 (2013), studies recovery of the underlying gap distribution from count observations via EM, ordinary and stationary initialization. Related count likelihood, different estimand and asymptotic regime. The retrieved 2006 window-censored renewal inference Ohio State thesis accession osu1164678679 uses complete/censored renewal interval observations, not a count alone.
- Koyama et al's spike-train data and count variability estimation, subsequent 2025 *Estimation of firing rate from instantaneous interspike intervals* (Elsevier S0168010224000853), and biological information-loss analyses are different observations (intervals/times or mean-rate estimates rather than the specific source's count-only exact MLE input-amplitude risk).
-

## AI Usage
OpenAI Dot developed the Weibull scaling, global likelihood and integrated risk arguments.

## AI Reviewers
A separate OpenAI Dot agent independently checked the original question, model and matching convention, all estimates, and related work.
