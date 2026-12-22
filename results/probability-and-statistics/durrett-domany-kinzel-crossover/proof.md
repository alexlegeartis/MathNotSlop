#### Original question.

Konno (Konno 1997, Open Problem 7.1.2, p. 104), citing Durrett (Durrett 1988, 98), asks for $\theta$ such that, as $q\uparrow1$, $$C_1(1-q)^\theta\le p_c(q)-\tfrac12\le C_2(1-q)^\theta$$ for positive constants $C_1,C_2$. Here each target site has two parents; its probability of occupation is $0,p,q$ if respectively zero, one, or two are occupied. Updates are conditionally independent, $p\le q$, and $p_c(q)$ is the infimum of $p$ yielding survival from a single occupied site.



**Theorem 1**. *There is $c>0$ such that, for all $q<1$ sufficiently close to $1$, $$c\sqrt{1-q}\le p_c(q)-\frac12\le\frac12\sqrt{1-q}.$$ Thus $\theta=1/2$.*



The upper bound is Liggett’s (Liggett 1995); see also Konno (Konno 1997, Theorem 7.4.1). We prove the lower bound.

# An arrow representation and a return estimate

Use the even space-time lattice, placing the two parents at $x\pm1$ on the preceding time level. At each target draw arrows to both parents with probability $b=2p-q$, to no parent with probability $\varepsilon=1-q$, and to either specified parent alone with probability $q-p$. Then a target is occupied exactly when at least one of its arrows points to an occupied parent. This representation is valid for $q/2\le p\le q$. Exploring arrows backward in the original time gives a forward branching and coalescing process with killing.

We will take $\varepsilon=K b^2$, with large $K$ fixed and $b\downarrow0$. First draw an envelope without killing, with two arrows of probability $d=b/(1-\varepsilon)$, and a single arrow equally likely left or right otherwise. Then erase the envelope arrows independently with probability $\varepsilon$ at each site. This gives exactly the desired law. For all sufficiently small $b$ we have $b\le d\le2b$. Put $a=(1+d)/2$.

Let $E$ be the time to hit zero from one for a lazy walk with up probability $u=a^2$, down probability $v=(1-a)^2$, and holding otherwise. The gambler’s ruin formula gives the nonreturn probability $1-v/u\le4d$. Conditional on return, the walk swaps $u,v$ by the Doob transform with harmonic function $(v/u)^j$. It is therefore dominated until hitting zero by a symmetric lazy walk with jump probability $u+v\ge1/2$. The symmetric walk’s return tail is $O((n+1)^{-1/2})$, by the reflection estimate for the nonlazy walk and a binomial lower-tail bound for its number of jumps. Consequently, for an absolute $C$, $$\mathbb P(E>n)\le C\bigl(d+(n+1)^{-1/2}\bigr),\qquad
  \mathbb E(E\wedge T)\le C(dT+\sqrt T).                 \tag{1}$$

# Small survival probability over a diffusive time

In the envelope, follow the leftmost and rightmost paths from one site. Every descendant path stays between them: on the even lattice paths cannot cross without meeting, and the extremal paths take the outer arrow whenever possible. Their gap divided by two stays at zero until a two-arrow site splits them, and while positive it is the walk of (1). Thus zero sojourn lengths are geometric of parameter $d$, counting the departure step, and positive excursions have lengths $E$. The strong Markov property gives independent successive episodes; one can append unused independent episodes after a nonreturn.

Let $Z_T$ count zero-gap times at $0,\ldots,T-1$. Every path surviving to time $T$ uses the common site at each of these times. Since the killing marks are independent of the envelope, the probability of survival to $T$ is at most $\mathbb E(1-\varepsilon)^{Z_T}$.

To bound $Z_T$, fix $0<\eta<1/2$ and $m=\lceil2\eta dT\rceil$. The first $m$ zero sojourns sum to at least $\eta T$ except with probability at most $4/m$, by Chebyshev. If they sum to at least $\eta T$ but $Z_T<\eta T$, all the positive steps up to $T$ occur in the first $m$ excursions. Those excursion lengths, each truncated at $T$, then sum to at least $(1-\eta)T$. By (1), $$\mathbb P(Z_T<\eta T)\le 4/m+C m(d+T^{-1/2}).           \tag{2}$$ If $c_1 b^{-2}\le T\le c_2 b^{-2}$ with fixed $c_1,c_2>0$, then $m\to\infty$ and the right side is at most $C'\eta+o(1)$, where $C'$ is independent of $K$. Hence single-site survival has limsup at most $C'\eta+\exp(-c_1K\eta)$. It can be made arbitrarily small by first choosing $\eta$ small and then $K$ large.

#### A bounded band of starts.

From the full initial parity layer, the probability of envelope occupation at a specified site after $t$ steps is at most $C(d+(t+1)^{-1/2})$. Indeed, tracing ancestors backward from that site gives a contiguous interval on the parity layer until it is empty. If it has width $k$, its $k-1$ interior predecessors have two possible targets and therefore enter certainly. The two boundary predecessors enter independently with probability $a$. This gives width $k-1+\operatorname{Bin}(2,a)$, even for $k=1$, and (1) applies to the width from one.

Put $T=\lfloor b^{-2}\rfloor$ and take all starts in $[-L/b,0]$ for fixed $L$. At time $\lfloor T/2\rfloor$ the envelope descendants lie between the two outer walks from the extreme starting sites. Those walks have drifts $\pm d$ and variance per step at most one. Therefore, for a sufficiently large fixed $B$, the descendants lie inside $[-B/b,B/b]$ with probability arbitrarily close to one, uniformly as $b\downarrow0$. Inside this interval their count has bounded expectation, by the full-layer occupation bound and the $O(1/b)$ sites. Thus the number of killed descendants at the halfway time is uniformly tight, with estimates independent of $K$. The remaining slab is independent of the past. On an event where there are at most $H$ halfway descendants, a union bound costs at most $H$ times the single-start survival probability on that slab. First choose $H$ large and then take $K$ sufficiently large in (2). The probability of a crossing from the initial band can in this way be made less than $1/15$ for all sufficiently small $b$.

# A negative edge bound implies extinction

Let $Y$ be the right edge at time $T$ of the killed graph started from the occupied even half-line ending at $0$. The unkilled rightmost walk from $0$ dominates this edge, so $\mathbb E[(bY)_+]\le3$, using scaled mean at most two and scaled standard deviation at most one. Set $L=40$. Starts at or to the left of the largest even integer at most $-L/b$ are dominated by the unkilled rightmost walk from that integer. The probability it reaches $-10/b$ or further at time $T$ is at most $1/(L-10-2)^2$ by Chebyshev. All other starts are in the band just examined. It follows that $\mathbb P(bY<-10)>0.9$ for the chosen $K$ and small $b$, giving $\mathbb EY<0$.

For each fixed pair of parameters, $Y$ is integrable. To bound its negative tail, use disjoint prescribed length-$T$ rightward paths from well-spaced sites on the negative half-line; each has the same fixed positive probability of survival. This gives a geometric bound. Since $Y\le T$, some $\lambda>0$ therefore satisfies $r_0=\mathbb E e^{\lambda Y}<1$.

Start the outgoing-arrow process from a single site. At multiples of $T$, the next right edge is bounded above by the right edge obtained by filling the half-line up to the current edge and using the next independent slab. Translation invariance and conditional exponential moments give $\mathbb P(\text{alive and right edge}\ge0\text{ at }jT)
\le r_0^j$. The reflected estimate applies to a left edge at most zero. A nonempty set satisfies one of these two events, so the outgoing-arrow process survives to $jT$ with probability at most $2r_0^j$.

Finally, an occupied site at time $jT$ in the original growth process from one seed requires a backward arrow path of length $jT$. There are at most $2jT+1$ possible sites, and the probability of such a path at any one site is at most $2r_0^j$ by the outgoing-arrow estimate. A union bound therefore gives extinction of the original process. This last step avoids assuming a self-duality of the one-seed law.

For each sufficiently small $\varepsilon=1-q$, take $b=\sqrt{\varepsilon/K}$ and $p=(q+b)/2$. The proved extinction and monotonicity in $p$ yield $$p_c(q)-\tfrac12\ge p-\tfrac12=
 \tfrac12\bigl(\sqrt{\varepsilon/K}-\varepsilon\bigr)
 \ge \frac{\sqrt{\varepsilon}}{4\sqrt K}.$$ Together with Liggett’s bound this proves the theorem.

# Related Work

The two-parameter branching–coalescing–killing arrow graph appears in the work of Mohylevskyy, Newman and Ravishankar (Mohylevskyy, Newman, and Ravishankar 2013). Newman, Ravishankar and Schertzer (Newman, Ravishankar, and Schertzer 2015) use contacts of extremal paths as killing bottlenecks in the Brownian net. Here a discrete return estimate and a half-line edge bound give the missing discrete inequality directly. Lübeck (Lübeck 2006) obtained numerical evidence for the reciprocal crossover exponent two. We do not determine an asymptotic constant on the critical curve.

# AI Usage

An OpenAI research agent derived the zero-gap occupation estimate, the use of backward interval widths to bound the number of halfway descendants, and the finite-slab extinction argument.

# AI Reviewers

An independent OpenAI research agent checked the original question, the lazy-walk and uniform slab estimates, and the passage from dual to primal extinction.





Durrett, Richard. 1988. *Lecture Notes on Particle Systems and Percolation*. Wadsworth & Brooks/Cole.





Konno, Norio. 1997. *Lecture Notes on Interacting Particle Systems*. Vol. 3. Rokko Lectures in Mathematics. Department of Mathematics, Kobe University. <https://doi.org/10.24546/81001053>.





Liggett, Thomas M. 1995. “Survival of Discrete Time Growth Models, with Applications to Oriented Percolation.” *Annals of Applied Probability* 5 (3): 613–36. <https://doi.org/10.1214/aoap/1177004698>.





Lübeck, Sven. 2006. “Crossover Scaling in the Domany–Kinzel Cellular Automaton.” *Journal of Statistical Mechanics: Theory and Experiment*, P09009. <https://doi.org/10.1088/1742-5468/2006/09/P09009>.





Mohylevskyy, Yuriy, Charles M. Newman, and Krishnamurthi Ravishankar. 2013. “Ergodicity and Percolation for Variants of One-Dimensional Voter Models.” *ALEA, Latin American Journal of Probability and Mathematical Statistics* 10: 485–504. <https://alea.impa.br/articles/v10/10-19.pdf>.





Newman, Charles M., Krishnamurthi Ravishankar, and Emmanuel Schertzer. 2015. “Brownian Net with Killing.” *Stochastic Processes and Their Applications* 125 (3): 1148–94. <https://arxiv.org/abs/1309.5651>.




