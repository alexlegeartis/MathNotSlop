# Correlation estimates for continuous time

This is a separate check on the two approximation arguments in the accompanying proof. In particular, rounding time does not require control of a target cocycle uniformly over an unbounded interval.

## The finite test and the Poisson process

Write $s^t=(t,e)$ in $\Gamma=\mathbb R\times P$, $P$ countable, and let $J$ be a compact metrizable group. The target is a probability-preserving quotient action $a$ on $Y$, lifted to an action with right multipliers $v_\gamma$ in $D$, and with right multipliers $Q_t$ in $J$ over $s^t$. The homomorphism $\pi:J\to D$ maps $Q_t$ to $v_{s^t}$. For $\gamma=s^u p$ put $Q_\gamma(y)=(v_p(y),0)Q_u(a_p y)$. Then

$$
Q_{s^t\gamma}(y)=Q_\gamma(y)Q_t(a_\gamma y).
$$

Choose a finite list of bounded centered correlation tests $(f,g)$ on $Y\times J$, a finite set $P_0\subset P$, a time bound $T$ for the ordinary topology, a threshold $A$ for the lag interval on which the common-center probabilities must be close to one, and a tolerance. Also fix the finite list of measurable quotient sets tested in the ordinary topology. Enlarge the time bound to include $A$.

Use a window $F=[0,L)\times F_0$ with $F_0\subset P$ finite, of positive Haar volume $V$. Require $L\gg T$ and $F_0$ sufficiently invariant under $P_0$. Consider a Poisson process of intensity $c>0$ on $\Gamma$ with independent marks:

* a Haar element of $J$ used only to define the source extension;
* a continuous uniform priority;
* a sample with target law on $Y$;
* a second, independent Haar element $j_z$ of $J$.

Translate the positions by left multiplication. Use the first mark of the first event at time at least zero on the identity line of $P$ as fiber. Divide all first marks on the left by that mark to get the quotient. Conditional on the positions and relative first marks, the other three marks are still independent at distinct points. The first reference mark is independent Haar conditional on the quotient. The right multiplier $Q'_\lambda(x)$ is the ratio of the old and new reference marks, in that order. It satisfies the action identities on the common invariant set where all lines have locally finite unbounded point sets in both time directions and no ties in time. Choosing the reference with a non-strict inequality also defines this rule at a section. The quotient is standard nonatomic. The extended central flow is mixing by independence on disjoint windows. Its strong continuity follows by approximating observables with bounded cylinder functions of counts in finite unions of bounded intervals and measurable mark sets. A short translation changes any such count only if an event lies in the symmetric difference, which has vanishing intensity.

## Common-center calculation

For $x$ and its translate by $\lambda$, the candidate sets in the coordinates of $x$ are the events in $F,\lambda^{-1}F$. Pick the least priority in each. If a window is empty use the first event at nonnegative time on the corresponding identity line to provide independent seed marks and set its formal displacement to $e$. The marginal output law is unchanged. Pairs involving an empty window will be charged as errors.

Write $I=|F\cap\lambda^{-1}F|$ and $W=|F\cup\lambda^{-1}F|=2V-I$. Conditional on a positive number of events in the union, the least-priority event has normalized Haar distribution there. Thus the probability of a common selected event in the two nonempty windows is exactly

$$
p(\lambda)=(1-e^{-cW})I/W .
$$

Either window being empty costs probability at most $2e^{-cV}$, independently of $\lambda$. For $\lambda=s^t$, $I=|F_0|\max(L-|t|,0)$. For $\lambda=p\in P_0$, $I=L|F_0\cap p^{-1}F_0|$. In particular $p(\lambda)$ is close to one on all prescribed compact tests.

Use a mesh $h>0$ and write $\bar\gamma=s^{h\lfloor u/h\rfloor}p$ for $\gamma=s^u p$. For a selected event $\gamma$ carrying seed $(y_z,j_z)$, let $z=a'_{\gamma^{-1}}x$. Give the source point $x$ tentative image and fiber adjustment

$$
y(x)=a_{\bar\gamma}y_z,\qquad
q(x)=Q'_\gamma(z)^{-1}j_zQ_{\bar\gamma}(y_z).
$$

The first factor uses the actual source event, not the rounded one. In the empty case take the source correction at the identity. For each prescribed starting fiber value $j$, conditional on the positions, relative first marks and priorities, $(y(x),j q(x))$ has the target product law. Different selected events in nonempty windows give independent target product laws, even after the second starting fiber is multiplied by $Q'_\lambda(x)$ for central $\lambda$. Their contribution to a centered coefficient vanishes.

On a common event for $\lambda=s^t$ the displacements are $\gamma,\lambda\gamma$ with the same $z$. Put $\Delta=h(\lfloor(u+t)/h\rfloor-\lfloor u/h\rfloor)$. Then $|\Delta-t|<h$ and, exactly,

$$
y(a'_\lambda x)=a_{s^\Delta}y(x),\qquad
Q'_\lambda(x)\, q(a'_\lambda x)=q(x) Q_\Delta(y(x)).
$$

For $\lambda\in P_0$, rounding commutes with left multiplication by $\lambda$ and the corresponding identities hold after projection to $D$, with no time error. All target maps and the cocycle identity above are used at only finitely many grid times when both windows are nonempty and share a center: $|\Delta|\le L+h$. Choose representatives on a common conull set for those finitely many identities. No target multiplier need be evaluated at a section or at an unbounded set of times.

Writing $U(t)$ for the target extended Koopman representation, the tentative coefficient differs from $p(s^t)\langle U(t)f,g\rangle$ by at most

$$
4 e^{-cV}\|f\|_\infty\|g\|_\infty
+\|g\|_2 \sup_{|r|\le h}\|U(r)f-f\|_2 .
$$

This bound is uniform in $t$: on the common event use $\|U(\Delta)f-U(t)f\|_2=\|U(\Delta-t)f-f\|_2$. On the empty-window event even the absolute coefficient is bounded by the product of the sup norms. The displayed first term allows a factor of two beyond this bound.

## Replacing the provisional map by an isomorphism

Approximate each $f,g$ in $L^2$ by functions constant on a finite partition of $Y$ in the first variable, continuous in $j$. This replacement costs at most the standard Cauchy–Schwarz error, both for the tentative calculation (product marginals) and after transport. Refine the partition by:

1. the tested quotient sets and their inverse images at every $\lambda\in P_0$ and rounded time $kh$ in $[-T-h,T+h]$;
2. finite partitions making $v_\lambda$ for $\lambda\in P_0$ and the $Q_{kh}$ in this range vary by less than a prescribed tolerance.

The provisional $y(x)$ has exactly the law of $Y$. Map each inverse image of an atom isomorphically onto that atom and denote the resulting quotient isomorphism by $\phi$. Keep $q$ unchanged. For the partition approximants every correlation calculation is unchanged since only the quotient atom and the adjusted fiber are used. At prescribed ordinary tests, on the common event, the atom data compare the quotient action and multipliers to the *rounded* target action at $\phi(x)$. Rounding changes the target by uniformly little in measure on the compact time interval, by continuity of its action and multipliers; for a given $t$ there are at most two rounded times to consider, so even if the chosen rounding depends on the point, the exceptional measure is bounded by the sum for those two times. Uniform continuity holds in the indicated compact interval for each fixed finite test; no operator-norm continuity is used. Projecting multipliers uses the uniform continuity of $\pi$. Compact tests for general $s^t p$ follow by composition.

The order of choices is therefore: tolerances and bounded approximants, $L,F_0,c$, then a small mesh, then a finite partition. This proves the Poisson step with a single transport for the whole real line. It does not require taking a union of exceptional events over the continuum of lags.

## Independent check for the suspension step

For a source roof $h_l$ and height $u\in[0,h_l)$, the lag $t$ advances the return map by $k=\lfloor(u+t)/h_l\rfloor$. Average the overlap ratio of the two integer windows over $u,l$. On a common center the comparison is with lag $k h_l$, which differs from $t$ by less than $h_l$. Hence the same strong continuity bound works with the maximum roof. For a fixed $l,t$ there are at most two possible $k$. Each accidental collision caused by different horizontal displacements requires

$$
\tfrac12 B^{n(l-1)+1}\le |k|\le 2 D_0 B^{nl}.
$$

If all roofs lie in $[h,2h]$, then $|t|$ lies in $[h(B^{n(l-1)+1}/2-1),\,2h(2D_0 B^{nl}+1)]$. These intervals are pairwise disjoint when $B$ is large, so even after averaging over the heights the exceptional mass is at most $1/L'$ for $L'$ components of equal weights. This estimate holds independently for every real $t$ with the same bound.

For ordinary tests there are at most $2L'$ rounded choices at a fixed $t$ across all roofs. Choose $L'$ first, then force each rounding error probability below the desired tolerance divided by $2L'$ before taking a union.

The finite labeling argument uses mixing of all orders twice: first to bound the supremum of each nontrivial balanced sign moment away from one by separating the time clusters, then to factor the expanded products of signs for delayed blocks. The Poisson step instead uses independence of marks by construction. The target is never required to mix beyond order two.
