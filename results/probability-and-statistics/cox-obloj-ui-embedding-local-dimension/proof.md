# Setting and questions

Let $B_t$ be the simple symmetric random walk from zero with its natural filtration. Fix $N\ge1$, let $I_N=\{-N,\ldots,N\}$, $d=2N+1$, and $\eta_N=\inf\{t:B_t\notin I_N\}$. Following Cox and Obłój (Cox and Obłój 2008, Theorem 7), let $S_N\subset\mathbb R^d$, their $S^{(2N+1)}$, consist of vectors $p=(\mathbb P(B_\tau=i))_{i\in I_N}$ from uniformly integrable embedded laws supported on $I_N\cup\{\pm(N+1)\}$. The two boundary masses are determined by total mass and centering. Their concluding section asks about volume, local geometry and the relation between these sets:

> *We have not considered the local dimension of the sets in higher dimensions. We would also like to understand the relationship (e.g. as projections) between the sets for different values of $N$.*

The one-dimensional version has already been treated in their paper. We answer local geometry and natural coordinate projections in all dimensions here, and give an effective volume approximation rather than a closed-form numerical volume.

Equivalently, $S_N$ uses precisely stopping times $\tau\le\eta_N$. Indeed, uniform integrability implies $B_{\tau\wedge t}=\mathbb E[B_\tau\mid\mathcal F_t]$, whose range is in $[-(N+1),N+1]$. A continuation at the boundary with positive probability would contradict this range after the next outward step. The converse follows by boundedness.

Regard each stopping strategy as a sequence of stop/continue bits on all finite walk histories inside $I_N$, assigning bits even to unreachable nodes and requiring stopping at the boundary. This countable product is compact. A block of $2(N+1)$ successive positive steps exits the interval from any interior site, so $$\mathbb P(\eta_N>T)\le\delta_T:=
 (1-2^{-2(N+1)})^{\lfloor T/(2(N+1))\rfloor}.$$ Strategies agreeing through time $T$ have interior mass vectors at sup-distance at most $\delta_T$. Thus the law map is continuous and $S_N$ is compact.

# A rational box of admissible laws

We record an explicit construction also covering small $N$. Choose $L$ with $2^L\ge d$. The $2^L$ paths of $L$ positive or negative round trips $+-, -+$ are distinct histories returning to zero. Assign one to each $i\in I_N$, and extend it by its shortest deterministic path to $i$. Other paths run until the boundary without interior stops.

At each assigned $i$, choose two distinct length-four loops at $i$ staying in $I_N$. For a nonextreme site use $+-+-, -+-+$; at an extreme use inward–outward–inward–outward and inward–inward–outward–outward. Paths deviating from these prescribed loops run to the boundary. Five successive blocks produce 32 available histories at $i$. At each subsequent generation one may stop any digit $e_j\in\{0,\ldots,15\}$ of the live histories: the next generation has at least $2(32-15)\ge32$ histories. The resulting stopped mass at $i$ is $$2^{-2L-|i|}\sum_{j=0}^\infty e_j16^{-5-j}.$$ Base-sixteen expansions cover in particular the interval $[0,2^{-2L-|i|}16^{-5}]$. The assigned histories are disjoint, hence $S_N$ contains $[0,b_N]^d$, where $b_N=2^{-2L-N}16^{-5}$. From any interior starting site $i$, reserve the shortest path to zero and run this strategy there, sending all other histories to the boundary. This gives the common achievable box $[0,c_N]^d$, $c_N=2^{-N}b_N$, for every starting site. No external randomization is used.

# Local geometry



**Theorem 1**. *A point $p\in S_N$ is nonisolated exactly when it has an embedding with unbounded stopping time. For every nonisolated point and all sufficiently small $r>0$, $S_N\cap B_\infty(p,r)$ contains an axis-aligned cube of side at least $c_Nr/4$. Thus its local Hausdorff dimension and local volume exponent are $d$, and the boundary of $S_N$ has Lebesgue measure zero. Isolated points have local Hausdorff dimension zero.*





*Proof.* For nonisolated $p$, choose distinct $p_m\to p$ and corresponding strategies. By compactness a subsequence tends to a strategy embedding $p$. If its stopping time were bounded by $T$, every reachable history would stop by $T$. The convergent strategies eventually agree on all those finitely many nodes and would give the same law, a contradiction.

Conversely, an embedding of unbounded stopping time has a live path cylinder at every depth $H$, of probability $2^{-H}$, ending at an interior site. Replace the continuation of that cylinder by any rooted-site box strategy from the preceding section, leaving every other history unchanged. This realizes a translated cube of side $c_N2^{-H}$ consisting of mass vectors at sup-distance at most $2^{-H}$ from $p$. For $r/4\le2^{-H}\le r/2$, the cube lies in the claimed ball. Such a point is nonisolated.

The local volume lower bound follows from the cube, the upper from the ambient ball. Every isolated point is locally a singleton, and the collection of isolated points is countable. At every nonisolated boundary point the cube supplies a uniformly positive relative volume of interior at every small scale, so the boundary has no density-one point there. The Lebesgue density theorem gives zero boundary measure. ◻



In particular $S_N$ is the union of the closure of its interior and its isolated points. The statement about volume exponents concerns nonisolated points; a singleton itself has zero Lebesgue measure.

# Natural coordinate projections

For $0\le M<N$, write $\pi_M$ for restriction to coordinates $I_M$, and $\Delta_M=\{p\in[0,1]^{2M+1}:\sum p_i\le1\}$.



**Theorem 2**. *The projected sets are nested with $$S_M\subsetneq\pi_M S_N\subseteq\Delta_M,\qquad
 d_{H,\infty}(\pi_M S_N,\Delta_M)=\Theta_M(1/N)
 \quad(N\to\infty).$$ Here $S_0=\{0,1\}$ denotes our degenerate model for the interval endpoints $\pm1$, distinct from the original three-atom slice supported on $\{-2,0,2\}$.*





*Proof.* Stopping in the smaller interval is permitted in the larger. If the walk does not stop at time zero, the mass stopped at zero before $\eta_M$ is at most $1-1/(M+1)$, by gambler’s ruin from the first site. Otherwise that mass is one, since the initial sigma-field is trivial. Stopping at the first return to zero or $\eta_N$ yields mass $1-1/(N+1)$, between the two possibilities for $S_M$. This proves strictness. The target having just mass $1-1/[2(N+1)]$ at zero lies in $\Delta_M$ and has sup-distance at least $1/[2(N+1)]$ from $\pi_M S_N$.

For the upper bound, partition $[0,1)$ into intervals of lengths $p_i$ for the desired labels $i\in I_M$ and one leftover label. Use the independent signs of the walk increments as binary digits to select a label. Let $T$ be the first depth where the indicated dyadic cell is entirely in one interval. There are at most $2M+1$ interior breakpoints, so $\mathbb P(T>t)\le(2M+1)2^{-t}$, and $\mathbb E T$ is uniformly bounded in the target. The selected label has the prescribed law. If the boundary is reached before selection, stop there. Otherwise, for label $i$, stop upon first subsequent hitting of $i$ or the boundary; for the leftover label stop at the boundary. This is a stopping time at most $\eta_N$, defined using only the actual walk.

The projected probability at $i$ differs from its target only when the label is selected but the walk exits before hitting $i$. The possibility $T\ge\eta_N$ has probability at most $\mathbb ET/(N+1)$. Given $T<\eta_N$ and selected $i$, gambler’s ruin bounds the failure probability by $|B_T-i|/(N+1-M)\le (T+M)/(N+1-M)$. The total error is $O_M(1/N)$ uniformly over all labels and targets. Nesting of the projections follows from the same inclusion of stopping strategies. ◻



# Effective volume approximation

The volume in the interior-mass coordinates is computable by finite rational bounds. Enumerate prefix strategies through depth $T$. For each let $a$ be the mass vector stopped at interior sites so far. Finishing all remaining histories at the boundary shows $a\in S_N$; every continuation lies in $a+[0,\delta_T]^d$. Their finite union $O_T$ covers $S_N$ and lies in its $\delta_T$-neighborhood, so its volume tends to $|S_N|$. Intersect all outer bounds through depth $T$ to have decreasing bounds.

For inner bounds, enumerate finite prefix strategies with a selected surviving cylinder at some depth $H\le T$ left for the rooted-site box, and finish all other live histories at depth $T$ at the boundary. This realizes rational boxes $a+2^{-H}[0,c_N]^d\subset S_N$, where $a$ is the finite-prefix mass from the other histories. Let $J_T$ accumulate all these boxes through $T$. For every nonisolated point $p$ and radius $r$, take an unbounded embedding, a surviving depth $H$ with $r/8\le2^{-H}\le r/4$, and $T$ large with $\delta_T\le2^{-H}$. Truncating other histories to the boundary changes their contribution by at most $\delta_T$. Thus an enumerated inner cube of side $c_N2^{-H}$ lies within $B_\infty(p,r)$. Density again shows that $S_N\setminus\bigcup_T J_T$ has measure zero. Consequently $$|S_N|=\lim_{T\to\infty}|J_T|
       =\lim_{T\to\infty}|\bigcap_{t\le T}O_t|.$$ Both approximations are finite rational box-volume computations, and the gap eventually falls below any prescribed positive tolerance. This supplies a certified algorithm, not a closed formula or an efficient large-$N$ computation.

# Related Work

Cox and Obłój (Cox and Obłój 2008) established the stopping-path matrix representation, a self-similar description and positive volume in higher dimensions. They computed the one-dimensional length and local-dimension alternatives. The arguments here use the compact stopping-strategy space, replacement of one surviving cylinder, and binary label selection to obtain full local geometry and a quantitative projection relation for all larger intervals.

# AI Usage

OpenAI Dot developed the explicit box construction, local replacement, projection estimate, and certified volume approximation, and drafted the note.

# AI Reviewers

A separate OpenAI Dot review checked the exact original scope, compactness and cylinder arguments, loop capacity, volume convergence, and gambler’s-ruin projection estimate. No human or proof-assistant verification is claimed.





Cox, A. M. G., and Jan Obłój. 2008. “Classes of Measures Which Can Be Embedded in the Simple Symmetric Random Walk.” *Electronic Journal of Probability* 13: 1203–28. <https://doi.org/10.1214/EJP.v13-516>.




