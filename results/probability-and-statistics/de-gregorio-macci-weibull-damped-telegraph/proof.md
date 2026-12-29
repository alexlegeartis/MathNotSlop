# Large and Moderate Deviations for a Scale-Damped Weibull Telegraph Process (2013)

Alexey Kravatskiy

Research led by OpenAI Dot; independently reviewed.

## 1. The original question

[De Gregorio–Macci (2013), arXiv:1310.7332v1, Section 5.2, pp. 10–11](https://arxiv.org/pdf/1310.7332v1#page=11), published in [*Modern Problems in Insurance Mathematics* (2014), pp. 275–289](https://doi.org/10.1007/978-3-319-06653-0_17), explicitly propose investigating a damped telegraph process with heavy-tailed Weibull holding times. They also ask about a finite quadratic moderate-deviation rate for their original exponentially damped model at speed $1/a_t$ and normalization $\sqrt{a_t/t}[D(t)-\mathbb E D(t)]$, for every $a_t\to0$ with $ta_t\to\infty$.

> For instance one could consider heavy tailed Weibull distributed holding times.

Consider a particle starting at zero, moving at alternating velocities $c_+>0$ and $-c_-<0$, with $k$-th holding times $Y_{+,k}/k$ and $Y_{-,k}/k$. The two sequences consist of independent copies of independent positive random variables $Y_+,Y_-$, and the initial sign is independently chosen, possibly deterministically. In the exact Weibull case $\Pr(Y_\pm>y)=e^{-(\lambda_\pm y)^{\beta_\pm}}$, $0<\beta_\pm<1$. This extension divides each Weibull scale by $k$, retaining the linear shrinking means of the original model. It is not the different convention multiplying the cumulative Weibull hazard by $k$.

A large-deviation principle with speed $s(t)\to\infty$ means the upper bound on closed sets and lower bound on open sets for log probabilities divided by $s(t)$. A good rate function has compact sublevel sets.

The central observation is that centering the process by its deterministic limiting drift leaves an almost surely convergent displacement. A single unusually long first holding interval furnishes rare deviations, and the centered remainder stays bounded. 

## 2. Statement

Let $c_+,c_->0$. Suppose


$$
\lim_{y\to\infty}y^{-\beta_\pm}\log\Pr(Y_{\pm,1}>y)=-\kappa_\pm,
\quad 0<\beta_\pm\le1,\quad 0<\kappa_\pm<\infty.
\tag{1}
$$


Set $m_\pm=EY_{\pm,1}$, $r=m_+/(m_++m_-)$, and let


$$
\mu=(c_++c_-)r-c_-,\qquad v_+=c_+-\mu>0,\quad v_-=c_-+\mu>0.
\tag{2}
$$


The alternating path $D(t)$ described above is well defined for every time. Its centered displacement $E(t)=D(t)-\mu t$ converges almost surely and in $L^2$ to a finite random variable of mean zero; $ED(t)-\mu t\to0$.

For every $b(t)>0$ tending to infinity with $b(t)/t\to0$, if $\beta_+=\beta_-=\beta$, the variables $E(t)/b(t)$ obey a full LDP at speed $b(t)^\beta$ with good rate


$$
J(x)=
\begin{cases}
\kappa_+(x/v_+)^\beta,&x\ge0,\\
\kappa_-((-x)/v_-)^\beta,&x<0.
\end{cases}
\tag{3}
$$


For $b(t)=t$ the same statement holds on $[-v_-,v_+]$, with rate $+\infty$ outside this interval. If the two shapes differ, the directional tail and local exponents are given by the same formulas with their respective speeds $b(t)^{\beta_+}$ and $b(t)^{\beta_-}$. More precisely, for $x>0$ (and $x<v_+$ when $b=t$),


$$
\lim_{t\to\infty}b(t)^{-\beta_+}\log\Pr(E(t)/b(t)>x)
=-\kappa_+(x/v_+)^{\beta_+},
\tag{4}
$$


and there is the analogous lower-tail statement for $x<0$. At the common speed $b(t)^{\min(\beta_+,\beta_-)}$, there is a good LDP whose finite rate is the appropriate expression in (3) on the side having the smaller shape, zero at the origin, and infinite on the open opposite half-axis; if $b=t$, intersect the finite-rate domain with the same compact support interval. This last assertion is not a two-speed LDP at a single common rate on both sides.

For ordinary Weibull scale parameters $\lambda_\pm$ of common shape $\beta$, $m_\pm=\Gamma(1+1/\beta)/\lambda_\pm$ and $\kappa_\pm=\lambda_\pm^\beta$. Hence $\mu=(\lambda_-c_+-\lambda_+c_-)/(\lambda_++\lambda_-)$, and at speed $t^\beta$ the rate for $D(t)/t$ is


$$
I_\beta(z)=
\begin{cases}
[(\lambda_++\lambda_-)|z-\mu|/(c_++c_-)]^\beta,&-c_-\le z\le c_+,\\
+\infty,&\text{otherwise}.
\end{cases}
\tag{5}
$$


In particular this is the $\beta$th power of the rate in the original exponential Proposition 4.1. In contrast to an undamped process, the rate separates into the two one-holding costs and no i.i.d. renewal-time argument is needed.

All moderate-scale LDPs above remain true if $E(t)$ is replaced by $D(t)-ED(t)$. For the exact original exponential model ($\beta=1$), the rate at speed $b(t)$ is


$$
J(x)=\frac{\lambda_++\lambda_-}{c_++c_-}|x|.
\tag{6}
$$


The proposed Gaussian MDP is false for every permitted sequence $a_t$: with precisely the normalization in the source, only the degenerate rate $J_0(0)=0$, $J_0(x)=+\infty$ for $x\ne0$ holds at speed $1/a_t$. The natural nondegenerate speed for this normalization is $\sqrt{t/a_t}$, with rate (6).

## 3. Convergence of the centered path

Write $H_n=\sum_{k=1}^n1/k$ with $H_0=0$, and


$$
S^\pm_n=\sum_{k=1}^n (Y_{\pm,k}-m_\pm)/k,\quad S^\pm_0=0.
$$


Assumption (1) implies finite moments of all positive orders, by tail integration. Thus the $S^\pm_n$ are square-integrable martingales and their variances are bounded by $\operatorname{Var}(Y_{\pm,1})\sum_{k\ge1}k^{-2}$. Each converges almost surely and in $L^2$, with an almost surely finite maximal absolute value that belongs to $L^2$ by Doob's inequality. The cumulative holding times of each sign equal $m_\pm H_n+S^\pm_n$, tending to infinity. In particular switching times have no finite accumulation, even if a holding time distribution has atoms.

Let $T_+(t)$ and $T_-(t)$ be the times spent in each velocity up to $t$, summing to $t$, and set


$$
I(t)=T_+(t)-rt=(1-r)T_+(t)-rT_-(t).
$$


Then $E(t)=(c_++c_-)I(t)$. At a switching endpoint let $n_\pm$ be the numbers of completed intervals of the two signs. They differ by at most one, regardless of the initial sign. Writing $\gamma=(1-r)m_+=rm_->0$, we have the exact identity


$$
I(t)=(1-r)S^+_{n_+}-rS^-_{n_-}+\gamma(H_{n_+}-H_{n_-}).
\tag{7}
$$


The last difference has absolute value at most one and tends to zero as the switching time tends to infinity. Both counts tend to infinity. On each holding interval $I(t)$ is affine, so between endpoint times it lies between the two endpoint values. Consequently


$$
I(t)\longrightarrow (1-r)S^+_\infty-rS^-_\infty
\quad\text{a.s. and in }L^2,
\tag{8}
$$


where $L^2$ convergence follows by domination with the maximal bounds above. The limit has mean zero. In particular $E(t)$ is uniformly bounded in $L^2$ and $ED(t)-\mu t\to0$.

## 4. Weighted centered maximal estimate

The following directly proves the sharp exponential-scale upper bound even though the deterministic weights $1/k$ are not summable. Let $Y_k$ be independent copies of $Y>0$ with $\log\Pr(Y>y)/y^\beta\to-\kappa$, $0<\beta\le1$, $m=EY$; put $S_n=\sum_{k\le n}(Y_k-m)/k$ and $S_0=0$. Then


$$
\limsup_{x\to\infty} x^{-\beta}\log\Pr(\sup_{n\ge0}S_n>x)\le-\kappa,
\tag{9}
$$


and, for each fixed $\theta>0$, some finite $C_\theta$ satisfies


$$
\Pr(\sup_{n\ge0}(-S_n)>x)\le C_\theta e^{-\theta x}.
\tag{10}
$$



Proof of (9). Fix $0<c<\kappa_0<\kappa$. For all sufficiently large $x\ge1$,


$$
\Pr(\exists k\ge1:Y_k/k>x)\le\sum_{k\ge1}e^{-\kappa_0(kx)^\beta}
\le e^{-\kappa_0 x^\beta}\sum_{k\ge1}e^{-\kappa_0(k^\beta-1)}
\tag{11}
$$


and the series is finite. For fixed $x$, define independent truncated variables


$$
A_{k,x}=(Y_k/k)\mathbf1_{\{Y_k/k\le x\}}-m/k,\qquad
\theta_x=cx^{\beta-1}.
$$


They have nonpositive mean. For $0\le z\le x$, $\theta_x z\le c z^\beta$. Since $(A_{k,x})_+$ is bounded by the truncated $Y_k/k$,


$$
E[A_{k,x}^2\exp(\theta_x(A_{k,x})_+)]
\le k^{-2}E[(Y+m)^2e^{cY^\beta}]=C_0/k^2.
\tag{12}
$$


The expectation is finite because $c<\kappa$; this follows by integration by parts of the nonnegative increasing function $(y+m)^2e^{cy^\beta}$ against the tail. Using $e^u\le1+u+\tfrac12u^2 e^{u_+}$ for all real $u$, we get


$$
Ee^{\theta_x A_{k,x}}\le\exp(C_0\theta_x^2/(2k^2)).
$$


Independence gives a nonnegative supermartingale starting at one,


$$
M_n=\exp\{\theta_x\sum_{k=1}^n A_{k,x}
-\tfrac12 C_0\theta_x^2\sum_{k=1}^n k^{-2}\}.
$$


For any fixed finite horizon, the event that the truncated sum exceeds $x$ entails $M_n>e^{\theta_x x-C_1\theta_x^2}$ for some $n$, with $C_1=\tfrac12 C_0\sum k^{-2}$. The supermartingale maximal inequality, followed by increasing the horizon to infinity, gives probability at most $e^{-\theta_x x+C_1\theta_x^2}$. Except on (11), every truncated sum is equal to $S_n$. Thus the probability in (9) is bounded by the sum of (11) and this last exponential. As $x\to\infty$, $\theta_x x=c x^\beta$ and $\theta_x^2=o(x^\beta)$. Taking the logarithmic upper limit and then $c\uparrow\kappa$ (with $\kappa_0$ chosen between $c$ and $\kappa$) gives (9).

For (10), apply the same Taylor bound with the centered increments $B_k=(m-Y_k)/k$, now $B_k\le m/k$, without truncation. For each fixed $\theta>0$,


$$
Ee^{\theta B_k}\le1+\tfrac12\theta^2 e^{\theta m} E[(m-Y)^2]/k^2
\le \exp(C'_\theta/k^2)
$$


for a finite constant $C'_\theta$. The identical maximal inequality, with compensator $C'_\theta\sum_{k\le n}k^{-2}$, gives (10), $C_\theta=\exp(C'_\theta\sum k^{-2})$.

The matching lower bound for (9), if desired, uses $S_1=Y_1-m$. In the ensuing application we instead use a local one-interval lower event, which is essential for the full LDP.

## 5. Uniform upper bounds for the path

Equation (7), the harmonic-difference bound, and affine interpolation give for every realization


$$
\sup_{t\ge0} I(t)
\le (1-r)\sup_{n\ge0} S^+_n+r\sup_{n\ge0}(-S^-_n)+\gamma.
$$


All suprema here are nonnegative (they include $n=0$). Fix $0<\epsilon<1$. If the left side exceeds $x>\gamma$, one of the first two terms exceeds respectively $(1-\epsilon)(x-\gamma)$ and $\epsilon(x-\gamma)$. By (9), (10) the log upper exponent at speed $x^{\beta_+}$ is at most $-\kappa_+[(1-\epsilon)/(1-r)]^{\beta_+}$, because the second term may use arbitrary $\theta$ and is thus superexponentially small on this scale (including when $\beta_+=1$). Letting $\epsilon\downarrow0$, and passing to $E=(c_++c_-)I$, gives


$$
\begin{split}
\limsup_{u\to\infty}u^{-\beta_+}\log\Pr(\sup_{t\ge0}E(t)>u)&\le-\kappa_+/v_+^{\beta_+},\\
\limsup_{u\to\infty}u^{-\beta_-}\log\Pr(\sup_{t\ge0}[-E(t)]>u)&\le-\kappa_-/v_-^{\beta_-}.
\end{split}
\tag{13}
$$


The second statement comes from reversing the signs. This proves uniform one-sided tails and, in particular, all finite moment bounds for $\sup_{t\ge0}|E(t)|$. It provides exponential tightness for $E(t)/b(t)$ on the whole line at the speed in Section 2; at $b=t$ compact support already follows from the velocity bounds.

## 6. Local lower bound by a single exceptionally long interval

Take $x>0$, and let $b(t)\to\infty$ with $b(t)/t\to0$, or $b(t)=t$ and $x<v_+$. Put $\delta=x/v_+>0$. For each sufficiently small $\eta>0$, $\delta-\eta>0$ and when $b=t$ also $\delta+\eta<1$. The independent holding $Y_{+,1}$ satisfies


$$
\lim_{t\to\infty} b(t)^{-\beta_+}\log
\Pr\big((\delta-\eta)b(t)<Y_{+,1}\le(\delta+\eta)b(t)\big)
=-\kappa_+(\delta-\eta)^{\beta_+}.
\tag{14}
$$


Indeed the probability is the difference of the two survival probabilities, and by (1) the upper-threshold one divided by the lower-threshold one tends to zero exponentially at speed $b(t)^{\beta_+}$. No density assumption is needed.

All other variables, including the initial sign, are independent of $Y_{+,1}$. At any switching endpoint after completion of the first positive interval, $n_+\ge1$. On deleting its contribution from (7), we obtain


$$
I(t)-(1-r)Y_{+,1}
=(1-r)\sum_{k=2}^{n_+}(Y_{+,k}-m_+)/k-rS^-_{n_-}
+\gamma(H_{n_+}-H_{n_-}-1).
\tag{15}
$$


The supremum of the absolute value of the right-hand side over all switching endpoints of this type is bounded by the random variable


$$
B=(1-r)\sup_{j\ge1}\left|\sum_{k=2}^j(Y_{+,k}-m_+)/k\right|
+r\sup_{j\ge0}|S^-_j|+2\gamma.
$$


(Empty sums for $j=1$ are zero.) This random variable is almost surely finite, measurable with respect to the other variables only, and the bound is uniform over the chosen value of $Y_{+,1}$. The affine interpolation extends the same bound to every time from completion of that interval onward, since both enclosing endpoints then obey (15). Choose a finite $M$ so large that $\Pr(B\le M,Y_{-,1}\le M)>0$. This event is independent of (14). The first positive interval starts at time zero or $Y_{-,1}$, depending on the initial sign. On the two events, it finishes by $M+(\delta+\eta)b(t)$, which is at most $t$ for all sufficiently large $t$. Hence on their intersection


$$
|E(t)-v_+Y_{+,1}|\le(c_++c_-)M.
\tag{16}
$$


For any open neighborhood $U$ of $x$, sufficiently small $\eta$ and sufficiently large $t$ ensure $E(t)/b(t)\in U$. Multiplying the probability in (14) by the fixed positive probability of the other event, we get the desired local lower bound. Letting $\eta\downarrow0$ yields


$$
\liminf_{t\to\infty}b(t)^{-\beta_+}\log\Pr(E(t)/b(t)\in U)
\ge-\kappa_+(x/v_+)^{\beta_+}.
\tag{17}
$$


For negative $x$ with the corresponding interior condition, reverse the two signs. At zero the lower exponent is zero, because $E(t)/b(t)\to0$ almost surely. When $b=t$, neighborhoods of either endpoint contain interior points approaching that endpoint, and the finite-sided expression is continuous up to it. Thus the local lower bound holds at the endpoints with finite rate even if the exact endpoint itself has probability zero for a particular deterministic initial sign.

## 7. Full LDP, correct moderate deviations, and level crossing

For equal shapes, (13) bounds the probability of every closed subset of either open half-axis away from zero at the correct exponent, using the point of least absolute value, or a slightly smaller positive threshold when needed for a strict inequality. If a closed set contains zero the required upper bound is trivial. If $b=t$, restrict it to the compact support interval; if the intersection is empty its probability is zero. Splitting a general closed set into its positive and negative parts and summing their probabilities gives the required upper bound for its infimum rate. The lower bound for each open set follows from (17) at every point therein with finite rate, including zero and endpoints, then taking the supremum of these lower bounds. The rate is good by its explicit monotone power form. When shapes differ, the same arguments at the respective one-sided speeds prove (4) (use a nearby larger positive point for the lower bound). At the minimum-shape speed the faster side has infinite rate by (13), leaving only the slower side and zero; local lower bounds there and the same closed-set splitting prove the claimed LDP. The compact support interval in the $b=t$ case is $[-v_-,v_+]$, from $-c_-t\le D(t)\le c_+t$.

From Section 3, $ED(t)-\mu t\to0$, so subtracting this deterministic difference divided by $b(t)$ leaves every LDP unchanged. Explicitly enlarge a closed set by a closed $\epsilon$-neighborhood for large $t$ and then let $\epsilon\downarrow0$, using the good rate and exponential tightness; shrink a local open neighborhood for the lower bound. For the original question $a_t\to0$, $ta_t\to\infty$, take $b(t)=\sqrt{t/a_t}$, so $Z_t=(D(t)-ED(t))/b(t)$, $b(t)\to\infty$ and $b(t)/t=1/\sqrt{ta_t}\to0$. Since $a_t b(t)=\sqrt{ta_t}\to\infty$, (13) with $\beta=1$ gives, for every $\epsilon>0$,


$$
\limsup_{t\to\infty} a_t\log\Pr(|Z_t|>\epsilon)=-\infty.
\tag{18}
$$


As $Z_t\to0$ in probability, this gives the full degenerate LDP at the requested speed, and contradicts the proposed finite quadratic lower bound on any bounded open interval separated from zero. The actual nondegenerate rate and speed are (6) and $b(t)$, respectively. This is true for every allowed $a_t$, not only a selected subsequence.

A level-crossing calculation also follows. If $\mu\le0$, let $Q=\sup_{t\ge0}D(t)$, which is finite almost surely by (13). If $D(t)>q>0$, then $t>q/c_+$ and $E(t)>q-\mu t\ge (c_+-\mu)q/c_+$. Applying (13) to the supremum gives the upper exponent $-\kappa_+c_+^{-\beta_+}$. In the other direction, restrict $Y_{-,1}\le M$ with positive probability, independent of $Y_{+,1}$. If $Y_{+,1}>(q+c_-M)/c_+$, the path passes level $q$ no later than its first positive holding endpoint, irrespective of the initial sign. Assumption (1) gives the matching lower exponent, proving


$$
\lim_{q\to\infty}q^{-\beta_+}\log\Pr(Q>q)=-\kappa_+ c_+^{-\beta_+}.
\tag{19}
$$


This agrees with [De Gregorio–Macci (2013), Proposition 4.2](https://arxiv.org/pdf/1310.7332v1#page=8) for exponential holds under its negative drift condition. It makes no claim of finite crossing supremum when $\mu>0$, where (8) implies the supremum is infinite.


## 8. Exact exponential density

The particular exponential answer to the Gaussian moderate-deviation question follows directly from the earlier exact density in [De Gregorio–Macci, Lemma 3.1, pp. 3–4](https://arxiv.org/pdf/1310.7332v1#page=4). If $\tau=(c_-t+z)/(c_++c_-)$, $U=e^{-\lambda_+\tau}$, $V=e^{-\lambda_-(t-\tau)}$ and $K=(\lambda_++\lambda_-)/(c_++c_-)$, the density is $UV$ times a bracket bounded above by $\lambda_++\lambda_-$, divided by $(c_++c_-)(U+V-UV)^2$. Since $U+V-UV\ge\max(U,V)$,



$$
p(z,t)\le K\,UV/\max(U,V)^2=K e^{-K|z-\mu t|}.
$$



The atoms at the two velocity endpoints have the same exponential tail bound. At sublinear shifts $z-\mu t=O(b(t))$, both $U,V\to0$ uniformly as $t\to\infty$, the numerator's bracket is eventually at least $(\lambda_++\lambda_-)/2$, and $U+V-UV\le2\max(U,V)$. Therefore $p(z,t)\ge(K/8)e^{-K|z-\mu t|}$ there. Integration gives the linear rate at speed $b(t)$, including the exact normalization posed by the authors. The uniform exponential tail also implies that centering by the mean rather than $\mu t$ changes the displacement by a bounded amount. The exponential MDP is thus a direct prior-implied companion, not an additional new result.

## Related Work

[Di Crescenzo–Martinucci (2010)](https://doi.org/10.1239/jap/1269610818) derived the law for the original exponentially damped model and a logistic stationary distribution in a special case. [Macci (2016)](https://doi.org/10.1016/j.spl.2015.12.016) studies a different exponentially damped Bernoulli-velocity model and nondamped models.

[Duffy–Sapozhnikov (2008), Theorem 2](https://doi.org/10.1239/jap/1208358955) establishes the Weibull LDP for i.i.d. undamped on/off sojourns. After affine rescaling its rate coincides with our common-shape rate in equation (5) when the two Weibull scales agree. The new theorem addresses different, harmonic-weighted holds and also supplies the moderate-scale and unequal-shape conclusions. [Ratanov (2013), arXiv:1303.2796v1](https://arxiv.org/pdf/1303.2796v1#page=10) treats a memory-damped jump-telegraph process with fixed alternating holding laws and a Weibull example, not harmonic scale damping or this LDP.

The large-jump and truncation techniques are classical; see [Gantert–Ramanan–Rembart (2014)](https://doi.org/10.1214/ECP.v19-3266) and [Aurzada (2020), Theorem 2.1](https://arxiv.org/pdf/1907.07386v2#page=3). Aurzada's theorem treats bounded-total-weight nonnegative infinite sums, unlike the centered nonsummable harmonic weights here. The proof of the maximal estimate is included to avoid requiring such an assumption.

The theorem is about the explicitly suggested Weibull law with scale $1/k$ damping and the stated logarithmic Weibull-tail extension. It does not purport to settle every unspecified heavy-tailed law or alternative damping. The 2013 preprint's question and model were verified directly; the 2014 chapter's bibliographic record and closely related literature were checked, but not every later full text was accessible. No absolute novelty is claimed.

## AI Usage

OpenAI Dot developed the centered-harmonic-sum argument, the weighted maximal estimate and the one-holding local lower bound, checked the exact question, and prepared the note.

## AI Reviewers

A separate OpenAI Dot researcher independently audited the weighted martingale estimates, interpolation, common and unequal shape rates, centering, endpoint and level-crossing cases, and the original source and related literature. The independent review identified the direct implication of the original exponential density for the Gaussian moderate-deviation question and clarified the related undamped and memory-damped precedents. No formal proof-assistant verification is claimed.
