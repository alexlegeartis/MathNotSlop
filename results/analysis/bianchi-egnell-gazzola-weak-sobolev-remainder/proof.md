# Critical weak Sobolev remainder with the p-power (1991)

Alexey Kravatskiy

Research led by OpenAI Dot

## Original question

[Bianchi and Egnell (1991), p. 19](https://people.dimai.unifi.it/bianchi/lavori/bianchi_egnell_sobolev.pdf#page=2) noted that the bounded-domain weak-norm remainder of Brézis and Lieb had not been extended from $p=2$ to general $p$. [Gazzola (2003), Open Problem 5, p. 332](https://gazzola.faculty.polimi.it/one.pdf#page=6) explicitly posed the $W^{1,m}$ version:

> *Prove the result in [2] in the $W^{1,m}$ setting*, with a weak $L^{m_R}$ remainder, where $m_R=n(m-1)/(n-m)$.

The requested inequality on every bounded domain is
$$
 \|\nabla u\|_{L^m(\Omega)}^m\geq S\|u\|_{L^{m^*}(\Omega)}^m
 +C\|u\|_{L_w^{m_R}(\Omega)}^m,\qquad
 u\in W_0^{1,m}(\Omega).
$$
Here $S$ denotes the sharp powered constant. The question is distinct from Bianchi–Egnell's stronger global gradient-distance conjecture and Gazzola's Open Problem 6.

## Theorem

Let $1<p<n$, $p^*=np/(n-p)$, $q=n(p-1)/(n-p)$, and let $S>0$ be the sharp unpowered Sobolev constant, so $\|\nabla u\|_p\ge S\|u\|_{p^*}$. For an open set $\Omega\subset\mathbb R^n$ with $0<|\Omega|<\infty$, put
$$
 W_q(u)=\sup_{t>0}t\,|\{x\in\Omega:|u(x)|>t\}|^{1/q}.
$$
There is $c=c(n,p)>0$ such that every $u\in W_0^{1,p}(\Omega)$ satisfies
$$
 \|\nabla u\|_p^p-S^p\|u\|_{p^*}^p
 \ \geq\ c|\Omega|^{-1/q}W_q(u)^p. \tag{1}
$$
If $q>1$, the same estimate, with a different constant, holds with the equivalent norm
$$
 N_q(u)=\sup_{\substack{E\subseteq\Omega\\0<|E|<\infty}}
       |E|^{-1+1/q}\int_E |u|.
$$
For $q\leq1$, (1) holds with the distribution-function definition $W_q$, but fails with the set-average expression $N_q$ even on the unit ball.

The conventional norm range is $p>2n/(n+1)$, including the range $n>p>2-1/n$ of Gazzola's preceding theorem. The new power is for $1<p<2$; the $p\ge2$ case is already contained in earlier endpoint estimates.

## Proof

Write $D(u)=\|\nabla u\|_p^p-S^p\|u\|_{p^*}^p$. We first record the relevant form of the existing stability estimates.

**Local estimate.** For a nonnegative radially nonincreasing $u$ on $\mathbb R^n$ with $\|u\|_{p^*}=1$ and sufficiently small $D(u)$, there is a positive centered Sobolev extremal $v$ with $\frac12\leq\|v\|_{p^*}\leq2$ and $\|\nabla(u-v)\|_p$ small, such that, with $h=u-v$,
$$
 D(u)\geq c(n,p)\begin{cases}
 \displaystyle\int\min\{|\nabla h|^p,|\nabla v|^{p-2}|\nabla h|^2\},&p<2,\\[4pt]
 \displaystyle\int|\nabla h|^p,&p\geq2.
 \end{cases} \tag{2}
$$

Theorem 1.1 and Lemma 4.1 of [Figalli–Zhang (2022)](https://people.math.ethz.ch/~afigalli/papers-pdf/Sharp-gradient-stability-for-the-Sobolev-inequality.pdf) give a near-extremal minimizing
$$
 F_u(v)=\frac{1}{p^*}\int |v|^{p^*}
        -\frac{1}{p^*-1}\int |v|^{p^*-2}vu
$$
over the extremal manifold, with $h$ orthogonal to its tangent space in the weighted sense of their Definition 3.7. The minimizer has positive amplitude, since a nonpositive amplitude gives nonnegative $F_u$, whereas optimizing the amplitude of a positive extremal gives a negative value. At any positive amplitude and fixed scale the pairing $\int v^{p^*-1}u$ is strictly maximized at center zero. The layer-cake representation of $u$ expresses the pairing as integrals of a strictly decreasing radial kernel over centered balls. Translating such a ball decreases the integral strictly whenever the translation is nonzero and the ball has positive finite radius: the two difference sets have equal volume, and the kernel is larger on the interior difference. Since $u$ is nonzero in $L^{p^*}$, a positive measure set of levels has positive finite radius. Thus the minimizing extremal is centered.

For $p\ge2$, (2) is the local gradient estimate in Figalli–Zhang, Proposition 3.8(iii) and Section 4. For $p<2$ we retain the minimum integral in their proof. By amplitude and dilation invariance normalize the extremal to unit $L^{p^*}$ norm and scale one. Put
$$
 M=\int\min\{|\nabla h|^p,|\nabla v|^{p-2}|\nabla h|^2\},\qquad
 \epsilon=\|\nabla h\|_p.
$$
Let $Q$ denote the quadratic expression
$$
 \int\left[|\nabla v|^{p-2}|\nabla h|^2
  +(p-2)|w|^{p-2}(|\nabla u|-|\nabla v|)^2\right],
$$
where $w$ is as in Figalli–Zhang, Lemma 2.1: it is $\nabla v$ if $|\nabla u|\le|\nabla v|$, and otherwise
$$
 w=\left(\frac{|\nabla u|}
 {(2-p)|\nabla u|+(p-1)|\nabla v|}\right)^{1/(p-2)}\nabla v .
$$
The integrand of $Q$ is nonnegative, by the reverse triangle inequality and $(2-p)|w|^{p-2}\le|\nabla v|^{p-2}$. The exceptional point $\nabla v=0$ is null. Orthogonality to the amplitude direction and the Euler equation cancel the first variations. Lemma 2.1 yields, for small $\kappa>0$,
$$
 \|\nabla u\|_p^p-\|\nabla v\|_p^p
 \ge A_\kappa Q+c_0(\kappa)M,\qquad A_\kappa=\tfrac p2(1-\kappa).
$$
Set
$$
 I=\begin{cases}
 \displaystyle\int\frac{(v+C_1(\kappa)|h|)^{p^*}}{v^2+|h|^2}|h|^2,
       &p^*\leq2,\\[4pt]
 \displaystyle\int v^{p^*-2}|h|^2,&p^*>2 .
 \end{cases}
$$
Lemma 2.4, followed by concavity of $t^{p/p^*}$, gives
$$
 S^p(\|u\|_{p^*}^p-\|v\|_{p^*}^p)
 \le B_\kappa I+C_\kappa\|h\|_{p^*}^{p^*}\mathbf1_{\{p^*>2\}},
$$
where
$$
 B_\kappa=S^p\frac p{p^*}
 \left(\frac{p^*(p^*-1)}2+\kappa\right).
$$
Their Proposition 3.8(i)–(ii), for any fixed $\gamma>0$ and sufficiently small $\epsilon$, gives
$$
 Q+\gamma M\ge B I,\qquad B=(p^*-1)S^p+\lambda_0,\quad\lambda_0>0 .
$$
Choose $\kappa$ so small that $A_\kappa B>B_\kappa$ (at $\kappa=0$ the difference is $p\lambda_0/2$), and then choose $\gamma<c_0/(2A_\kappa)$. Subtracting the norm estimate from the gradient estimate therefore gives
$$
 D(u)\ge \tfrac{c_0}{2}M-C_\kappa\|h\|_{p^*}^{p^*}\mathbf1_{\{p^*>2\}}.
$$
For $p^*\le2$ this is the integral estimate retained in their Eq. (4.4). For $p^*>2$, split into $L=\{|\nabla h|<|\nabla v|\}$ and its complement $H$. Hölder's inequality gives
$$
 \left(\int_L|\nabla h|^p\right)^{2/p}
 \le\|\nabla v\|_p^{2-p}\int_L|\nabla v|^{p-2}|\nabla h|^2.
$$
On $H$, $M$ includes $\int_H|\nabla h|^p$, which is at least $(\int_H|\nabla h|^p)^{2/p}$ if $\epsilon\le1$. Thus $M\ge c\epsilon^2$, as in their Eq. (4.5). Since $\|h\|_{p^*}^{p^*}\le C\epsilon^{p^*}=o(\epsilon^2)$, the last term is absorbed while retaining a positive multiple of $M$. Scaling back proves (2). This uses the existing estimates of Figalli–Zhang, rather than a stronger global gradient-distance theorem.

**Radial estimate.** Extend $u$ by zero and take the Schwarz rearrangement of $|u|$. This preserves its distribution and $L^{p^*}$ norm, while decreasing gradient energy. We may therefore assume that $u$ is radial, nonnegative, nonincreasing, and supported in $B_R$, where $\omega_nR^n=|\Omega|$. Its radial representative is locally absolutely continuous for $r>0$ and vanishes at $R$. By homogeneity take $\|u\|_{p^*}=1$. Chebyshev's inequality gives
$$
 W_q(u)\le |\Omega|^{1/q-1/p^*},
 \qquad |\Omega|^{-1/q}W_q(u)^p\le1.
$$
The second relation uses $(p-1)/q=p/p^*$. Hence a deficit bounded below by a fixed positive number already proves (1).

For small $D=D(u)$ apply (2), writing its centered extremal as
$$
 \begin{aligned}
 v(r)&=a\lambda^{-\alpha}(1+(r/\lambda)^s)^{-\alpha},\\
 \alpha&=(n-p)/p,\qquad s=p/(p-1),\\
 \beta&=\alpha s=(n-p)/(p-1),\qquad T=a\lambda^{\beta-\alpha},
 \end{aligned}
$$
where $a$ is bounded above and below by positive constants. Directly,
$$
 v(r)\le Tr^{-\beta}\quad(r>0),\qquad
 -v'(r)\asymp Tr^{-\beta-1}\quad(r\ge\lambda).
$$
For $r>R$, $h'=-v'$, so both versions of (2) control the entire exterior gradient energy:
$$
 D\ge c\int_R^\infty |v'(r)|^p r^{n-1}\,dr. \tag{3}
$$
If $\lambda\ge R$, integrating on $[\lambda,\infty)$ gives a fixed positive multiple of $a^p$, impossible for sufficiently small $D$. Consequently $\lambda<R$, and (3) gives
$$
 D\ge cT^pR^{-\beta},\qquad
 T\le CD^{1/p}R^{\beta/p}, \tag{4}
$$
because $p(\beta+1)-n=\beta$.

On $H=\{0<r<R:|h'(r)|\ge|v'(r)|\}$, (2) controls $\int_H |h'|^p r^{n-1}dr$ by $CD$. On the complement of $H$, $|h'|<|v'|$. Since $u(R)=0$, it follows that
$$
 \begin{aligned}
 u(r)&\le 2v(r)+\int_{H\cap(r,R)}|h'(t)|\,dt\\
 &\le2Tr^{-\beta}
   +CD^{1/p}\left(\int_r^\infty t^{-(n-1)/(p-1)}\,dt\right)^{1-1/p}\\
 &\le2Tr^{-\beta}+CD^{1/p}r^{-\alpha}.
 \end{aligned}
$$
Here the second inequality is Hölder's inequality. Since $\beta-\alpha=\beta/p$, (4) implies
$$
 \sup_{0<r<R}r^\beta u(r)\le CD^{1/p}R^{\beta/p}.
$$
For a radially nonincreasing function its distribution quasi-norm at $q=n/\beta$ is $\omega_n^{1/q}\sup_{0<r<R}r^\beta u(r)$, with the equality at flat levels understood by taking limits of thresholds. We obtain
$$
 W_q(u)^p\le CDR^\beta=C'D|\Omega|^{1/q}.
$$
This proves (1) on restoring the normalization and undoing the rearrangement.

## Norm convention and sharpness

For $q>1$, layer cake gives $W_q\le N_q\le qW_q/(q-1)$. For $q\le1$ the power $-1+1/q$ is nonnegative, so the supremum defining $N_q$ is attained by taking the whole domain:
$$
 N_q(u)=|\Omega|^{-1+1/q}\|u\|_1 .
$$
We show that this quantity cannot replace $W_q$ in (1). On $B_1$ take
$$
 u_\lambda(r)=(v_\lambda(r)-v_\lambda(1))_+,\qquad
 v_\lambda(r)=\lambda^{-\alpha}(1+(r/\lambda)^s)^{-\alpha},
 \qquad \lambda\downarrow0.
$$
These functions belong to $W_0^{1,p}(B_1)$. Put $T_\lambda=\lambda^{\beta-\alpha}$. The gradient energy of $u_\lambda$ is at most that of $v_\lambda$; its loss of $p^*$-mass inside the ball is bounded by
$$
 p^*v_\lambda(1)\int v_\lambda^{p^*-1}
 \le CT_\lambda\lambda^\alpha=C\lambda^\beta .
$$
Indeed $\beta(p^*-1)=n+p/(p-1)>n$, so the integral is finite and scales as $\lambda^\alpha$. Its lost exterior mass is $O(\lambda^{n/(p-1)})=o(\lambda^\beta)$. The entire mass of $v_\lambda$ is constant, and $D(u_\lambda)\le C\lambda^\beta$ follows from the extremal equality.

If $q<1$, then $\beta>n$ and $\|u_\lambda\|_1\ge c\lambda^{n-\alpha}$ by integrating on $B_\lambda$. Thus
$$
 D(u_\lambda)/\|u_\lambda\|_1^p\le C\lambda^{p(\beta-n)}\longrightarrow0.
$$
If $q=1$, then $\beta=n$. On $\lambda\le r\le r_0$ for a fixed sufficiently small $r_0$, the truncated bubble is at least $cT_\lambda r^{-\beta}$. Hence $\|u_\lambda\|_1\ge cT_\lambda\log(r_0/\lambda)$, and the same ratio tends to zero since $T_\lambda^p=\lambda^\beta$. The distribution-function version (1), including $q\le1$, is therefore a genuine distinction. The same test functions also give sharpness against a higher weak exponent $Q>q$, since $W_Q(u_\lambda)\ge c\lambda^{n/Q-\alpha}$ and $\beta-p(n/Q-\alpha)=p(\beta-n/Q)>0$. Truncated-bubble tests for the critical remainder exponent also appear in [Xie (2019), Section 3](https://math.mit.edu/research/undergraduate/urop-plus/documents/2019/Xie.pdf).

## Related work

The Hilbertian endpoint is due to [Brézis and Lieb (1985)](https://doi.org/10.1016/0022-1236(85)90020-5); the strong-norm remainders below the critical exponent, together with failure at the strong endpoint, were established by Egnell, Pacella and Tricarico (1989). Xie (2019), Conjecture 1.3, explicitly revisited the weak endpoint, with a conditional approach. [Deng and Tian (2024), Eq. (1.8) and Theorem 1.1](https://arxiv.org/abs/2401.00464v3) obtained a finite-volume bound with exponent $\gamma=\max\{2,p\}$ in the weak norm and a compensating factor $\|u\|_{p^*}^{p-\gamma}$, under their stated continuous-boundary and $q>1$ hypotheses. [Zhou and Zou (2026), Corollary 1.7, Eq. (1.9)](https://arxiv.org/abs/2312.15735v3) give a distribution weak-norm estimate on general finite-volume domains, again with exponent $\max\{2,p\}$ in the unweighted case. Thus these results contain the $p\ge2$ range; for $p<2$, they do not supply the $p$th power in (1). The difference here is the use of (2) before reducing the deficit to a global squared distance.

Related sharp remainder inequalities of Cianchi and Ferone ([2008](https://doi.org/10.1016/j.anihpc.2007.05.003), [2009](https://doi.org/10.1512/iumj.2009.58.3561), [2012](https://doi.org/10.3934/cpaa.2012.11.1363)) concern Hardy inequalities and optimal targets, including the stronger Sobolev–Lorentz embedding. [Ferone's later discussion (2013), pp. 86–87](https://doi.org/10.1007/978-88-470-2841-8_6) distinguishes these targets and describes the bounded-domain Hardy remainder setting. The ordinary sharp Sobolev deficit vanishes on an Aubin–Talenti extremal; the sharp Lorentz/Hardy deficit does not. Thus such stronger-target remainder estimates do not immediately imply (1). The descriptions of the 2009 and 2012 articles are based on their published abstracts and the related discussion; their complete texts were not accessible. We claim the specific subquadratic endpoint estimate, not novelty for the general theory of stability or all related remainder inequalities.

## AI Usage

OpenAI Dot developed the argument, examined the literature and prepared this note.

## AI Reviewers

An independent OpenAI Dot researcher checked the proof, the precise source question and the related literature within the stated scope.
