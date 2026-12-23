# The question

Pitman and Tang (Pitman and Tang 2015, Remark 3, p. 80) proved almost-surely finite embeddings and asked:

> *The problem whether Brownian co-meander or the three-dimensional Bessel process can be embedded in finite expected time, remains open.*



**Theorem 1**. *For either target there exists $T\ge0$ with $\mathbb ET<\infty$ such that $(B_{T+u}-B_T)_{0\le u\le1}$ has the specified law, where $B$ is a standard Brownian motion.*



Here $T$ is a random location, as in the original Question 1. It may depend on future blocks. The theorem does not assert that $T+1$ is a stopping time or bound the time needed to certify the choice.

# A measure on candidate starts

Use a Brownian path on $[0,2]$, and put $a=1/2$, $J=[0,1/4]$. The reversed increments $R_v=B_a-B_{a-v}$, $0\le v\le a$, form a Brownian motion. For $z>0$ let $H_z$ be the first time $R_v=z$. Map level measure $dz$ to the start $s=a-H_z$, retaining only $s\in J$; denote this measure by $\lambda$. At such a start the path until $a$ stays strictly above $B_s=B_a-z$ after leaving $s$. Set $$X_s(u)=B_{s+u}-B_s,\quad E_s=\{\min_{a\le v\le s+1}B_v>B_s\},
 \qquad M_h(ds)=\mathbf 1_{E_s}h(X_s(1))\lambda(ds)$$ for a nonnegative measurable $h$ on $(0,\infty)$, interpreted as zero outside that interval. Let $m$ be a standard unit Brownian meander.



**Lemma 1**. *For every nonnegative measurable path functional $F$, $$\mathbb E\int_J F(X_s)\,M_h(ds)
 =\frac{|J|}{\sqrt{2\pi}}\,\mathbb E[F(m)h(m(1))].$$*





*Proof.* Write $\phi_t$ for the $N(0,t)$ density, $q_t(x,y)=\phi_t(y-x)-\phi_t(y+x)$ for the transition density killed at zero, and $\ell_t(x)=x\phi_t(x)/t$ for the first-passage density as a function of $t$. Given $H_z=u$, the forward segment from $s$ to $a$ reverses a first-passage bridge. Including the density of $H_z$, its positions $x_i$ at fixed times $0<t_1<\cdots<t_k<u$ have density $$\ell_{t_1}(x_1)q_{t_2-t_1}(x_1,x_2)\cdots q_{u-t_k}(x_k,z).$$ Indeed the killed Markov property gives the factors in reverse order starting from $z$, and $q$ is symmetric. After $a$ append independent killed Brownian transitions starting at $z$. Integrating over $z$ joins the kernels at $u$ by the semigroup law (also $\int\ell_u(z)q_v(z,y)\,dz=\ell_{u+v}(y)$). The unnormalized path law is independent of $u$: it is the entrance law $\ell_t(x)\,dx$ surviving to time 1. Its mass is $\int\ell_1(x)\,dx=1/\sqrt{2\pi}$, and its normalization is the meander law, as follows also by $q_t(\epsilon,x)/\epsilon\to2\ell_t(x)$ in the killed-Brownian construction. Integrating $du$ over $a-J$ and extending from cylinder functions proves the identity. ◻



The Imhof and Yen–Yor identities in (Pitman and Tang 2015, Theorem 12) say that tilting $m$ by $h(x)=x$ gives the Bessel law, whereas tilting by $h(x)=1/x$ gives the co-meander. In both cases $\mathbb EM_h(J)$ is finite and positive.

# The second moment

Write $W=M_h(J)$. For $h(x)=x$, $W$ is bounded by the squared oscillation of our Brownian block. Now take $h(x)=1/x$. The measure $\lambda$ has no atoms: distinct levels have distinct first-hit times. In increasing reverse times $u<v$, its expected ordered pair measure has density $$\left(\int_0^\infty\ell_u(z)\,dz\right)
 \left(\int_0^\infty\ell_{v-u}(w)\,dw\right)
 =\frac{1}{2\pi\sqrt{u(v-u)}}.$$ This follows from independence of the first-hit durations for level $z$ and the next increment $w$. On $a-J$ the first time is bounded away from zero.

Condition on the path through $a$. For two starts $s<t$ the floors satisfy $L_s=B_s<L_t=B_t$. Put $r=1+s$, $d=t-s$ and $z=B_a-L_t$. Joint survival after $a$ is exactly survival above $L_t$ through $r+d$. The conditional expected product of endpoint weights, including survival, is therefore $$\int_0^\infty
 \frac{q_{r-a}(z,x)}{x+L_t-L_s}\,K_d(x)\,dx,\qquad
 K_d(x)=\int_0^\infty q_d(x,y)\frac{dy}{y}.$$ Uniformly, $K_d(x)\le C\min(d^{-1/2},x^{-1})\le Cd^{-1/4}x^{-1/2}$. To check this, scale to $d=1$. For $x\le1$ use $q_1(x,y)\le Cy$ on $y<1$ and the kernel mass bound on $y\ge1$. For $x\ge1$ use $1/y\le2/x$ when $y\ge x/2$ and $q_1(x,y)\le Cy e^{-c x^2}$ when $y<x/2$, by the Gaussian derivative bound. Since $r-a\in[1/2,3/4]$, the same derivative bound gives $q_{r-a}(z,x)\le Cx$ for every $z$. Splitting the displayed integral at $x=1$ now bounds it by $Cd^{-1/4}$, using $\int_0^1 x^{-1/2}dx<\infty$ and the kernel mass bound on $x\ge1$. With the pair density of $\lambda$ and Tonelli’s theorem, $$\mathbb EW^2\le C\int_{J^2}|s-t|^{-3/4}\,ds\,dt<\infty .$$

# Selecting a Brownian block

Take independent successive Brownian increment blocks of length 2, starting after time 1. Write $D_i=W_i/\mathbb EW$ for their normalized masses. Independently generate rate-one Poisson arrival times $P_i$ and choose the index $I$ minimizing $P_i/D_i$, with infinite score when $D_i=0$. This is the Poisson functional representation (Li and El Gamal 2018). Indeed, writing $P$ for the original block law, mapping $(p,\omega)\mapsto(p/D(\omega),\omega)$ on $D>0$ gives intensity $du\,D(\omega)P(d\omega)$. Thus the minimum $U$ is exponential of mean one, independent of the selected size-biased block. Given these two, the remaining points occupy the region outside the excluded lower scores with their original Poisson intensity; points with $D=0$ are unaffected. The expected number preceding the selected original arrival $U D(\omega)$ is at most $U D(\omega)$. Consequently $$\mathbb EI\le 1+\mathbb E_P D^2<\infty .$$ In the selected block choose $s$ with conditional law $M_h/W$. Size bias and normalization cancel: the resulting path law is $\mathbb E\int F(X_s)\,M_h(ds)/\mathbb EW$. By the lemma this is exactly the required law. The start $T=1+2(I-1)+s$ is integrable. The spare first Brownian unit supplies all independent randomization if desired.

# Related Work

Pitman and Tang obtained both target laws using a filling scheme on independent meanders; their proposed index has infinite mean. We use their absolute-continuity identities, the classical killed Brownian kernel, and the Poisson selection of Li and El Gamal. The diffuse candidate measure and its second-moment bound address the reciprocal-endpoint singularity that prevents direct square-integrable weighting of a single meander.

# AI Usage

OpenAI Dot developed the record-minimum construction, proved the kernel estimates and wrote the note.

# AI Reviewers

Two independent OpenAI Dot reviews checked the original random-time formulation, entrance-law normalization, ordered record-pair measure, reciprocal endpoint bound and size-biased Poisson rank estimate.





Li, Cheuk Ting, and Abbas El Gamal. 2018. “Strong Functional Representation Lemma and Applications to Coding Theorems.” *IEEE Transactions on Information Theory* 64 (11): 6967–78.





Pitman, Jim, and Wenpin Tang. 2015. “Patterns in Random Walks and Brownian Motion.” In *In Memoriam Marc Yor: Séminaire de Probabilités XLVII*, 2137:49–88. Lecture Notes in Mathematics. Springer. <https://doi.org/10.1007/978-3-319-18585-9_4>.




