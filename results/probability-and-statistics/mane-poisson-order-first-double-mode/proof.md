# The numerical prediction

Mane’s corrigendum (Mane 2023b, sec. 7) replaces an earlier inconsistent fit by this prediction:

> *The values of both the mean and the first double mode scale asymptotically as $k^{9/8}$.*

The same section predicts that their difference grows linearly, with numerical slope about $0.38$. Write $X=J_1+\cdots+J_N$, where $N$ is Poisson with mean $a=k\lambda$ and its independent jumps are uniform on $\{1,\ldots,k\}$. Then $p_n=\mathbb P(X=n)$, $p_0=e^{-a}$, and $\mu(a)=a(k+1)/2$. The first modal transition $a_k$ is where $p_0=\max_{n>0}p_n$; this definition allows more than one positive maximizing bin at the transition.



**Theorem 1**. *As $k\to\infty$, $$a_k=\log k+\tfrac12\log\log k+\tfrac12\log(2\pi/3)+o(1).$$ For every positive global mode $m$, uniformly in the intensity for which it is a mode, $\mu(a)-m=(3/8+o(1))k$. In particular, at $a_k$ both the mean and the positive mode are asymptotic to $k\log k/2$.*



For $n>0$, $e^a p_n$ is a polynomial with nonnegative coefficients, strictly increasing in $a>0$. Their maximum is attained and is continuous by uniform tail bounds on compact intensity intervals. It increases strictly from zero to infinity. Thus $a_k$ is well defined, and zero is a mode exactly up to $a_k$. Moreover $p_n\le (1-e^{-a})/k$ for $n>0$: condition on a positive number of jumps and on all but the first. Consequently $a_k\ge\log(k+1)$.

# A uniform smooth local expansion

Set $b_j=\mathbb E[(J_1/k)^j]$, $\sigma=\sqrt{a b_2}$, and $\psi(u)=\mathbb E e^{iuJ_1/k}$. The atom at zero precludes a uniform local central limit theorem for the *whole* mass function near this transition. Remove it and the first five jump counts: $$R(u)=e^{-a}\Big(e^{a\psi(u)}-\sum_{\ell=0}^5(a\psi(u))^\ell/\ell!\Big),\qquad
 H(x)=\frac1{2\pi}\int_{-\pi k}^{\pi k} e^{-iux}R(u)\,du.$$ At $x=n/k$, $H(x)=k\,\mathbb P(X=n,N\ge6)$, which equals $kp_n$ for $n>5k$. For any $n>0$ the omitted mass, multiplied by $k$, is at most $e^{-a}\sum_{\ell=1}^5a^\ell/\ell!$ by the same uniform-jump bound.

Let $G(z)=\sigma H(ab_1+\sigma z)$, $\gamma(z)=e^{-z^2/2}/\sqrt{2\pi}$, $h_3(z)=z^3-3z$, and $\alpha=b_3/(6b_2^{3/2})$. Uniformly in $k\ge2$ and $z\in\mathbb R$, as $a\to\infty$, $$G^{(j)}(z)=\big[\gamma(z)(1+\alpha h_3(z)/\sqrt a)\big]^{(j)}+O(a^{-1}),
 \qquad j=0,1,2. \label{eq:exp}$$ To verify this, take a small fixed $\delta>0$. On $|u|\le\delta$, $\operatorname{Re}(1-\psi(u))\ge c u^2$, since $b_2\ge1/3$. Write $v=\sigma u$. On $|v|\le a^{1/12}$, the centered full characteristic function, by Taylor expansion and $J_1/k\le1$, equals $$e^{-v^2/2}\big[1+\alpha(iv)^3/\sqrt a\big]
 +O\!\left(a^{-1}e^{-v^2/4}(|v|^4+|v|^6)\right).$$ The remaining intermediate range is dominated by a Gaussian tail. The removed terms on $|u|\le\delta$ cost $O(e^{-a}(1+a)^5\sigma^{j+1})$ in the $j$-th derivative. For $\delta\le |u|\le\pi k$, $|\psi(u)|\le\rho<1$ uniformly: the sine quotient gives $|\psi(u)|\le\pi/|u|$; on compact frequency sets use convergence to the continuous uniform characteristic function, and for each remaining finite $k$ there is no nonzero lattice alignment in its fundamental interval. Taylor’s integral remainder now yields $$|R(u)|\le C e^{-a(1-\rho)}a^6|\psi(u)|^6.$$ The integrals of $|u|^j|\psi(u)|^6$ in this range are uniformly bounded. Even with the factor $\sigma^{j+1}$ the cost is exponentially small. Inversion proves <a href="#eq:exp" data-reference-type="eqref" data-reference="eq:exp">[eq:exp]</a>; its cubic Fourier term is $-\gamma'''=h_3\gamma$.

# Mode and height

Near the centered point a lattice bin has $\sigma k p_n\to\gamma(0)$. Uniform convergence in <a href="#eq:exp" data-reference-type="eqref" data-reference="eq:exp">[eq:exp]</a>, and the exponentially small omitted positive bins, put every positive-bin maximizer in any prescribed neighborhood of $z=0$ for large $a$. There $n>5k$. Choose the neighborhood so that $\gamma''< -c<0$ on its closure. By <a href="#eq:exp" data-reference-type="eqref" data-reference="eq:exp">[eq:exp]</a> the smooth interpolation is strictly concave there and has a unique critical point $z_*$. Since $G'(0)=-3\alpha\gamma(0)/\sqrt a+O(a^{-1})$, the mean-value theorem first gives $z_*=O(1/\sqrt a)$, then $$z_*=-3\alpha/\sqrt a+O(a^{-1}).$$ A maximizing bin is one of its two lattice neighbors, so, uniformly in $k$, $$m=\mu(a)-k\,b_3/(2b_2)+O(1+k/\sqrt a),\qquad
 \max_{n>0}p_n=\frac{1+O(1/a)}{k\sqrt{2\pi a b_2}} .$$ Equate this height to $e^{-a_k}$; $a_k\ge\log(k+1)$ tends to infinity. Taking logarithms first gives $a_k/\log k\to1$, then the stated expansion because $b_2\to1/3$. The gap formula follows from $b_3\to1/4$ and from $a\ge a_k$ whenever a positive bin is a global mode.

# What can be skipped?

For all sufficiently large $k$ the positive modal values, over all intensities, comprise every integer from the smallest positive mode at $a_k$ onward. Indeed, strict local concavity gives at most two positive modal bins, adjacent if tied, for every $a\ge a_k$. On a compact intensity interval only finitely many bins contend. At a positive tie $m,m+1$, differentiation of the compound Poisson law gives $$\frac d{da}(p_{m+1}-p_m)=(p_m-p_{m-k})/k-(p_{m+1}-p_m)>0.$$ Here $m>5k$, and $m-k$ is not one of the maximizing pair. Hence every switch is upwards by one; the modes diverge with intensity. This does not establish the proposed cutoff $k=42$ or rule out a tie of zero with two adjacent positive bins.

# Related Work and Scope

The original broad mode problem goes back to Philippou. General bounds and small orders were studied in (Georghiou, Philippou, and Saghafi 2013; Kwon and Philippou 2023); Mane (Mane 2023b) proved bounds for the first tie and presented the numerical scaling in the source question. A global bound of order $k$ on the mean-minus-mode gap, literally including zero, fails already at $a=\tfrac12\log k$: zero is the unique mode and $\mu(a)/k\to\infty$. For large $k$ the largest gap including zero is exactly $\mu(a_k)$, because all positive modes have gap $O(k)$. The later sharper conjecture in (Mane 2023a, Conj. 5.2) explicitly restricts to nonzero modes; the zero-mode argument does not address it, and we give no all-orders exact mode formula. The local expansion uses the classical Fourier method for lattice asymptotics; the uniform truncation separates the rare zero atom from the peak it competes with.

# AI Usage

OpenAI Dot developed the first-tie argument and the uniform expansion for the positive peak, and drafted the note.

# AI Reviewers

A separate OpenAI Dot review checked the subtraction of low jump counts, the uniform Fourier bounds through two derivatives, positive-mode localization, first-tie asymptotic, and the distinction between the two source formulations. No human or proof-assistant verification is claimed.





Georghiou, Constantinos, Andreas N. Philippou, and Abolfazl Saghafi. 2013. “On the Modes of the Poisson Distribution of Order $k$.” *Fibonacci Quarterly* 51 (1): 44–48. <https://www.fq.math.ca/Papers1/51-1/GeorghiouPhilippouSaghafi.pdf>.





Kwon, Yeil, and Andreas N. Philippou. 2023. “The Modes of the Poisson Distribution of Order 3 and 4.” *Entropy* 25 (4): 699. <https://doi.org/10.3390/e25040699>.





Mane, S. R. 2023a. “Analytical Proofs for the Properties of the Probability Mass Function of the Poisson Distribution of Order $k$.” <https://arxiv.org/abs/2310.00827>.





———. 2023b. “First Double Mode of the Poisson Distribution of Order $k$.” <https://arxiv.org/abs/2309.09278>.




