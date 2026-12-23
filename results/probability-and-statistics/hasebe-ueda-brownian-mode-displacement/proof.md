# The original question

Hasebe and Ueda (Hasebe and Ueda 2018, Problem 4.6, p. 367) proved eventual classical unimodality under the square-exponential moment condition $\mathbb Ee^{\varepsilon X^2}<\infty$ for some $\varepsilon>0$. Their interval for the mode was $[-\sqrt t/2,\sqrt t/2]$. They asked:

> *Estimate the position of the mode of classical Brownian motion with initial distributions satisfying the assumption (4.13).How about free Brownian motion?*

Here $t$ is the variance of the added Gaussian or semicircular law, not its standard deviation. By a *global mode* we mean a location where the density attains its global maximum. Uniqueness of this point does not exclude other local maxima.



**Theorem 1**. *Let $X$ have a real probability law with mean $m$ and finite positive variance $\sigma^2$. Write $\mu_j=\mathbb E(X-m)^j$, $M_j=\mathbb E|X-m|^j$. The classical and free convolutions with the centered Gaussian and semicircular laws of variance $t$, respectively, have unique global modes $c_t$ and $f_t$ whenever $t\ge256\sigma^2$. Both tend to $m$. If $M_3<\infty$, then in the same time range $$|c_t-m|\le M_3/t,\qquad |f_t-m|\le11M_3/t .$$ Let $r\ge1$, suppose $M_{2r+1}<\infty$ and all lower centered odd moments vanish. Then $$c_t-m=\frac{(-1)^r\mu_{2r+1}}{2^rr!\,t^r}+o(t^{-r}),
 \qquad f_t-m=\frac{(-1)^r(2r+1)\mu_{2r+1}}{t^r}+o(t^{-r}).$$*



For $\mu_3\ne0$ these displacements are $-\mu_3/(2t)$ and $-3\mu_3/t$ to leading order. Thus neither the order $1/t$ nor the factor six is a feature of a mere upper bound; any centered, asymmetrically weighted two-point law exhibits both. More generally, when $\mu_{2r+1}$ is the first nonzero odd centered moment the ratio tends to $(2r+1)2^r r!$. Under the original square-exponential assumption the centered law is moment-determinate, so either some such $r$ exists or the law is symmetric. In the latter case both unique modes are exactly $m$. For a point mass the same identity holds for all $t>0$.

# Localizing the highest point

Translate $m$ to zero. At least $3/4$ of the initial mass lies in $[-2\sigma,2\sigma]$. For any real $u$ put $q=(|u|-2\sigma)_+^2$. The classical density is continuous and vanishes at infinity. At any maximizer $c$, comparison with its value at zero gives $$\mathbb E[1-e^{-(c-X)^2/(2t)}]\le \mathbb E[1-e^{-X^2/(2t)}]\le \sigma^2/(2t).$$ Taking $u=c$ yields $\tfrac34(1-e^{-q/(2t)})\le\sigma^2/(2t)$, hence $q\le 8\sigma^2/3$ when $t\ge8\sigma^2$, by $-\log(1-s)\le2s$ for $0\le s\le1/2$. In particular $|c|\le4\sigma$.

For free convolution, Biane’s formula (Biane 1997) expresses the density at $x=\psi_t(u)$ as $v_t(u)/(\pi t)$, where $\psi_t$ is a real-line homeomorphism. The height $v=v_t(u)$ is the positive solution, if one exists, of $$\mathbb E\frac1{v^2+(u-X)^2}=\frac1t,\qquad
 \psi_t(u)=u+t\mathbb E\frac{u-X}{v^2+(u-X)^2}\quad(v>0);$$ otherwise $v_t(u)=0$. This continuous height tends to zero as $|u|\to\infty$: the displayed expectation at any fixed $v>0$ tends to zero by dominated convergence. By Jensen at $u=0$, $v^2=t-\sigma^2>0$, the expectation is at least $1/t$. Thus at every largest height $$t-\sigma^2\le v^2\le t,\qquad
 \mathbb E\frac{(u-X)^2}{v^2+(u-X)^2}=1-v^2/t\le\sigma^2/t .$$ The central mass gives $\tfrac34q/(t+q)\le\sigma^2/t$, so again $q\le8\sigma^2/3$ and $|u|\le4\sigma$ for $t\ge8\sigma^2$.

# Two balance equations

Put $I=[-4\sigma,4\sigma]$. A classical maximizer is a zero of $B(u)=\mathbb E[(u-X)e^{-(u-X)^2/(2t)}]$. Using $e^{-h}(1-2h)\ge1-3h$ for $h\ge0$, $$1\ge B'(u)\ge 1-\frac{3\mathbb E(u-X)^2}{2t}
 \ge 1-\frac{51\sigma^2}{2t}>\tfrac12\quad (u\in I,\ t\ge256\sigma^2).$$ The derivatives here and below are justified by bounded derivatives of the scalar integrands. This gives uniqueness and $|c_t|\le2|B(0)|$. Since $\mathbb EX=0$, $|B(0)|\le M_3/(2t)$ when finite, and in any case $B(0)\to0$.

In the free case the positive largest height has zero derivative by implicit differentiation of its equation. With $z=v^{-2}$, all maximizers therefore solve $$H_z(u)=\mathbb E\frac{u-X}{(1+z(u-X)^2)^2}=0.$$ Crucially all *global* maxima share the same $v$, and hence the same $z$. The scalar inequality $(1-3h)/(1+h)^3\ge1-6h$ yields on $I$ $$1\ge H'_z(u)\ge1-6z\mathbb E(u-X)^2
 \ge1-\frac{102\sigma^2}{t-\sigma^2}>\tfrac12 .$$ Thus $u$ is unique and $|u|\le2|H_z(0)|\le4zM_3$, using $1-(1+h)^{-2}\le2h$. Write $J_z(u)=\mathbb E[(u-X)/(1+z(u-X)^2)]$. Its Lipschitz constant is at most one, so $|J_z(u)|\le |u|+zM_3\le5zM_3$. The physical mode is $f_t=u+tzJ_z(u)$. Hence its absolute value is at most $(4z+5tz^2)M_3\le11M_3/t$. Without a third moment, $H_z(0),J_z(0)\to0$ by dominated convergence, so $u\to0$, $J_z(u)\to0$ and $f_t\to0$.

# The displacement coefficient

Assume the odd-moment cancellations in Theorem <a href="#main" data-reference-type="ref" data-reference="main">1</a>. Expand the three scalar functions $e^{-h},(1+h)^{-2},(1+h)^{-1}$ at $h=0$ to order $r$. Each remainder divided by $h^r$ is bounded on $h\ge0$ and tends to zero at zero. Thus $M_{2r+1}<\infty$ suffices for dominated convergence after multiplying by $X$. Since $B',H_z'\to1$ uniformly on $I$, the mean-value theorem yields $$c_t=-B(0)(1+o(1))=\frac{(-1)^r\mu_{2r+1}}{2^r r!t^r}+o(t^{-r}),
 \quad u=(-1)^r(r+1)\mu_{2r+1}z^r+o(z^r).$$ Similarly $J'_z\to1$ uniformly on $I$ by $(1-h)/(1+h)^2\ge1-3h$. Expanding $J_z(0)$ first and then using $u=O(z^r)$ gives $$J_z(u)=u-(-1)^r\mu_{2r+1}z^r+o(z^r).$$ Since $1\le tz\le t/(t-\sigma^2)\to1$, the coefficient in $u+tzJ_z(u)$ is $2(r+1)-1=2r+1$, with the common sign $(-1)^r$. This proves the theorem.

# Related Work

Chavel and Karp (Chavel and Karp 1990) proved convergence of classical Euclidean heat hot spots to the centroid for bounded, compactly supported initial densities. We do not claim that centroid convergence or heat-kernel moment expansions are new. Hasebe and Ueda’s *unimodality* statements (Hasebe and Ueda 2018) are stronger shape conclusions under their own assumptions; our finite-variance localization concerns the global maximizer, not the height of every local maximum. The free argument uses Biane’s established parametrization (Biane 1997); applying the physical-coordinate correction is essential to obtain the displacement constant.

# AI Usage

OpenAI Dot developed the common-height localization and odd-moment comparison, checked related work and drafted the proof.

# AI Reviewers

An independent OpenAI Dot review checked both localization inequalities, uniqueness using the common free height, the moment remainder estimates, and the change to physical coordinates. No human or proof-assistant verification is claimed.





Biane, Philippe. 1997. “On the Free Convolution with a Semi-Circular Distribution.” *Indiana University Mathematics Journal* 46: 705–18. <https://iumj.org/article/400/>.





Chavel, Isaac, and Leon Karp. 1990. “Movement of Hot Spots in Riemannian Manifolds.” *Journal d’Analyse Mathématique* 55: 271–86.





Hasebe, Takahiro, and Yuki Ueda. 2018. “Large Time Unimodality for Classical and Free Brownian Motions with Initial Distributions.” *ALEA, Latin American Journal of Probability and Mathematical Statistics* 15: 353–74. <https://doi.org/10.30757/ALEA.v15-15>.




