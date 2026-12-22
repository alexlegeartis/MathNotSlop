# The questions

The first two questions in [Isralowitz’s §6, p. 310](https://jot.theta.ro/jot/archive/2015-073-002/2015-073-002-001.pdf#page=30) (Isralowitz 2015) ask whether diagonal Berezin vanishing can replace near-diagonal vanishing in Theorem 1.3 without assuming the kernel-reflection family (1.4), and whether the validity of that implication for all bounded operators forces such a family. Both questions already appear in the [2013 preprint, §6](https://arxiv.org/pdf/1305.7475v1#page=24), with earlier theorem numbering. The answers are yes and no, respectively.

# From diagonal to near-diagonal

Let $\varphi\in C^2(\mathbb C^n;\mathbb R)$ with $c\omega_0\le dd^c\varphi\le C\omega_0$, let $1<p<\infty$, and write $q=p/(p-1)$. Write $K_w=K(\cdot,w)$ for the reproducing kernel of $F_\varphi^2$ and $k_w=K_w/\sqrt{K(w,w)}$. Use the pairing linear in the first variable between $F_\varphi^p$ and $F_\varphi^q$. Isralowitz’s Theorem 2.1 gives $\sqrt{K(w,w)}\asymp e^{\varphi(w)}$ and uniform normalized-kernel bounds in both spaces.

Let $A$ be bounded on $F_\varphi^p$ and assume $B(A)(w)=\langle Ak_w,k_w\rangle\to0$ as $|w|\to\infty$. If (1.3) fails for some $R>0$, there exist $z_j\to\infty$ in norm and $|u_j|\le R$ with $|\langle Ak_{z_j},k_{z_j+u_j}\rangle|\ge\delta>0$. By the local gauge estimate of Schuster–Varolin (Schuster and Varolin 2012, Cor. 2.2), after translation and fixed scaling there is a holomorphic $H_j$ on $B(0,2R)$ with $$|\varphi(z_j+u)-\operatorname{Re}H_j(u)|\le C_R,$$ uniformly in $j$, including the center value by an additive constant. Define $$G_j(u,v)=e^{-H_j(u)-\overline{H_j(v)}}\,
          \langle A K_{z_j+v}, K_{z_j+u}\rangle.$$ Reproducing evaluation gives holomorphicity in $u$; duality and reproducing evaluation give weak antiholomorphic dependence of $K_{z_j+v}$ in $F_\varphi^p$, hence antiholomorphicity in $v$. The normalized-kernel bounds, Hölder’s inequality and the gauge estimate bound $G_j$ uniformly on the product of balls, so Hartogs and Montel give a subsequential locally uniform sesquiholomorphic limit. On the diagonal this limit vanishes, because $G_j(u,u)$ is $B(A)(z_j+u)$ times the bounded factor $e^{-2\operatorname{Re}H_j(u)}K(z_j+u,z_j+u)$. The power series in $(u,\overline v)$ then has all coefficients zero, by differentiating its restriction at $v=u$ with respect to $u,\overline u$, and the identity theorem gives the zero limit on the whole product. Yet $|G_j(u_j,0)|$ is bounded below: its absolute-value ratio to $|\langle Ak_{z_j},k_{z_j+u_j}\rangle|$ is bounded below by the diagonal kernel and gauge estimates. This contradicts convergence on a compact set.

The reverse implication follows by taking the off-diagonal displacement zero. Thus Theorem 1.3 retains exactly its original operator hypotheses, including the stated norm-closure formulation for $p=2$, with the diagonal condition replacing (1.3). No compactness claim is made for arbitrary bounded $A$.

# The implication does not force reflection

On $\mathbb C$, set $x=\operatorname{Re}w$, $\varepsilon=1/10$ and $$\varphi(w)=|w|^2+\varepsilon x\sqrt{1+x^2}.$$ The extra second derivative before multiplication by $\varepsilon$ is $x(3+2x^2)/(1+x^2)^{3/2}$, bounded in absolute value by $3$, so the Hessian hypothesis holds. If a family as in (1.4) exists on $F_\varphi^2$, its member at zero has $U_0 k_w=\Theta(0,w)k_{-w}$ with $|\Theta|$ bounded above and away from zero. By the reproducing formula its Hilbert adjoint satisfies $$U_0^*f(w)=h(w)f(-w),\qquad
 h(w)=\overline{\Theta(0,w)}
       \frac{\sqrt{K(w,w)}}{\sqrt{K(-w,-w)}}.$$ Taking $f=1$, which belongs to $F_\varphi^2$ by the quadratic lower bound on $\varphi$, shows that $h$ is entire. The stated bounds imply it never vanishes. By the diagonal kernel estimate the harmonic function $\log|h(w)|$ equals $2\varepsilon x\sqrt{1+x^2}+O(1)$ uniformly, so it differs from $2\varepsilon x^2$ by a bounded amount on $x\ge0$. On a circle of radius $r$ centered at $2r$, the circular mean of $2\varepsilon x^2$ exceeds its center value by $\varepsilon r^2$. The mean-value property and bounded error contradict this as $r\to\infty$. Thus the implication holds for all bounded operators on this space but the reflection family does not exist.

# Related work and scope

Isralowitz’s Proposition 1.5 requires kernel reflections. The localization and near-diagonal criteria of Isralowitz–Mitkovski–Wick (Isralowitz, Mitkovski, and Wick 2015) and Hu–Lv–Wick (Hu, Lv, and Wick 2018) are distinct. Later questions in §6 are not addressed.

# AI Usage

OpenAI Dot developed the local-gauge proof and asymmetric-weight reflection obstruction, and drafted the note.

# AI Reviewers

An independent OpenAI reviewer checked the source scope, Montel polarization, adjoint formula, and mean-value contradiction.





Hu, Zhangjian, Xiaofen Lv, and Brett D. Wick. 2018. “Localization and Compactness of Operators on Fock Spaces.” <https://arxiv.org/abs/1712.07278>.





Isralowitz, Joshua. 2015. “Compactness and Essential Norm Properties of Operators on Generalized Fock Spaces.” *Journal of Operator Theory* 73: 281–314. <https://doi.org/10.7900/jot.2013oct24.2020>.





Isralowitz, Joshua, Mishko Mitkovski, and Brett D. Wick. 2015. “Localization and Compactness in Bergman and Fock Spaces.” <https://arxiv.org/abs/1306.0316>.





Schuster, Alexander, and Dror Varolin. 2012. “Toeplitz Operators and Carleson Measures on Generalized Bargmann–Fock Spaces.” *Integral Equations and Operator Theory* 72: 363–92. <https://www.math.stonybrook.edu/~dror/paper-Toeplitz.pdf>.




