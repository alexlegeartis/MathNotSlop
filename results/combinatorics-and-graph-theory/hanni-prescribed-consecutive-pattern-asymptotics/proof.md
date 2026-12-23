# The questions

Fix $\pi\in S_k$, $k\ge3$. Let $p_\pi(I,n)$ be the number of $n$-permutations whose starting positions of consecutive occurrences of $\pi$ are exactly $I$, and put $p_\pi(n)=p_\pi(\varnothing,n)$. On p. 38 of his 2020 paper, Hänni (Hänni 2020) conjectures:

- **8.2.** For each fixed finite $I$, the ratio $p_\pi(I,n)/p_\pi(n)$ has the form $c_{\pi,I}(1+O(n^{-\alpha}))$ with $\alpha>0$.

- **8.3.** For $a=|I|$ fixed and all gaps, including both ends, at least $\sqrt n$ in the stated position convention, the ratio has this form uniformly, with a positive constant independent of $I$. The prose writes $C_{\pi,a}$ whereas the display writes $C_{k,a}$.

We prove the pattern-dependent assertion stated in the prose and show that the length-only interpretation of the display is false.



**Theorem 1**. *For every $\pi\in S_k$, $k\ge3$, there exists $0<\rho_\pi<1$ with the following properties.*

1.  *For fixed $I$, either $p_\pi(I,n)=0$ for all sufficiently large $n$, or $p_\pi(I,n)/p_\pi(n)=c_{\pi,I}(1+O_{\pi,I}(\rho_\pi^n))$ with $c_{\pi,I}>0$.*

2.  *Put $N=n-k+1$, let $I=\{i_1<\cdots<i_a\}\subseteq[N]$ be nonempty, and let $d$ be the minimum of $i_1-1$, $N-i_a$, and the successive gaps $i_{j+1}-i_j-1$ (omitting the last list for $a=1$). For $d$ above a pattern-dependent constant, uniformly in $a,n,I$, $$\log\frac{p_\pi(I,n)}{p_\pi(n)}
     = a\log\theta_\pi+O_\pi\bigl((a+1)\rho_\pi^d\bigr)$$ with $\theta_\pi>0$. In particular $C_{\pi,a}=\theta_\pi^a$. Moreover $\theta_{123}<1/3<\theta_{132}$.*



# A marked shift

Put $m=k-1$ and use $H=L^2((0,1)^m)$. Define $$(Tf)(x)=\int_0^1 \mathbf{1}_{\operatorname{std}(y,x)\ne\pi}
 f(y,x_1,\ldots,x_{m-1})\,dy$$ and define $U$ by using equality in the indicator. Standardization $\operatorname{std}$ records the relative order; ties are null. Both are bounded by Jensen and Fubini. If $M_j=U$ for $j\in I$ and $T$ otherwise, iid uniforms read from left to right give $$p_\pi(I,n)/n!=\langle1,M_N\cdots M_1 1\rangle. \tag{1}$$

The spectral input is the single-forbidden-pattern case of Ehrenborg, Kitaev and Perry (Ehrenborg, Kitaev, and Perry 2011). For a nonmonotone pattern use an indecomposable pattern or its value complement and their Propositions 3.7–3.8. For a monotone pattern the binary descent de Bruijn graph with one constant-word loop removed is strongly connected and still has a loop, so their Theorem 4.2 applies. Their Theorems 1.2 and 1.7 give the simple positive leading eigenvalue $\lambda$ and strictly positive right and left eigenfunctions $f,g$. The remaining spectrum has strictly smaller radius, since $T^m$ has a bounded integral kernel and is compact. Normalize $\langle g,f\rangle=1$ and write $P h=f\langle g,h\rangle$, $S_j=\lambda^{-j}T^j$. The spectral radius formula on the invariant complement then gives $$\|S_j-P\|\le C\rho^j,\qquad 0<\rho<1. \tag{2}$$

If $s=\max I$, let $W=M_s\cdots M_1$ and use $W$ equal to the identity for $I$ empty. By (1)–(2), the desired fixed-set constant is $\lambda^{-s}\langle g,W1\rangle/\langle g,1\rangle$. It is positive exactly when the prefix of length $s+m$ admits the prescribed occurrence set. If it vanishes, then $W1=0$ almost everywhere by nonnegativity of $W1$ and strict positivity of $g$, so the count is zero for every $n\ge s+m$. If it is positive, (2) gives the claimed relative error.

# A uniform product for sparse sets

Let $g_0,\ldots,g_a$ be the nonoccurrence gap lengths specified in the theorem, and write $V=U/\lambda$ and $\theta=\langle g,Vf\rangle>0$. The latter is strictly positive since the pattern region has positive volume and both eigenfunctions are positive almost everywhere. Divide the entire word in (1) by $\lambda^N$. Put $$u_0=\frac{S_{g_0}1}{\langle g,1\rangle},\qquad
 t_j=\langle g,Vu_{j-1}\rangle,\qquad
 u_j=\frac{S_{g_j}V u_{j-1}}{t_j}.$$ Every $u_j$ is normalized by $\langle g,u_j\rangle=1$. Equation (2) gives $u_0=f+O(\rho^d)$. Inductively, choose a fixed $K$ greater than the initial error constant and $2C\|V\|(\|f\|+1)/\theta$. Then take $d$ large enough that $K\rho^d\le1$ and $\|g\|\|V\|K\rho^d\le\theta/2$. If $\|u_{j-1}-f\|\le K\rho^d$, then $t_j=\theta+O(\rho^d)\ge\theta/2$. Using $PVu_{j-1}=t_j f$ in (2) proves $\|u_j-f\|\le K\rho^d$ as well. All constants are uniform in $j$.

Thus the normalized numerator in (1) is $\langle g,1\rangle\langle1,f\rangle\,\prod_j t_j(1+O(\rho^d))$. The normalized denominator is the same initial constant times $1+O(\rho^N)$. Taking logarithms yields the theorem. The printed $\sqrt n$ gaps give relative error $O(\exp(-c_\pi\sqrt n))$ for fixed $a$, and a growing number is allowed as long as $(a+1)\rho^d\to0$.

# Why the constant depends on the pattern

Let $F(u,z)$ count permutations by length exponentially and by number of occurrences ordinarily, and set $D=1/F$. Let $r=1/\lambda$. Summing the single-occurrence ratios over positions and dividing by $n$ gives limit $\theta_\pi$: away from an $o(n)$ boundary strip whose width tends to infinity the ratios converge uniformly by the theorem, and all single-occurrence ratios are bounded by (1)–(2). For the two patterns below $D$ is entire in $z$ and $r$ is the unique dominant simple zero by (2). The simple pole of $F(0,z)$ and the double pole of $F_u(0,z)=-D_u(0,z)/D(0,z)^2$ therefore give $$\theta_\pi=\frac{D_u(0,r)}{rD_z(0,r)}=-\frac{r'(0)}{r},$$ where $r(u)$ is the nearby simple zero of $D(u,z)$.

Elizalde–Noy (Elizalde and Noy 2003, 2012) give $D_{zz}+(1-u)(D_z+D)=0$, $D(u,0)=1$, $D_z(u,0)=-1$ for $123$. Put $b=\sqrt{(1-u)(3+u)}/2$, $c=(1+u)/2$; as $b^2+c^2=1$, the zero near $r$ is $r(u)=\arccos(c)/b$. Hence $r(0)=2\pi/(3\sqrt3)>1$, $r'(0)=(r-2)/3$, and $\theta_{123}=(2/r-1)/3<1/3$.

For $132$ the same authors give $D(u,z)=1-\int_0^z e^{(u-1)t^2/2}dt$. Implicit differentiation and integration by parts give $\theta_{132}=(e^{r^2/2}/r-1)/2$. Here $r>6/5$, since the integral at $6/5$ is at most $6/5-(6/5)^3/6+(6/5)^5/40<1$. As $e^{x^2/2}/x$ is increasing for $x>1$ and $e^{18/25}>2$, this makes $\theta_{132}>1/3$.

# Related work

Hänni (Hänni 2020) proves monotone-pattern fixed and sparse asymptotics with power errors. The transfer operators and one-pattern spectral gap are from Ehrenborg, Kitaev and Perry (Ehrenborg, Kitaev, and Perry 2011); weighted homogeneous extensions appear in Ehrenborg–Jung (Ehrenborg and Jung 2012). The length-three global enumeration formulae used here are prior work of Elizalde–Noy (Elizalde and Noy 2003, 2012). The new step is the inhomogeneous marked product for exact occurrence positions.

# AI Usage

An OpenAI research agent identified the marked transfer approach, proved the uniform product estimate, and checked the original notation against the distinct length-three constants.

# AI Reviewers

A separate OpenAI agent independently checked the transfer identity, spectral hypotheses, normalized product, exact source scope, and length-three pole calculation.

Part of SLOP: <https://mathnotslop.github.io/>.





Ehrenborg, Richard, and JiYoon Jung. 2012. “Descent Pattern Avoidance.” *Advances in Applied Mathematics* 49: 375–90.





Ehrenborg, Richard, Sergey Kitaev, and Peter Perry. 2011. “A Spectral Approach to Consecutive Pattern-Avoiding Permutations.” *Journal of Combinatorics* 2 (3): 305–53. <https://doi.org/10.4310/JOC.2011.v2.n3.a1>.





Elizalde, Sergi, and Marc Noy. 2003. “Consecutive Patterns in Permutations.” *Advances in Applied Mathematics* 30: 110–25. <https://doi.org/10.1016/S0196-8858(02)00527-4>.





———. 2012. “Clusters, Generating Functions and Asymptotics for Consecutive Patterns in Permutations.” *Advances in Applied Mathematics* 49: 351–74. <https://arxiv.org/abs/1210.6061>.





Hänni, Kaarel. 2020. “Asymptotics of Descent Functions.” <https://arxiv.org/abs/2011.14360>.




