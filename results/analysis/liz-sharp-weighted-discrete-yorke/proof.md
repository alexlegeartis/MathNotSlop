# The question

Let $k\ge0$, $\alpha_0,\dots,\alpha_k\ge0$, and consider $$\label{eq}
x_{n+1}=x_n-f_n(x_n,\ldots,x_{n-k}).$$ The weighted condition of Liz (Liz 2011, Theorem 3.3, (3.10)) is, for all $n$ and $v\in\mathbb R^{k+1}$, $$\label{wey}
 \sum_{i=0}^k\alpha_i\min\{v_0,\ldots,v_i\}
 \le f_n(v)\le
 \sum_{i=0}^k\alpha_i\max\{v_0,\ldots,v_i\}.$$ Write $A=\sum_i\alpha_i$ and $B=\sum_i(i+1)\alpha_i$. Liz proves uniform asymptotic stability for $0<B<3/2$. Open Problem 2 asks:

> Investigate if the conclusions of Theorem 3.3 hold when condition (3.11) is replaced by $$0<\sum_{i=0}^k(i+1)\alpha_i<\frac32+\frac{1}{2(k+1)}.$$

The question appears on page 215 of (Liz 2011). We prove a stronger statement.



**Theorem 1**. *For $A>0$, define $$\Phi(A)=1+\min_{0\le b\le1}\left[b+A\sum_{j=0}^\infty(1-b-Aj)_+\right].$$ Under <a href="#wey" data-reference-type="eqref" data-reference="wey">[wey]</a>, the zero solution of <a href="#eq" data-reference-type="eqref" data-reference="eq">[eq]</a> is uniformly exponentially stable if $B<\Phi(A)$. Consequently $B<B_k$ suffices, where $B_k$ is the unique positive solution of $$B_k=\Phi(B_k/(k+1)).$$ This bound depending only on $B,k$ is sharp. For $0<A<1$, put $m=\lfloor1/A\rfloor$ and $r=1/A-m$. Then $$\label{profile}
 \Phi(A)=2-Am+\frac{A^2m(m+1)}2
 =\frac32+\frac A2-\frac{A^2r(1-r)}2.$$ For $A\ge1$, $\Phi(A)=2$.*



# A bound on a sign excursion

Take $M>0$ bounding all preceding values from $s-k$ up to $N-1$, with $s$ at or after the initial time. Suppose $x_m=-bM\le0$ at $m\ge s+k$, followed by $x_{m+1},\dots,x_N>0$, and $x_N\ge pM$, where $0<p\le1$. Let $T=N-m$. The upper bound $AM$ on every increment in this range follows from the lower side of <a href="#wey" data-reference-type="eqref" data-reference="wey">[wey]</a>. In particular $AT\ge p+b$. Bounds before the crossing and back from the target yield $x_{m+j}/M\ge u_j$, where $$u_j=-\min(1,b-Aj)\quad(-k\le j\le0),\qquad
 u_j=(p-A(T-j))_+\quad(1\le j\le T).$$ The two parts form a nondecreasing sequence. Summing the upper bound on the increments from $m$ to $N-1$, now using this lower envelope in each minimum, gives $$\label{peak}
 p+b\le-\sum_{i=0}^k\alpha_i\sum_{j=-i}^{T-1-i}u_j.$$ For $i<T$, adding $i$ to the inner sum yields $$-1+\sum_{j=0}^i(1-b-Aj)_+ +\sum_{j=i+1}^{T-1}(p-Aj)_+
 \ \ge -1+\sum_{j\ge0}(\min(1-b,p)-Aj)_+,$$ because the omitted tail is zero by $AT\ge p+b$. For $i\ge T$, the same inner sum plus $i$ equals $i-T+\sum_{j=i-T+1}^i(1-b-Aj)_+$, which is nondecreasing from $i=T-1$: each shift adds 1 and removes a summand at most 1. Thus the same lower bound holds for every $i$.

Substitute into <a href="#peak" data-reference-type="eqref" data-reference="peak">[peak]</a> and use $B=\sum_i(i+1)\alpha_i$. This gives $$\label{cap}
 B\ge p+b+A\sum_{j\ge0}(\min(1-b,p)-Aj)_+
 \ge\Phi(A)-(A+2)(1-p).$$ For the last inequality, replacing the minimum by $1-b$ adds at most $1-p$ to each of at most $1+1/A$ summands. Replacing the leading $p$ by 1 adds another $1-p$. Reflection leaves <a href="#wey" data-reference-type="eqref" data-reference="wey">[wey]</a> unchanged in form, so the estimate also applies to a negative excursion of magnitude at least $pM$.

# Uniform exponential stability

We may take the initial time to be 0. Put $M_0=(1+A)^{2k+1}\max_{-k\le n\le0}|x_n|$. By <a href="#wey" data-reference-type="eqref" data-reference="wey">[wey]</a>, this bounds the first $2k+1$ steps. Suppose $N\ge2k+2$ is the first cap violation, and reflect signs to $x_N>M_0$. There must be a nonpositive index in $[k,N-1]$, because otherwise the last update cannot increase the solution. Its last occurrence supplies the crossing for <a href="#cap" data-reference-type="eqref" data-reference="cap">[cap]</a> with $s=0,p=1$. This contradicts $B<\Phi(A)$.

Now choose $0<p<1$ with $B<\Phi(A)-(A+2)(1-p)$. Set $J=1$ for $A\ge1$; for $A<1$, choose $J\ge1$ with $(1-A)^J<p$. If a cap $M$ holds on all $n\ge s-k$, then the cap $pM$ holds for all $N\ge s+3k+J$. Indeed, if $x_N\ge pM>0$, any nonpositive index in $[s+k,N-1]$ gives the forbidden <a href="#cap" data-reference-type="eqref" data-reference="cap">[cap]</a>. In its absence the solution is positive throughout $[s+k,N]$, decreasing from $s+2k$, and satisfies $x_{n+1}\le(1-A)x_n$ for $s+3k\le n<N$, since $x_n$ is the minimum over the last $k+1$ values. This contradicts the magnitude at $N$, or positivity when $A\ge1$. Reflect to handle the other sign. Iteration with spacing $4k+J$ yields $|x_n|\le M_0 p^{\lfloor n/(4k+J)\rfloor}$. The bound is uniform over all functions satisfying <a href="#wey" data-reference-type="eqref" data-reference="wey">[wey]</a> and all initial times.

# The sharp cutoff and the original question

For $A\ge1$, only the $j=0$ term can contribute to $\Phi$, and the minimum is 2. For $0<A<1$, the function of $b$ is convex and piecewise linear, with slope $1-A\#\{j:1-b-Aj>0\}$ between breaks. Its minimum is at $b=1-Am$, which gives <a href="#profile" data-reference-type="eqref" data-reference="profile">[profile]</a>. The function $\Phi$ is nondecreasing and 1-Lipschitz: on any region of fixed $m$ its derivative is $m(A(m+1)-1)\in[0,1]$, and the formulas agree at the boundaries. Hence $A\ge B/(k+1)$ implies the sufficient condition in the theorem. For $k\ge1$, $B-\Phi(B/(k+1))$ is strictly increasing, negative at zero by continuous extension and nonnegative at $B=2$, giving the unique root. For $k=0$, <a href="#wey" data-reference-type="eqref" data-reference="wey">[wey]</a> simply gives $x_{n+1}=(1-\alpha_0)x_n$ and the threshold 2.

For sharpness take $\alpha_k=a=B/(k+1)$, all other coefficients zero, and $f_n(v)=a v_{d_n}$ for a periodic delay $d_n\le k$. We use the two-phase construction of Nenya, Tkachenko and Trofimchuk (Nenya, Tkachenko, and Trofymchuk 2004, 2008). If $a<1$ and $B\ge B_k$, then $m=\lfloor1/a\rfloor\le k$. Use a period of length $k+m+1$: the delays $0,1,\ldots,k$ and then $m$ further copies of $k$. Starting a period at value $P$, the first $k+1$ steps give $P(1-aj)$ at step $j$. The remaining updates refer to steps $1,\ldots,m$ within that period. Therefore the period multiplier is $$1-a(k+m+1)+a^2m(m+1)/2=\Phi(a)-B-1 .$$ It is $-1$ at the root and less than $-1$ beyond. If $a\ge1$, use only the $k+1$ ramp delays; the multiplier is $1-B=\Phi(a)-B-1$. This proves sharpness.

Write $N=k+1$. For $N\ge2$, at $B^*=3/2+1/(2N)$ we have $A^*=B^*/N<1$, and <a href="#profile" data-reference-type="eqref" data-reference="profile">[profile]</a> gives $$\Phi(A^*)\ge \frac32+\frac{A^*}{2}-\frac{(A^*)^2}{8}
 \ge \frac32+\frac{3}{4N}-\frac{9}{32N^2}
 >B^* .$$ Thus $B^*<B_k$, and $B^*=B_0=2$ when $k=0$. This proves the full statement of Open Problem 2. The same formula gives $B_k=3/2+3/(4(k+1))+O((k+1)^{-2})$.

#### First possible delay in Open Problem 1.

Liz separately asks if $B<\pi/2$ suffices. Failure for large $k$ follows from the prior two-phase construction. The weighted theorem determines the first possible failure. The thresholds $B_k$ are nonincreasing in $k$ by monotonicity of $\Phi$, and $B_{10}=11/7>\pi/2$ (use $a=1/7$ in <a href="#profile" data-reference-type="eqref" data-reference="profile">[profile]</a>). At $k=11$, choose $a=3/23$. Then $B=36/23<\pi/2$, $m=7$, and the period-19 multiplier is $-530/529$. Thus 11 is the smallest maximum delay that can fail, allowing all weighted profiles. The periodic counterexample mechanism is not new.

# Relation to prior work and delayed gradient descent

The two-ramp argument is the discrete counterpart of weighted history-envelope arguments of Krisztin (Krisztin 1991). The prior sharp finite thresholds of Nenya, Tkachenko and Trofimchuk (Nenya, Tkachenko, and Trofymchuk 2004, 2008) concern a single maximum-age interval. The result proved here is the extension to arbitrary weighted delay windows in <a href="#wey" data-reference-type="eqref" data-reference="wey">[wey]</a>, with the same sharp threshold when expressed only in $B,k$.

For a fixed positive-definite quadratic of largest Hessian eigenvalue $L$, suppose each iteration uses a fixed fraction $p_i$ of gradients from a group with ages at most $i$, where $p_i\ge0$, $\sum_i p_i=1$. Within each group, the algorithm may take any convex combination of full-iterate gradients in its age window. At an eigenvalue $\lambda$, a step $\eta>0$ gives <a href="#wey" data-reference-type="eqref" data-reference="wey">[wey]</a> with $\alpha_i=\eta\lambda p_i$. A sufficient condition is $\eta L\sum_i p_i(i+1)<\Phi(\eta L)$, because $\Phi$ is 1-Lipschitz and $\sum_i p_i(i+1)\ge1$. In particular $\eta L\sum_i p_i(i+1)<B_k$ suffices. This concerns a fixed common Hessian and deterministic delay windows, not stochastic convergence, separately delayed coordinates, or a freely varying delay sequence controlled only by its empirical mean. For convergence complexity with a fixed delay, see Arjevani, Shamir and Srebro (Arjevani, Shamir, and Srebro 2020).

# AI Usage

OpenAI Dot developed the discrete sign-excursion estimate, uniform contraction proof, and weighted threshold, checked the original question and the earlier counterexample, and drafted the note.

# AI Reviewers

A separate OpenAI Dot agent checked the original scope, both signed ramps and the shifted sum, the first cap crossing, uniform tail contraction, the cutoff formula, and its sharpness. No human or proof-assistant verification is claimed.





Arjevani, Yossi, Ohad Shamir, and Nathan Srebro. 2020. “A Tight Convergence Analysis for Stochastic Gradient Descent with Delayed Updates.” In *Proceedings of the 31st International Conference on Algorithmic Learning Theory*, 117:111–32. Proceedings of Machine Learning Research. <https://proceedings.mlr.press/v117/arjevani20a.html>.





Krisztin, Tibor. 1991. “On Stability Properties for One-Dimensional Functional Differential Equations.” *Funkcialaj Ekvacioj* 34 (2): 241–56. <https://hdl.handle.net/20.500.14094/0100499663>.





Liz, Eduardo. 2011. “Stability of Non-Autonomous Difference Equations: Simple Ideas Leading to Useful Results.” *Journal of Difference Equations and Applications* 17 (2): 203–20. <https://doi.org/10.1080/10236198.2010.549007>.





Nenya, O. I., V. I. Tkachenko, and S. I. Trofymchuk. 2004. “On the Global Stability of One Nonlinear Difference Equation.” *Nonlinear Oscillations* 7 (4): 473–80. <https://doi.org/10.1007/s11072-005-0027-5>.





———. 2008. “On Sharp Conditions for the Global Stability of a Difference Equation Satisfying the Yorke Condition.” *Ukrainian Mathematical Journal* 60 (1): 78–90. <https://doi.org/10.1007/s11253-008-0043-6>.




