# Original question

In the final paragraph of his paper on planar random walk, published online in November 2005 and in print in 2006, Volkov (Volkov 2006, 897) asks for the asymptotics of the probability of hitting $\{(x,0):x<-L\}$ before returning to the starting point $0$. He gives the leading coefficient bounds $\pi/4$ and $\pi/2$ at scale $1/\log L$ and conjectures the coefficient is $\pi/2$, noting discussions with Ofer Zeitouni. The strict inequality in the target coordinate explains the convention $m=\lfloor L\rfloor+1$ in the expansion above.

# The prior finite loop sum

Translate the walk so that it starts at $(m,0)$ and is killed on $H=\{(x,0):x\le0\}$. By the strong Markov property, the number of visits to $(m,0)$ before killing, including the visit at time zero, is geometric with parameter $q_L$. Thus its expected value, the killed diagonal Green function, is $q_L^{-1}$.

Set $a=\sqrt2-1$, $r=a^2$, and define $b_j$ by $$\sum_{j\ge0}b_jz^j=\frac1{\sqrt{(1-z)(1-rz)}}.$$ Corollary 18 of Bousquet–Mélou and Schaeffer (Bousquet-Mélou and Schaeffer 2002, 329) gives the length generating function for loops from $(m,0)$ avoiding $H$: $$L_m(t)=\frac{1}{\sqrt{\Delta_0(t)}}
                \sum_{j=0}^{m-1}S_{j,0}(t)^2.$$ At $t=1/4$, each length-$n$ path has the weight $4^{-n}$ of the actual walk. By their equation (13) and the displayed series in their Section 5 before Theorem 20, $$\Delta_0(1/4)^{-1/2}=4a,\qquad S_{j,0}(1/4)=b_j.$$ Evaluation at the endpoint in the finite sum is justified by nonnegative path weights and the finite limits of its factors. In particular, $$q_L^{-1}=4a\sum_{j=0}^{m-1}b_j^2 .
  \label{eq:finite}$$ This finite formula is a consequence of the 2002 result. We evaluate the large-$m$ sum next.

# Asymptotic evaluation



**Theorem 1**. *As $m\to\infty$ the reciprocal of the escape probability has the expansion stated in the abstract. Here $\gamma$ is Euler’s constant.*





*Proof.* Put $c_j=4^{-j}\binom{2j}{j}$ and $B=(1-r)^{-1/2}$. The binomial series gives $b_j=\sum_{k=0}^j c_k r^k c_{j-k}$. In particular, $\sum_{k\ge0}c_k r^k=B$ and $\sum_{k\ge0}k c_k r^k=r/(2(1-r)^{3/2})$. By Stirling’s formula, uniformly for $k\le j/2$, $$c_{j-k}=\frac1{\sqrt{\pi j}}
 \left(1+\frac{k/2-1/8}{j}
             +O\!\left(\frac{1+k^2}{j^2}\right)\right).$$ The remaining terms of the convolution are exponentially small since $r<1$, and the displayed remainder sums against $c_kr^k$. Squaring gives $$b_j^2=\frac{B^2}{\pi}\left(j^{-1}+A j^{-2}+O(j^{-3})\right),
 \qquad A=\frac{r}{2(1-r)}-\frac14=\frac{\sqrt2-2}{4}.
 \label{eq:coeff}$$ Thus $b_j^2-B^2c_j^2=O(j^{-2})$.

To compute the sum of these differences, apply Parseval on a circle of radius $\rho<1$ and let $\rho\uparrow1$: $$\begin{aligned}
 D&:=\sum_{j\ge0}(b_j^2-B^2c_j^2)\\
  &=\frac1{2\pi}\int_{-\pi}^{\pi}
    \frac{|1-r e^{i\theta}|^{-1}-(1-r)^{-1}}
         {|1-e^{i\theta}|}\,d\theta.
\end{aligned}$$ Indeed before the limit the left series is weighted by $\rho^{2j}$ and both occurrences of $e^{i\theta}$ in the integrand are multiplied by $\rho$. The numerator is $O(1-\rho+\theta^2)$ and the denominator is bounded below by a positive constant times $1-\rho+|\theta|$ for $\rho\ge1/2$. This gives a bounded majorant, while the left series converges absolutely by <a href="#eq:coeff" data-reference-type="eqref" data-reference="eq:coeff">[eq:coeff]</a>. By symmetry and $\theta=2v$ on the positive half of the integral, the right side equals $B^2 I(s)/\pi$, where $$I(s)=\int_0^{\pi/2}
    \frac{(1+s\sin^2 v)^{-1/2}-1}{\sin v}\,dv,
 \qquad s=\frac{4r}{(1-r)^2}=1.$$ Differentiating under the integral and putting $u=\cos v$, we obtain $$I'(s)=-\frac12\int_0^1 (1+s-su^2)^{-3/2}\,du
       =-\frac{1}{2(1+s)}.$$ Since $I(0)=0$, this yields $D=-B^2\log2/(2\pi)$.

For the comparison series, the binomial expansion and the Wallis integral give $$\sum_{j\ge0}c_j^2 t^j
 =\frac2\pi\int_0^{\pi/2}(1-t\sin^2 v)^{-1/2}\,dv .$$ For $\epsilon=1-t$ the integral equals $\log(4/\sqrt{\epsilon})+o(1)$. To see the constant, put $u=\cos v$, replace $\epsilon+(1-\epsilon)u^2$ in the resulting denominator square root by $\epsilon+u^2$, which changes the integral by $O(\epsilon\log(1/\epsilon))$, and subtract $\int_0^1(\epsilon+u^2)^{-1/2}du
=\log(2/\sqrt{\epsilon})+o(1)$. The difference tends to $$\int_0^1\frac{(1-u^2)^{-1/2}-1}{u}\,du
 =\int_0^{\pi/2}\tan(v/2)\,dv=\log2$$ by dominated convergence. Subtracting the series $\sum_{j\ge1}t^j/(\pi j)$ and using $c_j^2-1/(\pi j)=O(j^{-2})$ therefore gives $$1+\sum_{j\ge1}(c_j^2-1/(\pi j))=\frac{\log16}{\pi}.$$ Together with $D$ this gives $$b_0^2+\sum_{j\ge1}\left(b_j^2-\frac{B^2}{\pi j}\right)
   =\frac{B^2}{\pi}\,\frac72\log2.$$ By <a href="#eq:coeff" data-reference-type="eqref" data-reference="eq:coeff">[eq:coeff]</a>, the tail of this convergent correction beginning at $j=m$ equals $B^2 A/(\pi m)+O(m^{-2})$. Adding the harmonic sum $\log m+\gamma-1/(2m)+O(m^{-2})$ through $m-1$ and using <a href="#eq:finite" data-reference-type="eqref" data-reference="eq:finite">[eq:finite]</a>, $4aB^2=2$, and $A+1/2=\sqrt2/4$ proves the expansion. ◻



#### Related Work.

Bousquet–Mélou and Schaeffer (Bousquet-Mélou and Schaeffer 2002) give the exact finite loop sum before the 2005 question. Their slit hitting-location asymptotics concern a fixed start, whereas the present expansion takes the starting distance to infinity in the killed diagonal Green function. Isozaki (Isozaki 2009) studies joint first hitting-time and location asymptotics. The finite prescription is not a new result here.

#### AI Usage.

OpenAI Dot checked the original boundary convention and the earlier loop formula, derived the coefficient expansion and the subtracted Parseval integral, and drafted the note.

#### AI Reviewers.

An independent OpenAI review checked the two primary sources, the marked return count and finite-sum prefactor, coefficient and integral estimates, harmonic tail, and the sign and value of the inverse-distance correction.





Bousquet-Mélou, Mireille, and Gilles Schaeffer. 2002. “Walks on the Slit Plane.” *Probability Theory and Related Fields* 124 (3): 305–44. <https://doi.org/10.1007/s004400200205>.





Isozaki, Yasuki. 2009. “Fluctuation Identities Applied to the Hitting Time of a Half-Line in the Plane.” *Journal of Theoretical Probability* 22 (1): 57–81. <https://doi.org/10.1007/s10959-008-0192-4>.





Volkov, Stanislav. 2006. “A Note on the Simple Random Walk on $\mathbb Z^2$: Probability of Exiting Sequences of Sets.” *Statistics & Probability Letters* 76 (9): 891–97. <https://doi.org/10.1016/j.spl.2005.10.020>.




