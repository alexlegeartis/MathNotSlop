# The question

In (Bshouty and Lyzzaik 2010, Problem 3.18), Ponnusamy considers harmonic $f:\mathbb D\to\{w:|w|<M\}$, where $M\ge1$, $f(0)=0$, and $J_f(0)=1$. Writing $f(re^{it})=\sum_{k\in\mathbb Z}c_k r^{|k|}e^{ikt}$, the two proposed estimates are $$|c_n|+|c_{-n}|\le M-M^{-1}\quad(n>2),\qquad
|f_z(z)|+|f_{\bar z}(z)|\le \frac{4(M-M^{-1})}{\pi(1-|z|^2)}.$$ Let $C_n(M)$ denote the supremum of the coefficient sum. The ratio $C_n(M)/\sqrt{M^2-1}$ tends to $1$ if $n\ge4$, and to $\sqrt{5/6}$ if $n=3$, as $M\downarrow1$. These limits give counterexamples to (a) at every order, since $M-M^{-1}=(M^2-1)/M$. Part (b) already fails at the origin: the normalization implies $|f_z(0)|+|f_{\bar z}(0)|\ge1$, while the proposed upper bound tends to zero. The identity map is admissible, so this is not a vacuous obstruction.

# Upper bound

Rotate the target so $c_1$ is real and positive. The normalization gives $c_1^2-|c_{-1}|^2=1$. With $E=M^2-1$, Parseval on the bounded radial boundary function $f^*$ gives $$E\ge 2|c_{-1}|^2+\sum_{k\ne\pm1}|c_k|^2 .$$ The nonnegative function $M-\Re(e^{-it}f^*(e^{it}))$ has mean $M-c_1\le M-1$. Bounding each nonzero Fourier coefficient by this mean yields $$|c_k+\overline{c_{2-k}}|\le 2(M-1)\qquad(k\ne1).$$ Apply this for $k=n,-n$. The squared moduli of each matched pair differ by $O(E^{3/2})$: each modulus is at most $\sqrt E$ and their difference is at most $2(M-1)\le E$. All four indices are distinct. For $n\ge4$ none is $\pm1$, so $E\ge2|c_n|^2+2|c_{-n}|^2-O(E^{3/2})$. For $n=3$ the index $2-n=-1$ carries weight two, so $E\ge3|c_3|^2+2|c_{-3}|^2-O(E^{3/2})$. Weighted Cauchy–Schwarz gives the stated upper limits.

# Univalent lower bounds

Fix $A,B>0$. For small positive $\varepsilon$, the map $$e^{it}\longmapsto
\exp\!\left(i\left[t+\varepsilon\{A\sin((n-1)t)+B\sin((n+1)t)\}\right]\right)$$ is an orientation-preserving circle diffeomorphism. Its Poisson extension $F_\varepsilon$ is a sense-preserving harmonic diffeomorphism of the disk by the Radó–Kneser–Choquet and Lewy theorems. Its coefficients satisfy $$\begin{aligned}
c_n&=\varepsilon A/2+O(\varepsilon^2),\\
c_{-n}&=-\varepsilon B/2+O(\varepsilon^2),\\
c_1&=1-\varepsilon^2(A^2+B^2)/4+O(\varepsilon^3),\\
c_{-1}&=-\mathbf1_{\{n=3\}}\varepsilon A/2+O(\varepsilon^2).
\end{aligned}$$ Indeed the linear frequencies relative to the prefactor $e^{it}$ are $\pm(n-1),\pm(n+1)$; the quadratic constant term of the squared sine sum is $(A^2+B^2)/2$. No linear or quadratic relative frequency equals $-1$, since the individual frequencies are at least two and their difference is two. Hence $c_0=O(\varepsilon^3)$. It follows that $$\begin{aligned}J_{F_\varepsilon}(0)&=1-\kappa\varepsilon^2+O(\varepsilon^3),\\\kappa&=(A^2+B^2)/2+\mathbf1_{\{n=3\}} A^2/4.\end{aligned}$$ Subtract $c_0$ and divide by $\sqrt{J_{F_\varepsilon}(0)}$. The resulting map is normalized and maps into the open disk of radius $M_\varepsilon=(1+|c_0|)/\sqrt{J_{F_\varepsilon}(0)}$, where $M_\varepsilon^2-1=\kappa\varepsilon^2+O(\varepsilon^3)$. The coefficient sum divided by $\sqrt{M_\varepsilon^2-1}$ tends to $(A+B)/(2\sqrt\kappa)$. The continuous radius $M_\varepsilon$ realizes every $M>1$ sufficiently close to $1$, with a choice $\varepsilon\to0$: take the first crossing of $M$, which is at most $O(\sqrt{M-1})$ by the quadratic expansion. Choose $A=B$ for $n\ge4$, and $A:B=2:3$ for $n=3$. These give $1$ and $\sqrt{5/6}$, respectively.

# Related Work

Bounds assuming $|h|+|g|\le M$ for $f=h+\bar g$ do not apply here. Part (b) is refuted as printed, without subtracting a linear term.

# AI Usage

OpenAI Dot developed the Fourier pairing and matching perturbations.

# AI Reviewers

An independent OpenAI reviewer checked the source and both sharp bounds.





Bshouty, Daoud, and Abdallah Lyzzaik. 2010. “Problems and Conjectures in Planar Harmonic Mappings.” *Journal of Analysis* 18: 69–81. <https://www.researchgate.net/publication/250916651_Problems_and_conjectures_in_planar_harmonic_mappings>.




