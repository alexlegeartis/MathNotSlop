# Original conjectures

A scalar random evolution has value $N(t)=\exp(\int_0^t b(X_s)\,ds)$, where $X$ is a continuous-time Markov chain with intensity matrix $A$. With unit time steps its discretization is $N^D(m)=\exp(\sum_{j=0}^{m-1}b(X_j))$ for integers $m\ge0$. Write $B=\operatorname{diag}(b)$ and let $r$ denote spectral radius. Cohen (Cohen 1984, Conjecture 4) proposed both a spectral inequality and a finite-time inequality with Perron left and right vectors for $e^A$.

> “Conjecture 4 implies that$\ $ $\operatorname{Var}N(t)\le\operatorname{Var}N^D(t),\
> t=0,1,2,\ldots$” *[Cohen, printed p. 48, after equations (4.1) and (4.4) (1984)](https://lab.rockefeller.edu/cohenje/assets/file/112CohenEigenvalueIneqRandomEvolutionsIneqStatProb1984.pdf#page=8)*

Conjecture 5 compares a full step with two half steps, and Conjecture 6 states convexity of an explicit even function.

# A reversible two-state family



**Theorem 1**. *All four inequalities in Cohen’s Conjectures 4–6 fail for sufficiently small $\varepsilon>0$ in the family $$A=\varepsilon Q,\qquad
 Q=\begin{pmatrix}-1&1\\3&-3\end{pmatrix},\qquad
 B=\operatorname{diag}(0,-10).$$ Conjecture 4’s finite-time inequality fails at time $1$, and the last two conjectures fail at their integer parameter $k=1$.*



The chain is irreducible and reversible, with stationary row $\pi=(3/4,1/4)$. In particular $r(e^A)=1$, $\pi e^A=\pi$, and $e^A\mathbf1=\mathbf1$. Thus the original finite-time hypotheses hold with $u^\top=\pi$ and $v=\mathbf1$.

#### Finite-time variance.

Put $z=10$ and $m_j=3/4+e^{-jz}/4$. The $j$-th moments at time $1$, for $j=1,2$, are $$D_j=\pi e^{jB}e^A\mathbf1=m_j,\qquad
 C_j=\pi e^{jB+\varepsilon Q}\mathbf1 .$$ The derivative of the exponential in $C_j$ is obtained at zero by integrating $e^{(1-t)jB}Qe^{tjB}$ over $0\le t\le1$. The diagonal contributions sum to $-(3/4)(1+e^{-jz})$; the off-diagonal contributions sum to $(3/2)(1-e^{-jz})/(jz)$. Thus $$C_j=m_j-\tfrac34\varepsilon L(jz)+O(\varepsilon^2),\qquad
 L(w)=1+e^{-w}-\frac{2(1-e^{-w})}{w}.$$ The coefficient of $3\varepsilon/4$ in $(D_2-D_1^2)-(C_2-C_1^2)$ is $$L(20)-2m_1L(10)
 =-\tfrac3{10}-\tfrac{11}{5}e^{-10}+\tfrac12e^{-20}
 <-\tfrac3{10}.$$ This reverses (4.4) at time $1$, with its stated Perron vectors.

#### Spectral inequality and half-step comparison.

For a fixed step length $h>0$ let $$R_h(j)=r(e^{hA}e^{hjB})^{1/h},\quad
 R_0(j)=r(e^{A+jB}),\qquad V_h=R_h(2)-R_h(1)^2 .$$ Since $r(e^A)=1$, (4.1) asserts $V_1\ge V_0$; Conjecture 5 at $k=1$ asserts $V_1\ge V_{1/2}$. The order of the two exponential factors does not change their product’s spectrum.

Put $w=jz$ and $d=e^{-hw}$. At $\varepsilon=0$, $e^{hA}e^{hjB}=\operatorname{diag}(1,d)$. For small $\varepsilon$, its upper-left entry is $1-h\varepsilon+2h^2\varepsilon^2+O(\varepsilon^3)$; its off-diagonal product is $3d h^2\varepsilon^2+O(\varepsilon^3)$. By the characteristic equation, the leading eigenvalue is the upper-left entry plus the off-diagonal product divided by $1-d+O(\varepsilon)$. Taking the $1/h$-th power gives $$R_h(j)=1-\varepsilon+
   \left[\frac12+3h\left(\frac12+\frac{1}{e^{hw}-1}\right)\right]
       \varepsilon^2+O(\varepsilon^3).$$ For $A+jB$, the same characteristic equation with diagonal entries $-\varepsilon,-w-3\varepsilon$ and off-diagonal product $3\varepsilon^2$ gives top eigenvalue $-\varepsilon+3\varepsilon^2/w+O(\varepsilon^3)$. Hence $$R_0(j)=1-\varepsilon+
          \left[\frac12+\frac3w\right]\varepsilon^2+O(\varepsilon^3).$$ The isolated top branches at $\varepsilon=0$ give the spectral radii after exponentiation as indicated: the eigenvalues are real and separated for small $\varepsilon$, by their distinct real values at zero and the real two-by-two characteristic equations.

Set $g(w)=\frac12+(e^w-1)^{-1}-w^{-1}$. Subtracting yields $$V_h-V_0=3h\bigl[g(2hz)-2g(hz)\bigr]\varepsilon^2
       +O(\varepsilon^3).$$ For $w>0$, $g(w)<1/2$ because $e^w>1+w$, and $g(10)>0.4$. The coefficient before $3\varepsilon^2$ is therefore $$\begin{aligned}
 g(20)-2g(10)&<-0.3 && (h=1),\\
 \tfrac12[g(10)-2g(5)]&>-0.3 && (h=1/2).
 \end{aligned}$$ It follows that $V_1<V_0$ and $V_1<V_{1/2}$, strictly reversing (4.1) and Conjecture 5. These comparisons only use fixed $h=1,1/2$, not a limit in the mesh size.

#### Midpoint convexity.

For Conjecture 6 use Cohen’s substitution $E=e^{A/2}$, $F=e^{B/2}$, and $k=1$. Here $E>0$ entrywise and $F$ has distinct positive diagonal entries. The original convexity claim is for $$\begin{aligned}
 H(t)={}&r(E^2F^{2(1+t)})\,r(E^2F^{2(1-t)})\\
        &-r(EF^{1+t})^2\,r(EF^{1-t})^2 .
 \end{aligned}$$ This function is even. By substitution $H(1)=R_1(2)-R_{1/2}(2)$ and $H(0)=R_1(1)^2-R_{1/2}(1)^2$. Consequently $H(1)-H(0)=V_1-V_{1/2}<0$, contrary to midpoint convexity. One sufficiently small $\varepsilon>0$ satisfies all the strict inequalities simultaneously.

# Related work

Cohen–Friedland–Kato–Kelly (Cohen et al. 1982, Theorem 2) proved $r(e^{A+B})\le r(e^Ae^B)$ for these matrix classes, with strictness under the usual irreducibility and contrast hypotheses. That mean comparison remains valid; subtraction of squared first moments changes the variance comparison. Cohen (Cohen 1984) already gave a finite-time counterexample without the Perron hypotheses and noted failures in a different matrix class. The family here satisfies his actual hypotheses, even with a reversible two-state chain.

# AI Usage

OpenAI Dot found the slow-switching two-state family, derived the finite-time and spectral expansions, and checked the four comparisons against the original printed statements.

# AI Reviewers

An independent OpenAI research agent checked the original hypotheses and formulas, the perturbation expansions, and the strict counterexamples to both parts of Conjecture 4 and to Conjectures 5 and 6.





Cohen, Joel E. 1984. “Eigenvalue Inequalities for Random Evolutions: Origins and Open Problems.” In *Inequalities in Statistics and Probability*, edited by Y. L. Tong, 5:41–53. IMS Lecture Notes–Monograph Series. Institute of Mathematical Statistics. <https://lab.rockefeller.edu/cohenje/assets/file/112CohenEigenvalueIneqRandomEvolutionsIneqStatProb1984.pdf>.





Cohen, Joel E., Shmuel Friedland, Tosio Kato, and Frank P. Kelly. 1982. “Eigenvalue Inequalities for Products of Matrix Exponentials.” *Linear Algebra and Its Applications* 45: 55–95. <https://doi.org/10.1016/0024-3795(82)90211-7>.




