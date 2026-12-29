# Equality and exact stationary values for bivariate-mean indices

Alexey Kravatskiy

Research led by OpenAI Dot; independently reviewed.

**Source:** Mustapha Raïssouli, [*Index of a bivariate mean and applications*](https://doi.org/10.1186/s13660-016-1156-3), J. Inequal. Appl. 2016:224, pp. 21–22, Problems 2 and 3. Problem 1 (p. 16) is discussed as a companion.

## Exact values

For $a,b>0$, $a\ne b$, the second Yang mean and two integral means in the question are


$$
V(a,b)=\frac{b-a}{\sqrt2\,\operatorname{arsinh}((b-a)/\sqrt{2ab})},
 \quad R_j(a,b)=\frac{b-a}{I_j(\log(b/a))},
$$


where $I_1(x)=\int_0^x\sinh(s)/s\,ds$, $I_2(x)=\int_0^x\tanh(s)/s\,ds$; all equal $a$ at $a=b$.

Let $\tau_V,\tau_R$ be the unique positive solutions of


$$
\log\frac{2\cosh t}{1+\cosh t}=
 \frac{t\sinh t}{\cosh t(1+\cosh t)}
 \quad\text{and}\quad
 \log\frac{t}{\tanh t}=1-\frac{2t}{\sinh(2t)},
$$


respectively. Then


$$
\boxed{\operatorname{ind}(V)=
 \frac{2\cosh\tau_V(1+\cosh\tau_V)}{\sinh\tau_V}},
 \qquad
 \boxed{\operatorname{ind}(R_1)=1},
$$




$$
\boxed{\operatorname{ind}(R_2)=
 \left(\frac1{\tau_R}-\frac2{\sinh(2\tau_R)}\right)^{-1}}.
$$


These are exact implicit values, not elementary closed-form expressions.

### Reciprocal index

Use $A=(a+b)/2$, $G=\sqrt{ab}$, $z=A/G$. In Raïssouli's notation, a $\sigma$-regular mean has regularized function $F_m(z)=m^{-\sigma}(a,b)/G$ satisfying


$$
z-\sqrt{z^2-1}\leq F_m(z)\leq z+\sqrt{z^2-1}.
$$


The mean-transform of a continuous homogeneous symmetric mean $h$ is


$$
(h^\sigma(a,b))^{-1}=(b-a)^{-1}\int_1^{b/a}h(1,s^{-2})\,ds
$$


for $a\ne b$, with the diagonal value $a$. By Lemma 2.3 of the source every continuous admissible $F$ defines a unique such mean $m=(G F(A/G))^\sigma$.

The index is the supremum of $q\geq0$ for which $F_m^p$ obeys the bounds for every $0\leq p\leq q$. Setting $z=\cosh t$ gives the endpoints $e^{\pm t}$; hence, for $w_m(t)=\log F_m(\cosh t)/t$,


$$
\frac1{\operatorname{ind}(m)}=\sup_{t>0}|w_m(t)|,\qquad 1/\infty=0.
$$


In particular every index is at least 1.

The source's Theorem 8.1(i) and Proposition 8.4, also Chergui's Theorem 2.2, give


$$
F_V(\cosh t)=\sqrt{\frac{1+\cosh t}{2\cosh t}},\quad
 F_{R_1}(\cosh t)=\frac{\sinh t}{t},\quad
 F_{R_2}(\cosh t)=\frac{\tanh t}{t}.
$$



### Unique-minimum lemma

Suppose $f(t)>0$ is twice continuously differentiable for $t>0$, with $f(t)=at^2+O(t^4)$, $f'(t)=2at+O(t^3)$ at zero, $a>0$. Suppose $f''$ is positive before one point $c>0$, and negative afterwards. Also assume $f-tf'$ is eventually positive. Write $h=f-tf'$. Then $h'=-tf''$; $h$ starts at zero, decreases strictly to a negative value at $c$, and increases strictly after $c$. Thus it has a unique positive root $\tau>c$. The derivative $(t/f(t))'=h/f^2$ is negative before $\tau$ and positive afterwards. The unique global minimum is $1/f'(\tau)$, since $f(\tau)=\tau f'(\tau)>0$.

### $V$

Let $f_V(t)=\tfrac12\log(2\cosh t/(1+\cosh t))>0$. Its index is the infimum of $t/f_V(t)$ over positive $t$. If $C=\cosh t$, then


$$
f_V'=\frac{\sinh t}{2C(C+1)},\qquad
 f_V''=\frac{(C+1)(1+C-C^2)}{2C^2(C+1)^2}.
$$


The sign changes once, from positive to negative when $C=(1+\sqrt5)/2$. The expansion at zero is $t^2/8+O(t^4)$, with the differentiated expansion; at infinity $f_V\to(\log2)/2$, $tf_V'\to0$. The lemma gives the stated unique root and the exact minimum.

### $R_1$ and $R_2$

For $R_1$, $\log(\sinh t/t)/t\leq1$ by admissibility and tends to $1$ as $t\to\infty$, since $\log\sinh t=t-\log2+\log(1-e^{-2t})$. Thus the reciprocal index is 1.

For $R_2$, put $f_R(t)=\log(t/\tanh t)>0$. Its index is the infimum of $t/f_R(t)$.


$$
f_R'=\frac1t-\frac2{\sinh(2t)},\qquad
 f_R''=-\frac1{t^2}+\frac{4\cosh(2t)}{\sinh^2(2t)}.
$$


The expansion at zero is $t^2/3+O(t^4)$, again with differentiated expansion, and at infinity $f_R=\log t+o(1)$, $t f_R'\to1$.

Write $u=2t$. The sign of $f_R''$ is opposite to that of


$$
S(u)=\sinh^2u-u^2\cosh u
 =\sum_{n\ge1}\frac{2^{2n-1}-(2n)(2n-1)}{(2n)!}u^{2n}.
$$


The first coefficient is zero, the second is negative, the third is positive. For $n\ge3$, the exponential term in its numerator increases by a factor 4, whereas the other factor increases by $(2n+2)(2n+1)/((2n)(2n-1))<4$; all remaining coefficients are positive. Therefore $S(u)/u^4$ strictly increases from a negative constant to infinity, and has exactly one positive zero. The unique-minimum lemma gives the asserted root and value.

The sign change of $h=f-tf'$ in both cases allows evaluation by convergent brackets with rational endpoints. To avoid a possible testing point equal to the root, test both trisection points with increasingly accurate intervals; at least one sign is eventually determined, and the retained interval has at most two thirds the former length. For illustration, the indices of $V,R_2$ are approximately $8.692509057,2.688828535$, respectively. The proof does not rely on these numerical approximations.

## Companion: equality of reciprocal indices

For a compatible pair, the source's product $\odot$ satisfies $F_{m_1\odot m_2}=F_{m_1}F_{m_2}$, so $w_{m_1\odot m_2}=w_{m_1}+w_{m_2}$. The reciprocal-index inequality is therefore the supremum-norm triangle inequality. If $a_i=\sup|w_{m_i}|$, equality holds exactly when a common sign $\epsilon\in\{-1,1\}$ and sequence $t_j>0$ satisfy $\epsilon w_{m_i}(t_j)\to a_i$ for both $i$. In the necessary direction, choose a near-maximizing sequence for the sum and pass to a subsequence of constant sign. The two nonnegative deficits $a_i-\epsilon w_{m_i}(t_j)$ sum to something tending to zero. The converse follows by taking the sum along the same sequence. This also covers zero norms.

Problem 1 conjectured that equality requires $m_2=m_1^{(q)}$ for $q\ge0$, with $F_{m^{(q)}}=(F_m)^q$. A counterexample follows directly from the source's own Lemma 7.1 and equation (7.3): take $m_1=A^{(1/3)}$, $m_2=T^{(1/3)}$, where $T$ is the second Seiffert mean.


$$
F_{m_1}(z)=\left(\frac2{z+1}\right)^{1/3},\qquad F_{m_2}(z)=z^{-1/3}.
$$


The source proves compatibility and that both indices are 3. Both normalized logarithms tend to $-1/3$, giving equality with product index $3/2$. Their equal nonzero norms would require $q=1$ if they were mean-powers of one another, yet the functions are distinct. This is a source-implied observation; the general equality characterization is a companion, not a separate historical result.

## References

- M. Raïssouli, [*Index of a bivariate mean and applications*](https://doi.org/10.1186/s13660-016-1156-3), J. Inequal. Appl. 2016:224 (2016).
- M. Raïssouli, [*On an approach in service of mean-inequalities*](https://doi.org/10.7153/jmi-10-08), J. Math. Inequal. 10(1), 83–99 (2016).
- M. Chergui, [*A note on some inequalities involving the two Raissouli means*](https://doi.org/10.12988/ijma.2017.612133), Int. J. Math. Anal. 11(2), 79–84 (2017). Its Theorem 2.2 gives the same regularized functions; Section 3 compares the means rather than evaluating these indices.

**AI Usage.** OpenAI Dot developed the argument and drafted the note.

**AI Reviewers.** A separate OpenAI Dot research agent independently checked the mathematical derivation, exact original statements and scoped prior literature, and recovered the source pages.
