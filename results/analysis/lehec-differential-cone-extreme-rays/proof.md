# Original question

> “My question is whether it would be possible/feasible to find the extreme rays (also called generators, I believe) of this convex cone.” *JLehec, [MathOverflow, 10 September 2016](https://mathoverflow.net/questions/249509)*

JLehec (JLehec 2016) asks for the extreme rays of the cone of nonnegative $C^2$ functions on $(0,\infty)$ satisfying $f-xf'-x^2f''\ge0$, and whether the admissible powers $x^p$, $-1\le p\le1$, generate it. We include the zero function; the representation below implies that every other member is strictly positive.

# Representation and extreme rays

Put $g(t)=f(e^t)$ and $h=g-g''\ge0$. For $s\ge0$, variation of constants yields $$g(t+s)=g(t)\cosh s+g'(t)\sinh s-\int_0^s\sinh(s-u)h(t+u)\,du.$$ If $g'(t)<-g(t)$, the right side is eventually negative. Applying the same argument to the reflected function gives $|g'|\le g$. Thus $$A(t)=\tfrac12(g+g')e^{-t},\qquad B(t)=\tfrac12(g-g')e^t$$ are nonnegative with $A'=-he^{-t}/2$ and $B'=he^t/2$. Their finite limits $a=A(+\infty)$ and $b=B(-\infty)$ are nonnegative. Integration and $g=e^tA+e^{-t}B$ give $$g(t)=ae^t+be^{-t}+\frac12\int_{\mathbb R}e^{-|t-s|}h(s)\,ds,
\qquad \int_{\mathbb R}e^{-|s|}h(s)\,ds<\infty.$$ Conversely, any $a,b\ge0$ and continuous $h\ge0$ satisfying the integrability condition give a cone member: split the integral at $t$ and differentiate to recover $g-g''=h$. Nonzero data produce a strictly positive function. The data are unique by the differential equation and limits.

If $h$ is nonzero, split it as $\chi h+(1-\chi)h$ where $0<\chi<1$ is continuous and varies on an interval where $h>0$. This gives two nonproportional cone members by uniqueness. For $h=0$, the nonnegative coefficients $a,b$ are the only data. If both are positive the function splits into distinct rays; if one is zero then every decomposition has zero forcing and only the same coefficient can be nonzero. This gives exactly the two asserted rays.

# Powers do not generate

With $a=b=0$, take a nonzero nonnegative smooth compactly supported $h$. Its potential $g$ is positive and tends to zero at both ends, so is not convex. Positive mixtures of $e^{pt}$, and their locally uniform limits, are convex; these correspond to positive mixtures of powers. Even finite signed linear combinations do not span the cone: they would make $g$, and hence $h=g-g''$, real analytic.

# Antecedents and scope

The representation uses the classical one-dimensional Green kernel of $1-\partial_t^2$. In the original discussion Igor Khavkine identified the inverse-operator approach and proposed the two rays, but struck out the conclusion after finding a sign issue. The Left to Solve formal statement (Left to Solve 2026) checks the already observed membership of powers only; its 30 November 2026 audit explicitly distinguishes that statement from the question. No Lean verification of the full result is claimed.

# AI Usage

An OpenAI research agent derived the slope bounds, positive Green representation and extreme-ray classification and checked the original and formalized statements.

# AI Reviewers

An independent OpenAI research agent checked the ODE comparison, limits, converse, splitting, the powers obstruction, and exact original and formalized scopes.





JLehec. 2016. “Generators of a Convex Cone Defined by a Differential Inequality.” MathOverflow Question 249509. <https://mathoverflow.net/questions/249509/>.





Left to Solve. 2026. “MathOverflow 249509: Statement Check.” <https://lefttosolve.com/p/mo-249509>.




