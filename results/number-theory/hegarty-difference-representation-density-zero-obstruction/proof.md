> Paraphrased original question: Does Hegarty's Theorem 4.2, which assumes a finite zero set, extend to even functions with f(0)=1 and a zero set of asymptotic density zero?

> Source: [original question](https://math.colgate.edu/~integers/i16/i16.pdf#page=17).


For a nonempty set $A\subseteq\mathbb Z$, let $f_A(0)=1$ and, for $n\ne0$, let $f_A(n)$ be the number of ordered pairs $(a,b)\in A^2$ with $a-b=n$. This is precisely Hegarty's convention for the difference form (Hegarty 2008, Eqs. (4.1)--(4.2)). A sequence of positive integers $(s_i)$ is plentiful for $f$ if $f(s_\ell+\cdots+s_m)>1$ for every $\ell\le m$.

Hegarty's Theorem 4.2 assumes that $f$ is even, $f(0)=1$, and $f^{-1}(0)$ is finite. It establishes representability by a set $A$ if and only if there is an infinite plentiful sequence when $f$ takes the value $\infty$, or arbitrarily long finite plentiful sequences when $f$ is finite-valued and unbounded. Section 5 expressly asks whether these results extend to functions whose zero sets have asymptotic density zero.

::: theorem
**Theorem 1**. *Neither implication from plentiful sequences to representability extends to the larger zero-density class. In fact there are counterexamples in both branches whose zero sets have $O(\log^2(2X))$ elements in $[-X,X]$ and which both possess infinite plentiful sequences.*

::: proof
*Proof.* Put $D=\{3^j-3^i:j>i\ge1\}$, and define the symmetric set $$W=\{-2,2\}\cup (D+1)\cup(D-1)\cup(-D+1)\cup(-D-1).$$ Every member of $D$ is a multiple of three and is at least six. It follows that $W$ is disjoint from $\{0,-1,1\}\cup D\cup(-D)$. Further, if $3^j-3^i\le X$ then $2\cdot3^{j-1}\le X$, so $|D\cap[1,X]|=O(\log^2(2X))$. The same bound holds for $|W\cap[-X,X]|$; in particular $W$ has asymptotic density zero.

Define the two even functions $$f_\infty(n)=
 \begin{cases}
 0&n\in W,\\
 \infty&|n|=1,\\
 2&n\in D\cup(-D),\\
 1&\text{otherwise},
 \end{cases}
 \qquad
 f_{\rm fin}(n)=
 \begin{cases}
 0&n\in W,\\
 2&|n|=1,\\
 |n|+2&n\in D\cup(-D),\\
 1&\text{otherwise}.
 \end{cases}$$ They have the required zero sets and value at zero. The first takes the value infinity, while the second is finite-valued and unbounded. Both have an infinite plentiful sequence $s_i=3^{i+1}-3^i$ for $i\ge1$, because any nonempty consecutive sum telescopes to an element of $D$.

Suppose $f_A=f$ for either function. Since $f(1)\ge2$, there are distinct ordered representations $a-b=1=c-d$. Reorder the pairs to have $c>a$. The positive difference $t=c-a=d-b$ has at least two distinct ordered representations, namely $(c,a)$ and $(d,b)$. This is the equal-difference identity underlying (Hegarty 2008, Eq. (4.4)); the representations are distinct even if some endpoints overlap. Thus $f(t)\ge2$, which forces $t=1$ or $t\in D$. But then $c-b=t+1\in W$, by the definition of $W$. This is impossible because $f(t+1)=0$ while $(c,b)$ represents it. ◻

The necessary conditions in the original theorem remain valid without the finite-zero-set hypothesis. It is the sufficiency of plentiful sequences that fails. The example answers the specific extension question in both branches; the other classification questions in Section 5 are not addressed.

# Related Work

Hegarty (Hegarty 2008, Theorem 4.2 and Section 5) proves the finite-zero-set criterion and asks about its extension. The obstruction here uses the elementary equal-difference identity in his proof, but builds a sparse zero set specifically to make the necessary second representation impossible. Searches of subsequent work, including 2025 onward and public AI proof archives, found no matching counterexample; absolute priority is not asserted.

# AI Usage {#ai-usage .unnumbered}

Research led by OpenAI Dot; mathematical derivation and drafting by the research agent. No human peer review or formal kernel verification is asserted.

# AI Reviewers {#ai-reviewers .unnumbered}

Independent mathematical and primary-source audit by OpenAI Dot passed on 27 December 2026. No human peer review or Lean formalization is claimed.


# References

Hegarty, Peter. 2008. "The inverse problem for representation functions for general linear forms." *Integers* 8: A16. <https://math.colgate.edu/~integers/i16/i16.pdf>.

Kravatskiy, Alexey, and Ivan Oseledets. 2026. "SLOP: AI-Led Research on Small and Large Open Problems in Mathematics at Scale." <https://mathnotslop.github.io/overview/>.
