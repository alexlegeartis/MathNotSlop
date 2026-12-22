Brillouët–Belluot’s Problem 4 (Brillouët-Belluot 2009, 146) asks for a clean proof classifying the entire functions $f:\mathbb C^2\to\mathbb C$ satisfying Bokov’s equation $$\tag{1}
 f(x,y)f(x+y,z)+f(y,z)f(y+z,x)+f(z,x)f(z+x,y)=0 .$$ Yagzhev (Yagzhev 1982) had already stated a more general formal classification. The proof below derives the one-dimensional answer directly, without invoking that classification or assuming skew symmetry.

> Give a clean proof of the classification of entire solutions of Bokov’s equation on $\mathbb C^2$. *Brillouët–Belluot, Problem 4, p. 146 (2009); paraphrase.*



**Theorem 1**. *The solutions are $f=0$ and $$f(x,y)=c(x-y)\exp\bigl(H(x+y)-H(x)-H(y)\bigr),
 \qquad c\in\mathbb C\setminus\{0\},\quad H\text{ entire},\quad H(0)=0.$$*





*Proof.* Assume $f\ne0$. Put $a(x)=f(x,0)$, $b(x)=f(0,x)$. The triple $(0,0,0)$ gives $f(0,0)=0$, and $z=0$ gives $$\tag{2}
 [a(x+y)+b(x)]f(x,y)+a(y)f(y,x)=0.$$ With $y=0$ this implies $(a+b)a=0$.

First suppose $a\not\equiv0$, so $b=-a$. Equation (2) and its interchange in $x,y$ form a homogeneous system for $f(x,y),f(y,x)$. Its determinant must vanish identically, since multiplying the determinant by $f(x,y)$ gives zero and entire functions form an integral domain. The determinant is $a(x+y)[a(x+y)-a(x)-a(y)]$. Therefore $a$ is additive, hence $a(x)=cx$ with $c\ne0$. Substituting into (2) gives $f(x,y)=-f(y,x)$.

We next rule out $a=0$. In this case (2) implies $b=0$. Let $m,n\ge1$ be the least powers of $z$ in $$f(x,z)=A(x)z^m+O(z^{m+1}),\qquad f(z,x)=B(x)z^n+O(z^{n+1}),$$ with $A,B$ nonzero and $A(0)=B(0)=0$. If $n<m$, the $z^n$ coefficient in (1) is $B(x)f(x,y)$, impossible. If $m<n$, the $z^m$ coefficient is $A(x+y)f(x,y)+A(y)f(y,x)$; the swapped system gives $A(x+y)^2=A(x)A(y)$. Taking $y=0$ is again impossible. Thus $m=n$ and the $z^m$ equation is (2) with $a,b$ replaced by $A,B$. Its $y^m$ coefficient gives $(A+B)A=0$, so $B=-A$. The same determinant argument makes $A$ additive, so $A(x)=c_0x$ with $c_0\ne0$. Since $f$ is divisible by $x^my^m$, this forces $m=1$. But the coefficient of $xz$ in $f(x,z)$ is both the linear coefficient of $A$ and that of $B$, contradicting $B=-A$.

Now $a(x)=cx$ and $f$ is skew. Write $q(x)=\partial_2f(x,0)$, so $q(0)=-c$. Differentiate (1) in $z$ at zero to obtain $$c(x\partial_x+y\partial_y)f=[q(x+y)-q(x)-q(y)]f .$$ Let $H(0)=0$ and $H'(w)=(q(w)+c)/(cw)$, an entire function after removing the singularity at zero. Put $G(x,y)=H(x+y)-H(x)-H(y)$. It follows that $(x\partial_x+y\partial_y)(fe^{-G})=fe^{-G}$. Only terms of degree one can occur in its Taylor series, and its values on the axes give $fe^{-G}=c(x-y)$.

Conversely, for each listed function the three summands in (1) have the same exponential factor, and their polynomial part cancels by $\sum_{\mathrm{cyc}}(x-y)(x+y-z)=0$. ◻



The proof also works for holomorphic germs at zero and, using formal integration, for formal series over a field of characteristic zero. It does not assert an unrestricted classification without analyticity. Prager’s subsequent report (Prager 2013) concerns solutions outside the formal class.

# AI Usage

OpenAI Dot developed the lowest-order argument and the one-variable Euler reduction, and prepared the proof.

# AI Reviewers

An independent OpenAI Dot review checked the two unequal-order branches, the equal-order obstruction, the differentiated signs and the entire primitive, and verified the historical scope against the original sources.





Brillouët-Belluot, Nicole. 2009. “Problem 4.” Report of the 13th International Conference on Functional Equations and Inequalities, Annales Universitatis Paedagogicae Cracoviensis Studia Mathematica VIII, p. 146. <https://rep.up.krakow.pl/xmlui/bitstream/handle/11716/9191/AF070--Studia-Mathematica-VIII.pdf?isAllowed=y&sequence=1#page=148>.





Prager, Wolfgang. 2013. “On a Functional Equation of O. G. Bokov.” Report of the 15th International Conference on Functional Equations and Inequalities, Annales Universitatis Paedagogicae Cracoviensis Studia Mathematica XII, p. 111. <https://rep.up.krakow.pl/xmlui/bitstream/handle/11716/13665/af128--07--lesniak--piszczek--report-of-meeting-15-int-conf.pdf?isAllowed=y&sequence=1#page=21>.





Yagzhev, A. V. 1982. “A Functional Equation from Theoretical Physics.” *Functional Analysis and Its Applications* 16 (1): 38–44. <https://doi.org/10.1007/BF01081807>.




