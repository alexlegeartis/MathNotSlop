# Exact second-generation extrema density in random permutations (2020)

Alexey Kravatskiy

Research led by OpenAI Dot; independently reviewed.

## 1. The question

Let $\Pi_n$ be a uniform random permutation of $[n]=\{1,\ldots,n\}$. An interior position is extremal if its value is a strict local minimum or maximum. Both endpoints are extremal. For a finite sequence of distinct values, write $e$ for the number of extrema, with $e(\varnothing)=0$ and $e$ of a singleton equal to 1. Delete every extremal position of $\Pi_n$ to obtain $\Pi'_n$.

In the concluding remarks of [Dudek, Grytczuk and Ruciński (2020), arXiv:2012.11451v1](https://arxiv.org/abs/2012.11451v1), published as [INTEGERS 21A (2021), A10, p. 15](https://math.colgate.edu/~integers/graham10/graham10.pdf#page=15), the authors explicitly ask for the exact coefficient behind their simulated lower bound $(1/3+0.1006\ldots)n$ on alternating twins. They explain that it is “not even clear how to compute the expected value” $\mathbb E e(\Pi'_n)$. The same question appears in their [collected chapter, §4, p. 200](https://doi.org/10.1515/9783110754216-010).

[Liu, Tang and Wan (2025), Theorem 2.8 and Appendix 4.1](https://arxiv.org/abs/2510.04335v1) give an infinite pattern-count series and rigorously obtain the coefficient $0.0989\ldots$ by truncating the two pattern lengths at 13. The residual question is its exact value. We evaluate it in closed form and give an exact finite-$n$ recurrence. No novelty is claimed for the earlier series, or for the two-halves construction. First-generation extrema in iid rank representations are studied by [Houdré and Restrepo (2010)](https://doi.org/10.37236/440) and [Romik (2011)](https://doi.org/10.46298/dmtcs.2956).

## 2. Main result and one-sided scan

**Theorem.** With trigonometric arguments in radians,
$$
\mathbb E e(\Pi'_n)=\rho n+O(1),\qquad
\rho=\frac{13\cos(2)/24+5\sin(2)/16}{\cos^2(1)}
=0.20122379996798569\ldots.
$$
In the alternating-twins construction of Dudek, Grytczuk and Ruciński, the second coefficient is $\rho/2=0.1006118999839928\ldots$.

Represent $\Pi_n$ by the relative ranks of iid uniform $[0,1]$ variables. In a bi-infinite sequence $(X_i)_{i\in\mathbb Z}$ with this distribution, position $i$ survives the initial deletion precisely when $X_{i-1}<X_i<X_{i+1}$ or $X_{i-1}>X_i>X_{i+1}$.

Fix $x\in(0,1)$. Scan to one side starting at a current value $z$, with the incoming comparison increasing (state $+$) or decreasing (state $-$). Define $f_+(z),f_-(z)$ as the probabilities that the first surviving position encountered, allowing the current position, has value less than $x$. An independent disjoint triple entirely in the unexamined tail contains a surviving center with probability $1/3$. Thus a survivor occurs almost surely, and the probability that none occurs within $L$ further positions is $O((2/3)^{L/3})$, uniformly in the initial value and direction.

The scan stops at the current position when the next comparison has the same direction as the incoming comparison; otherwise it continues with the opposite state. Conditioning on the next value gives
$$
\begin{aligned}
 f_+(z)&=(1-z)\mathbf1_{z<x}+\int_0^z f_-(w)\,dw,\\
 f_-(z)&=z\mathbf1_{z<x}+\int_z^1 f_+(w)\,dw.
\end{aligned}
$$
On $z<x$, subtract 1 from each function. The resulting pair satisfies $g_+'=g_-$ and $g_-'=-g_+$ with $g_+(0)=0$. On $z>x$, the same differential equations hold for $f_+,f_-$ themselves, with $f_-(1)=0$. Consequently
$$
\begin{array}{ll}
 f_+(z)=1+C\sin z,& f_-(z)=1+C\cos z\quad(z<x),\\
 f_+(z)=D\cos(1-z),& f_-(z)=D\sin(1-z)\quad(z>x).
\end{array}
$$
The integral terms are continuous, so at $x$ the jumps are $-(1-x)$ and $-x$, respectively. Matching the two sides yields
$$
 D\cos(1-x)=x+C\sin x,\qquad
 D\sin(1-x)=1-x+C\cos x.
$$
Eliminating $C$ gives
$$D=D(x)=\frac{x\cos x-(1-x)\sin x}{\cos 1}.$$

## 3. Evaluation of the density

Condition on $X_0=x$ and the increasing surviving orientation $X_{-1}<x<X_1$. The unconditional-in-orientation contributions for a first survivor below $x$ on the left and right are, respectively,
$$
L=\int_0^x f_-(z)\,dz=f_+(x^-)-(1-x)=D(x)\cos(1-x),
$$
$$
R=\int_x^1 f_+(z)\,dz=f_-(x^+)=D(x)\sin(1-x).
$$
Here the left scan runs in reversed index order and therefore starts in state $-$. The two sides are independent conditional on $x$ and this orientation; the ranges of integration incorporate the orientation's probability. The probability of a second-generation maximum with increasing initial orientation is $\int LR\,dx$. Index reversal gives the decreasing orientation, and value complementation gives the minima. The four events are disjoint, hence
$$
\rho=4\int_0^1 LR\,dx
=\frac{2}{\cos^2 1}\int_0^1[x\cos x-(1-x)\sin x]^2\sin(2-2x)\,dx.
$$
Expand the square as
$$x^2-x+\tfrac12+(x-\tfrac12)\cos(2x)-x(1-x)\sin(2x).$$
Product-to-sum identities and integration by parts give three integrals (all from 0 to 1):
$$
\begin{aligned}
\int (x^2-x+\tfrac12)\sin(2-2x)\,dx&=\tfrac14\sin2,\\
\tfrac12\int(x-\tfrac12)[\sin2+\sin(2-4x)]\,dx
&=-\tfrac1{16}\sin2+\tfrac18\cos2,\\
-\tfrac12\int x(1-x)[\cos(4x-2)-\cos2]\,dx
&=\tfrac7{48}\cos2-\tfrac1{32}\sin2 .
\end{aligned}
$$
Their sum is $13\cos2/48+5\sin2/32$, proving the formula for $\rho$.

## 4. Exact expectation for every finite length

For a one-sided scan with $h$ further available positions, the final position is an original endpoint and is always deleted. Set $f_{+,0}(z;x)=f_{-,0}(z;x)=0$, and for $h\ge1$ put
$$
\begin{aligned}
 f_{+,h}(z;x)&=(1-z)\mathbf1_{z<x}+\int_0^z f_{-,h-1}(w;x)\,dw,\\
 f_{-,h}(z;x)&=z\mathbf1_{z<x}+\int_z^1 f_{+,h-1}(w;x)\,dw.
\end{aligned}
$$
These are probabilities that a first survivor exists and is below $x$. By complementing values, the corresponding probabilities that one exists and is above $x$ are $f_{-,h}(1-z;1-x)$ and $f_{+,h}(1-z;1-x)$ in states $+$ and $-$.

At an internal center $i$ put $h=i-2$ and $k=n-i-1$. For the increasing center orientation define
$$
\begin{aligned}
L_b(x)&=\int_0^x f_{-,h}(z;x)\,dz,&
L_a(x)&=\int_0^x f_{+,h}(1-z;1-x)\,dz,\\
R_b(x)&=\int_x^1 f_{+,k}(z;x)\,dz,&
R_a(x)&=\int_x^1 f_{-,k}(1-z;1-x)\,dz.
\end{aligned}
$$
Subscripts $b,a$ mean below and above the threshold. For a retained center, failure to be a second-generation extremum is exactly the event that the two nearest surviving neighbors both exist and straddle its value. If either is absent the center is a retained endpoint, including the singleton case. By independence and value complementation of the decreasing orientation,
$$
\boxed{\mathbb E e(\Pi'_n)=
2\sum_{i=2}^{n-1}\int_0^1 [x(1-x)-L_b(x)R_a(x)-L_a(x)R_b(x)]\,dx.}
$$
The sum is empty at $n\le2$. Each $f_{\pm,h}$ is polynomial in $x,z$ with rational coefficients separately on $z<x$ and $z>x$: this follows inductively by splitting the defining integrals at $x$ as needed. The formula is therefore an exact rational recurrence, not a numerical approximation. For example, at $n=1,\ldots,8$ it gives
$$0,\ 0,\ 1/3,\ 2/3,\ 59/60,\ 23/18,\ 3911/2520,\ 3037/1680.$$
Requiring both nearest survivors within the available horizon gives half-density $2\int_0^1 L_b(x)R_b(x)\,dx$ when the left and right horizons are equal, by the four symmetry cases in Section 3. At $h=k=11$ this rational expression equals $0.09892236561\ldots$, reproducing the earlier 13-entry pattern bound.

## 5. Boundary error and application

Couple the finite variables with a bi-infinite iid sequence. At each internal position the retention rule agrees. If an internal survivor exists on each side, the two classifications agree. The probability of disagreement is bounded by a constant times $(2/3)^{(i-2)/3}+(2/3)^{(n-i-1)/3}$ by the disjoint-triples argument. The sum of these errors is bounded uniformly in $n$. Thus $\mathbb E e(\Pi'_n)=\rho n+O(1)$, and each half of the original indices has expected retained-extrema count $\rho n/2+O(1)$.

Changing a single variable alters first-generation retention only at its index and the two neighboring positions. Delete and reinsert at most these three entries to obtain the changed retained sequence. Each of these at most six edits affects second-generation extremal status at at most three positions. Consequently counts of retained extrema in either fixed half of the original indices are functions of iid variables with bounded differences at most 18. The bounded-differences inequality yields concentration within $o(n)$ of their expectations with probability tending to one. The first-generation extrema counts concentrate similarly around $n/3$ in each half, since an internal position is extremal with probability $2/3$.

Now use the construction of Dudek, Grytczuk and Ruciński (2021), §2.3, p. 11: for each half, concatenate its original extrema with the surviving extrema from the other half, respecting positional order. A bounded number of endpoint deletions suffices to make the joined sequences alternate. Indeed, let $a',a$ end the left alternating block and $b,b'$ begin the right. If the required next sign at $a$ and required previous sign at $b$ both agree with $a\to b$, join immediately. If they agree but the comparison is wrong, dropping $a,b$ flips both required signs and gives the correct comparison between $a'$ and $b'$. For opposite required signs, dropping either $a$ or $b$ aligns them. If both candidate comparisons were wrong, for required signs $+$ at $a$ and $-$ at $b$ one would have $b'\le a<a'\le b<b'$, impossible; the other case follows by complementation. Blocks of length at most one can be discarded at a loss of at most one. Truncate the two joined sequences, if necessary, to equal length and shift their initial signs by dropping at most one more entry.

The joined sequences are disjoint because each uses original extrema from one half and retained extrema from the other. Therefore for the maximal length $\alpha_n$ of a pair of disjoint alternating weak twins,
$$
\alpha_n\ge(1/3+\rho/2-o(1))n
$$
with probability tending to one. This proves the exact second coefficient for the source's construction. The optimal value of $\alpha_n/n$ is not determined here.

## AI Usage

An OpenAI research agent derived the proof and investigated the source and related literature.

## AI Reviewers

An independent OpenAI Dot agent checked the mathematics, exact original question and relevant prior work. No Lean formalization is claimed.
