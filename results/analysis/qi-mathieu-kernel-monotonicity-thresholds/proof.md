# Sharp monotonicity ranges for Mathieu comparison kernels (2001)


## The question and result
Qi [Qi (2001)](https://rgmia.org/papers/v4n2/mathieu.pdf#page=6) (Open Problem 4.4, p. 192) asks to find suitable ranges of the parameters for monotonicity on \(x>0\) of
\[
 \frac{x}{e^x-1}-\frac{x^{2m}}{e^{(2n+1)\alpha x}-e^{(2n-1)\alpha x}},
 \qquad m,n=0,1,\ldots,
\]
and
\[
 \frac{x}{e^x-1}-\frac{x^{2m}}{e^{2n\alpha x}-e^{(2n-2)\alpha x}},
 \qquad m=0,1,\ldots,\quad n=1,2,\ldots,
\]
where \(\alpha>0\). The source also lists an inessential parameter \(a\), which does not appear in either function. Qi, Chen and Guo [Qi, Chen and Guo (2005)](https://doi.org/10.1155/IJMMS.2005.2547) (Open Problem 6.3, p. 2553) repeat the question, omitting \(a\). Write
\[
 A(x)=\frac{x}{e^x-1},\qquad
 Q_k(t)=\frac{e^{-kt}}{1-e^{-2t}}=\frac{e^{-(k-1)t}}{2\sinh t},
 \qquad F_{p,k,\alpha}(x)=A(x)-x^p Q_k(\alpha x).
\]
The two source families are \(k=2n+1\) and \(k=2n\), respectively, with \(p=2m\).

**Theorem.**
For every integer \(k\ge1\) there is a positive sharp threshold \(c_{0,k}\) such that \(F_{0,k,\alpha}\) is monotone on \((0,\infty)\) exactly when \(0<\alpha\le c_{0,k}\). It is then strictly increasing. For every even integer \(p\ge2\) there is a finite sharp threshold \(c_{p,k}\) such that \(F_{p,k,\alpha}\) is monotone exactly when \(\alpha\ge c_{p,k}\). It is then strictly decreasing. The thresholds satisfy
\[
 \min\left\{\frac1{100},\frac1{2(k+2)}\right\}
 \le c_{0,k}<\frac1k,\qquad
 \frac1k<c_{p,k}\le [4(k+1)(2p)^p]^{1/(p-1)} .
\]
They are given by the attained scalar extrema in (3) and (5) below.


## Elementary estimates
Put \(f(x)=-A'(x)\). Differentiation gives
\[
 f(x)=e^{-x}\frac{x-1+e^{-x}}{(1-e^{-x})^2},
 \qquad A''(x)=\frac{e^x((x-2)e^x+x+2)}{(e^x-1)^3}.
\]
The expression \((x-2)e^x+x+2\) and its first derivative vanish at zero, and its second derivative is \(xe^x>0\) for \(x>0\). Hence \(f\) is positive and strictly decreasing, with \(f(0+)=1/2\). Moreover,
\[
 f(x)\ge \tfrac12 e^{-x},\qquad f(x)\sim(x-1)e^{-x}\quad(x\to\infty).
 \tag{1}
\]
Indeed \(x-1+e^{-x}-(1-e^{-x})^2/2\) vanishes at zero and has derivative \((1-e^{-x})^2\). We also have
\[
 f(x)x^2 e^{x/2}<50\qquad(x>0).
 \tag{2}
\]
For \(x\le1\) use \(f\le1/2\) and \(e^{1/2}<2\). For \(x\ge1\), \((1-e^{-1})^{-2}<3\), so \(f(x)<3xe^{-x}\). The bound follows from \(x^3e^{-x/2}\le(6/e)^3\) and \(3(6/e)^3<50\).

Let \(d_k(t)=-Q'_k(t)>0\). Then
\[
 \begin{split}
 d_k(t)&=\frac{e^{-(k-1)t}}{2\sinh t}(k-1+\coth t)\\
 &=e^{-kt}\left(\frac{k}{1-e^{-2t}}+
        \frac{2e^{-2t}}{(1-e^{-2t})^2}\right).
 \end{split}
\]
In particular \(d_k(t)\sim1/(2t^2)\) at zero and \(d_k(t)\sim k e^{-kt}\) at infinity. The function \(D_k(t)=t d_k(t)\) is a continuous strictly decreasing bijection from \((0,\infty)\) onto \((0,\infty)\): in its product expression the factors \(t/(2\sinh t)\) and \(k-1+\coth t\) decrease strictly and \(e^{-(k-1)t}\) is nonincreasing.

## Degree zero
The endpoint limits of \(F_{0,k,\alpha}\) are \(-\infty\) at zero and zero at infinity. Thus the only possible monotonicity direction is increasing. Its derivative is
\[
 F'_{0,k,\alpha}(x)=-f(x)+\alpha d_k(\alpha x).
\]
For fixed \(x\), the second term \(D_k(\alpha x)/x\) decreases continuously from infinity to zero as \(\alpha\) increases. Therefore the derivative is nonnegative exactly when \(\alpha\le r_{0,k}(x)\), where
\[
 r_{0,k}(x)=\frac{D_k^{-1}(xf(x))}{x},\qquad
 c_{0,k}=\min_{x>0}r_{0,k}(x).
 \tag{3}
\]
We justify the minimum. For each fixed \(\alpha>0\), the ratio \(\alpha d_k(\alpha x)/f(x)\) tends to infinity as \(x\downarrow0\), and
\[
 \frac{\alpha d_k(\alpha x)}{f(x)}
 \sim\frac{\alpha k\,e^{(1-k\alpha)x}}{x-1}
 \quad(x\to\infty).
\]
It tends to infinity at infinity when \(\alpha<1/k\) and to zero when \(\alpha\ge1/k\). Strict monotonicity in \(\alpha\) and bracketing at fixed values on each side of \(1/k\) give \(r_{0,k}(0+)=+\infty\) and \(r_{0,k}(\infty)=1/k\). The ratio at \(\alpha=1/k\) also tends to zero, so \(r_{0,k}(x)<1/k\) for sufficiently large finite \(x\). The continuous positive function \(r_{0,k}\) consequently attains its minimum in a compact interior interval and has \(c_{0,k}<1/k\).

For an explicit range, the second summand of \(d_k\), together with \(\sinh t\le te^t\), gives
\[
 d_k(t)\ge\frac{e^{-kt}}{2\sinh^2 t}\ge
             \frac{e^{-(k+2)t}}{2t^2}.
\]
If \(\alpha\le\min\{1/100,1/[2(k+2)]\}\), then (2) yields
\[
 \alpha d_k(\alpha x)\ge
 \frac{e^{-(k+2)\alpha x}}{2\alpha x^2}
 \ge \frac{50e^{-x/2}}{x^2}>f(x).
\]
Thus (3) has at least the claimed positive lower bound. For every \(0<\alpha\le c_{0,k}\) the derivative is nonnegative. The function is real analytic and not constant, so it increases strictly even at the boundary. For \(\alpha>c_{0,k}\) its derivative is negative somewhere, excluding monotonicity.

## Positive degree
Let \(p\ge2\) and put \(q(t)=t^p Q_k(t)\). Then
\[
 q'(t)=q(t)\{p/t-(k-1)-\coth t\}.
\]
The function \(t[(k-1)+\coth t]\) increases strictly from 1 to infinity, since its derivative is \(k-1+\coth t-t/\sinh^2 t>0\). Thus there is a unique \(t_0>0\) solving
\[
 t_0[(k-1)+\coth t_0]=p.
 \tag{4}
\]
Here \(q'>0\) before \(t_0\) and \(q'<0\) after \(t_0\). The endpoint limits of \(F_{p,k,\alpha}\) are 1 at zero and zero at infinity. The only possible monotonicity direction is decreasing. At \(x=t/\alpha\),
\[
 F'_{p,k,\alpha}(t/\alpha)=-f(t/\alpha)-\alpha^{1-p}q'(t).
\]
For \(t\le t_0\) this is strictly negative. For \(t>t_0\) it is nonpositive exactly when \(\alpha^{p-1}f(t/\alpha)\ge -q'(t)\). For fixed \(t\) the left side increases strictly from zero to infinity as \(\alpha\) increases. Write \(G_p(x)=f(x)/x^{p-1}\), a continuous strictly decreasing bijection from \((0,\infty)\) onto \((0,\infty)\). Equality holds at
\[
 r_{p,k}(t)=\frac{t}{G_p^{-1}((-q'(t))/t^{p-1})},\qquad
 c_{p,k}=\max_{t>t_0}r_{p,k}(t).
 \tag{5}
\]
Since \(-q'(t)\to0\) as \(t\downarrow t_0\), the continuous threshold \(r_{p,k}(t)\) tends to zero there. At infinity \(q'(t)\sim-kt^p e^{-kt}\). For each fixed \(\alpha>0\),
\[
 \frac{-q'(t)}{\alpha^{p-1}f(t/\alpha)}
 \sim \frac{kt^p e^{-(k-1/\alpha)t}}{\alpha^{p-1}(t/\alpha-1)}
 \quad(t\to\infty).
\]
The limit is zero if \(\alpha>1/k\) and infinity if \(\alpha\le1/k\), including equality because \(p\ge2\). Bracketing as before shows \(r_{p,k}(\infty)=1/k\), and the ratio at \(\alpha=1/k\) gives \(r_{p,k}(t)>1/k\) for sufficiently large finite \(t\). Hence the maximum in (5) is finite, attained in a compact interior interval, and strictly exceeds \(1/k\).

To obtain an explicit range, observe that \(-q'(t)\le t^p d_k(t)\) and
\[
 e^{t/2}t^p d_k(t)\le C_{p,k}:=2(k+1)(2p)^p.
 \tag{6}
\]
For \(0<t\le1\), use \(\sinh t\ge t\), \(\coth t\le1+1/t\), and \(e^{-(k-1)t}\le1\) to bound \(d_k(t)\le k/(2t)+1/(2t^2)\). The left side of (6) is at most \(e^{1/2}(k+1)/2\). For \(t\ge1\), the second expression for \(d_k\), with \((1-e^{-2t})^{-1}<2\) and \(2e^{-2t}/(1-e^{-2t})<1\), gives \(d_k(t)\le2(k+1)e^{-kt}\). Hence \(e^{t/2}t^p d_k(t)\le2(k+1)t^p e^{-t/2}\le2(k+1)(2p/e)^p<C_{p,k}\).

If \(\alpha\ge[4(k+1)(2p)^p]^{1/(p-1)}\), then \(\alpha\ge2\) and \(\alpha^{p-1}\ge2C_{p,k}\). By (1) and (6),
\[
 \alpha^{p-1}f(t/\alpha)\ge
 \tfrac12 \alpha^{p-1} e^{-t/\alpha}
 \ge C_{p,k}e^{-t/2}\ge -q'(t).
\]
This proves the upper bound in the theorem. Formula (5) gives precisely the admissible final interval including its endpoint. The analytic function is nonconstant, so wherever nonincreasing it decreases strictly. This completes the proof.

## Related Work
Qi's Proposition 3.1 [Qi (2001)](https://rgmia.org/papers/v4n2/mathieu.pdf#page=6) (p. 190) already proves the decreasing case \(p=2,\ k=3,\ \alpha=1\), giving the sharper bound \(c_{2,3}\le1\) in that instance. The uniform explicit intervals above address every parameter pair in Open Problem 4.4; the continuous extrema also identify their exact boundaries without asserting elementary closed forms. Other questions concerning the best constants in upper and lower bounds for Mathieu's series, for instance the bounds treated by Hoorfar and Qi [Hoorfar and Qi (2007)](https://doi.org/10.1155/2007/94854) and Nemes [Nemes (2012)](https://arxiv.org/abs/1207.5219v2), are distinct from this kernel question.

## AI Usage
OpenAI Dot developed the proof and wrote the note.
## AI Reviewers
A different OpenAI Dot agent independently checked the mathematical argument, the original question and the scope of earlier work. No human or formal verification is claimed.

