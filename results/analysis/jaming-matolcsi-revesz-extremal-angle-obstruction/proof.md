# An interval of excluded angles in a positive definite extremal construction (2008)

## Original question

Jaming, Matolcsi and Révész, [arXiv:0801.0941v1, pp.9–10](https://arxiv.org/pdf/0801.0941v1#page=10), submitted 7 January 2008, subsequently *Journal of Fourier Analysis and Applications* 15(4) (2009), 561–582, [DOI 10.1007/s00041-008-9057-6](https://doi.org/10.1007/s00041-008-9057-6), write: “Actually, we believe that for every $0<\theta<\pi/2$ there is a unique $r$ such that $f_\zeta$ is extremal.”

The functions are given in Eq. (6). With $m(x)=(1-x^2)_+^2$, $\varphi=m*m$ and $\zeta=(r/(2\pi))e^{i\theta}$, their family is
\[
f_\zeta=(1+2\cos(2\theta)r^{-2}D^2+r^{-4}D^4)\varphi.
\]

## Theorem

If $-1<\cos(2\theta)\leq-1+2^{-200}$, then $f_\zeta$ takes a negative value for every $r>0$. Hence these angles admit no extremal ray generator in the source's cone of nonnegative positive definite functions.

## Proof

Write $t=r^{-2}>0$, $c=\cos(2\theta)$ and $f=\varphi+2ct\varphi''+t^2\varphi^{(4)}$. The even, nonnegative, nonzero function $\varphi$ is supported on $[-2,2]$ and is $C^4$: the second weak derivative of $m$ is a bounded compactly supported function, hence its convolution with itself is continuous, as are the lower derivatives of $\varphi$. Integration by parts with $\widehat g(\xi)=\int g(x)e^{-2\pi i x\xi}\,dx$ gives, for complex $\xi$,
\[
\widehat f(\xi)=\bigl(1+2ct(2\pi i\xi)^2+t^2(2\pi i\xi)^4\bigr)\widehat\varphi(\xi).
\]

### Small $t$

For $0<t\leq1/2000$, put $y=\sqrt{20t}\in(0,1/10]$. The convolution integral is
\[
\varphi(2-y)=\int_0^y s^2(y-s)^2(2-s)^2(2-y+s)^2\,ds.
\]
Set $s=yw$ and use $(2-yw)(2-y(1-w))=4-2y+y^2w(1-w)$. The beta integrals of $w^j(1-w)^j$ for $j=2,3,4$ are $1/30,1/140,1/630$. Expansion gives
\[
\varphi(2-y)=\frac{8y^5}{15}-\frac{8y^6}{15}+\frac{4y^7}{21}-\frac{y^8}{35}+\frac{y^9}{630}.
\]
Even-order derivatives in $x=2-y$ equal those in $y$. Differentiation and substitution $t=y^2/20$ give $f(2-y)/y^5=A(y)+cB(y)$, where
\[
A(y)=\frac{52}{75}-\frac{76y}{75}+\frac{62y^2}{105}-\frac{26y^3}{175}+\frac{107y^4}{7875},\quad
B(y)=\frac{16}{15}-\frac{8y}{5}+\frac{4y^2}{5}-\frac{4y^3}{25}+\frac{2y^4}{175}.
\]
Since $0<y\leq1/10$,
\[
A(y)\leq\frac{52}{75}+\frac{62}{10500}+\frac{107}{78750000}<\frac7{10},\qquad
B(y)\geq\frac{16}{15}-\frac4{25}-\frac4{25000}>\frac9{10}.
\]
Since $c\leq-9/10$, this gives $A(y)+cB(y)<-11/100$ and $f(2-y)<0$.

### Large $t$

For $t\geq1/2000$, suppose instead $f\geq0$. The evenness of $f$ and $\widehat f(0)=\widehat\varphi(0)>0$ imply
\[
\widehat f(i/(2\pi\sqrt t))=\int f(x)\cosh(x/\sqrt t)\,dx\geq\widehat\varphi(0).
\]
The support and nonnegativity of $\varphi$ also give $\widehat\varphi(i/(2\pi\sqrt t))\leq e^{2/\sqrt t}\widehat\varphi(0)$. At this imaginary argument the multiplier in the transform identity is $2(1+c)$, so
\[
1\leq 2(1+c)e^{2/\sqrt t}\leq2^{1-200}e^{2\sqrt{2000}}<2^{1-200}4^{90}=2^{-19}<1.
\]
This is impossible, as $2\sqrt{2000}<90$ and $e<4$. Both cases cover all $r>0$. QED.

## Related Work and scope

This is a full negative answer to the explicitly stated all-angle existence-and-uniqueness conjecture in the proof of Proposition 3.4. The example at $\theta=\pi/4$ in that proposition is not contradicted. There is no claim to the exact admissible-angle classification or to a classification of all extreme rays.

## AI Usage

OpenAI Dot located the problem, derived the imaginary-axis and boundary obstructions, quantified the interval and drafted the proof. 

## AI Reviewers

A different OpenAI Dot agent independently checked the original source, the proof and scoped priority. No human or formal verification is claimed.
