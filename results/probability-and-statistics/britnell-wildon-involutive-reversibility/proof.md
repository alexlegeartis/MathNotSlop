# Original question

On $\{0,\ldots,n-1\}$ let $B_{ij}=\binom ij$, let $J=J(n)$ reverse the order, and put $H^\lambda=B\operatorname{diag}(\lambda)B^{-1}$ and $P^\lambda=H^\lambda J$. When $P^\lambda$ is stochastic, its walk first takes a down-step according to $H^\lambda$, then reverses. Britnell and Wildon classify these kernels under the stronger assumption of reversibility at every truncated size. Their Conjecture 1.9 asks whether, for a stochastic $P^\lambda$, the kernel

> “is reversible if and only if $P^\lambda$ is one of the matrices in Theorem 1.8, or $P^\lambda=J(n)$.” *Britnell and Wildon, Conjecture 1.9, [2021 preprint, p. 7](https://arxiv.org/pdf/2102.08469v1#page=7); [2022 publication, p. 7](https://heilbronn.ac.uk/wp-content/uploads/2022/10/wildon-paper1.pdf#page=7) (Britnell and Wildon 2022)*

Here reversibility means detailed balance with a strictly positive stationary probability. This is the setting of their Lemma 7.1. At the end we separate the convention that allows zero stationary masses.



**Theorem 1**. *For $n\ge3$, a stochastic $P^\lambda$ is reversible if and only if it belongs to one of the three families in Britnell–Wildon’s Theorem 1.8 or is $J(n)$.*



# A symmetric Pascal triangle

Write $N=n-1$. For $0\le j\le i\le N$ put $F_{ij}=H^\lambda_{ij}/\binom ij$, and set $b_j=F_{N,j}$. The binomial transform gives $$F_{ij}=\sum_{h=0}^{i-j}(-1)^h\binom{i-j}{h}\lambda_{j+h},
 \qquad F_{ij}=F_{i+1,j}+F_{i+1,j+1}\quad(i<N).$$ Thus, for $k+l\le N$, $$S_k(l):=F_{N-k,l}=\sum_{j=0}^{k}\binom kj b_{l+j}.$$ The bottom coefficients are nonnegative and $\sum_j\binom Nj b_j=1$. In the new indices $k=N-x$, $l=N-z$, the transition probability from the old state $x$ to $z$ is $\binom{N-k}{l}S_k(l)$ on this triangle, and zero outside it.

Let $\pi$ be a strictly positive stationary probability satisfying detailed balance, and set $D_k=\pi_{N-k}/\binom Nk$. The identity $\binom Nk\binom{N-k}{l}=\binom Nl\binom{N-l}{k}$ makes detailed balance precisely the symmetry of $U_{kl}=D_k S_k(l)$. If $a=\min\{j:b_j>0\}$, comparing $U_{0k}$ with $U_{k0}$ shows that $b_k>0$ holds exactly when $k\ge a$. Indeed $S_k(0)=\sum_{j=0}^k\binom kj b_j>0$ holds exactly then. Consequently $U_{kl}>0$ exactly on the part $a\le k+l\le N$. If $a=N$, Pascal gives $H^\lambda=I$ and $P^\lambda=J$. Henceforth $a<N$.

For $k<N$ define $r_k=D_{k+1}/D_k$ and $z_k=r_k/(1+r_k)$. Pascal’s identity and symmetry give $$U_{k+1,l}=r_k(U_{kl}+U_{k,l+1}),\qquad
 U_{k,l+1}=r_l(U_{kl}+U_{k+1,l}).$$ For $a\le k+l<N$ the terms are positive; eliminating either unknown gives $1-r_kr_l>0$, and $$\label{steps}
 \frac{U_{k+1,l}}{U_{kl}}=\frac{z_k}{1-z_k-z_l},
 \qquad
 \frac{U_{k,l+1}}{U_{kl}}=\frac{z_l}{1-z_k-z_l}.$$ Comparing the two paths around a square with $a\le k+l\le N-2$ therefore gives $$z_{k+1}-z_k=z_{l+1}-z_l.$$ If $a\le N-3$, consecutive increments at $k,k+1$ ($0\le k\le N-3$) each equal the increment at $l=N-3-k$. Thus the $z_k$ are affine. For $N=2$ affinity is automatic.

# Identifying the bottom row

First suppose $a=0$. Write $z_l=z_0+d l$. Using <a href="#steps" data-reference-type="eqref" data-reference="steps">[steps]</a> with $k=0$ gives $$\frac{b_{l+1}}{b_l}=\frac{z_0+d l}{1-2z_0-d l}
 \qquad(0\le l<N).$$ If $d=0$, these are the Bernoulli pattern weights $b_l=p^l(1-p)^{N-l}$, with $p=z_0/(1-z_0)\in(0,1)$; this is the family $\gamma^{(c)}$ with $c=(1-p)/p$. For $d>0$, put $A=z_0/d$ and $B=(1-2z_0)/d-N+1$. Both are positive, the latter by the denominator at $l=N-1$. The ratio is $(A+l)/(B+N-1-l)$, identifying the weights proportional to $(A)^{\overline{l}}(B)^{\overline{N-l}}$, where bars above denote rising factorials. This is $\gamma^{(A-1,B-1)}$. For $d<0$, put $e=-d$, $A=z_0/e$, $B=(1-2z_0)/e+N-1$. Positivity at $l=N-1$ for the numerator and $l=0$ for the denominator gives $A,B>N-1$. The ratio is $(A-l)/(B-N+1+l)$, identifying weights proportional to $(A)^{\underline{l}}(B)^{\underline{N-l}}$, with falling factorials. This is $\delta^{(A+1,B+1)}$.

Now suppose $1\le a<N$ and write $x=b_{a+1}/b_a>0$. On $k+l=a$ we have $S_k(l)=b_a$, so $D_k=D_l$. On $k+l=a+1$, we have $S_k(l)=b_{a+1}+k b_a$. Comparing the pair $(k+1,a-k)$ in the second identity and $(k,a-k)$ in the first yields $$r_k=\frac{x+a-k}{x+k+1},\qquad
 z_k=\frac{x+a-k}{2x+a+1}\qquad(0\le k\le a).$$ If $a\le N-3$, affinity extends this formula to all $k<N$. The ratios in row $k=0$ of <a href="#steps" data-reference-type="eqref" data-reference="steps">[steps]</a> now read $$\frac{b_{l+1}}{b_l}=\frac{x+a-l}{l-a+1}\qquad(a\le l<N).$$ This is the falling-factorial row with $A=x+a>N-1$ and the positive integer $B=N-a$; its support is exactly $l\ge a$. If $a=N-1$, the same identification with $A=a+x,\ B=1$ follows directly from the two nonzero weights.

It remains to consider $1\le a=N-2$. Put $y=b_N/b_a$. The boundary formulas give $D_1/D_0=(x+a)/(x+1)$; balance at $(0,N-1)$ gives $D_{N-1}/D_0=x/(x+a+1)$. Balance at $(1,N-1)$ is then $$(x+a)(x+a+1)(y+x)
 =x(x+1)\bigl[y+(a+1)x+a(a+1)/2\bigr].$$ The difference factors as $a(2x+a+1)[y-x(x-1)/2]$. Thus $y=x(x-1)/2>0$ and $x>1$. This gives exactly the falling-factorial weights with $A=a+x>N-1,\ B=2$.

In every case, the matching ratios and the normalization fix the bottom row, and Pascal fixes all the other rows. To relate the factorials to the authors’ weights, multiply by $\binom Nl$: for the rising row this is proportional to $\binom{l+A-1}{l}\binom{N-l+B-1}{N-l}$, and for the falling row to $\binom Al\binom B{N-l}$. These are the bottom weights in their (1.2) and (1.4). In particular, when $B$ is a positive integer the hypergeometric case is within the allowed $\delta$ domain of Theorem 1.8. The converse is already given by their Theorems 1.5 and 1.8 for the three families; $J$ is symmetric.

#### Small sizes and the reversibility convention.

For $n=1$ the kernel is $J(1)$. For $n=2$ it has rows $(0,1)$ and $(p,1-p)$ in the original order; there is positive detailed balance exactly for $0<p\le1$, the Bernoulli family or $J(2)$. If one instead calls a kernel reversible when it admits a detailed-balance probability with zeros, the proposed classification is false: $\lambda=(1,0,\ldots,0)$ sends every state to $N$, so the point mass at $N$ gives detailed balance, but the kernel is not one of the listed examples for $n\ge2$.

# Related work

Britnell and Wildon (Britnell and Wildon 2022) classified reversible kernels at every truncation and checked Conjecture 1.9 at finite sizes. This proof assumes reversibility only at the given size. Ochiai et al. (Ochiai et al. 2014) study anti-diagonal spectra. Conjecture 2.6 is separate.

# AI Usage

OpenAI Dot derived the local balance identity and boundary cases.

# AI Reviewers

A separate AI research pass checked the exact conjecture, support argument, parameter ranges, and small sizes.





Britnell, John R., and Mark Wildon. 2022. “Involutive Random Walks on Total Orders and the Anti-Diagonal Eigenvalue Property.” *Linear Algebra and Its Applications* 641: 1–47. <https://doi.org/10.1016/j.laa.2022.01.018>.





Ochiai, Hiroyuki, Makiko Sasada, Tomoyuki Shirai, and Takashi Tsuboi. 2014. “Eigenvalue Problem for Some Special Class of Anti-Triangular Matrices.” <https://arxiv.org/abs/1403.6797>.




