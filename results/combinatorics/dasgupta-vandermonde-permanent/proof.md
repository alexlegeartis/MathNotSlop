# The questions

In the author manuscript of (Dasgupta et al. 2001), Problem 3 appears on page 9 and Problem 4 on page 10. Let $x_1,\ldots,x_k$ be nonzero complex numbers, let $S_k$ be the permutation group on $\{1,\ldots,k\}$, and define $$A_j(T)=\sum_{\substack{\sigma\in S_k\\ \sigma(\{1,\ldots,j\})=T}}
 \prod_{r=1}^k x_{\sigma(r)}^{\,k-r}
 \qquad (|T|=j).$$ Problem 4 asks whether vanishing of every $A_j(T)$, for a fixed $1\le j<k$, forces equality of two $x_i$. Problem 3 is the case $j=1$. These questions occur in the discussion of equations (2) and (3). They are not the separate Conjecture 2 of that paper.

# Counterexample

Let $k=6$, take $\zeta=e^{2\pi i/6}$, and put $x_i=\zeta^{i-1}$ for $1\le i\le6$. These numbers are nonzero and distinct. Fix $i$. Dividing each of the other five variables by $x_i$ gives the set $\{\zeta,\zeta^2,\ldots,\zeta^5\}$. The factor in a summand from the first position is $x_i^5$, and the degrees in the other positions add to $0+1+2+3+4=10$. Consequently $$A_1(\{i\})=x_i^{15}\sum_{\pi}\zeta^{\sum_{a=1}^5 a\pi(a)},$$ where $\pi$ ranges over bijections from $\{1,\ldots,5\}$ to $\{0,\ldots,4\}$.

Here is a recurrence verifying the six exponent counts. For $B\subseteq\{0,\ldots,4\}$ and $r\in\mathbb Z/6\mathbb Z$, let $N_B(r)$ count bijections of $\{1,\ldots,|B|\}$ to $B$ for which the weighted sum is $r$ modulo 6. With $N_\varnothing(r)=\mathbf1_{\{r=0\}}$, deleting the value at position $|B|$ gives $$N_B(r)=\sum_{b\in B}N_{B\setminus\{b\}}(r-|B|b).$$ For $B=\{0,1,2,3,4\}$ this gives, in residue order $0,\ldots,5$, $$(20,22,14,28,14,22).$$ Using $\zeta^3=-1$ and $\zeta^2-\zeta+1=0$, the sum is $$20+22\zeta+14\zeta^2+28\zeta^3+14\zeta^4+22\zeta^5
 =-8+8\zeta-8\zeta^2=0.$$ Thus all six singleton sums vanish.

For $j=5$, the condition fixes $\sigma(6)=i$, where $i$ is the complement of $T$. The free exponents are now $1,\ldots,5$, a unit shift of $0,\ldots,4$. Hence $A_5(T)=(\prod_{\ell\ne i}x_\ell)x_i^{-5}A_1(\{i\})=0$. No other fixed-$j$ assertions are addressed.

# Related work and scope

The sums here are permanents of specific submatrices of the order-six Fourier matrix, up to scalar factors. This calculation addresses the two questions identified above. It makes no claim to a general Fourier-minor classification or to a result on Snevily’s conjecture. Targeted searches did not locate an earlier answer to these two questions using this minor.

# AI Usage

OpenAI Dot identified the original question, found the sixth-root example, and evaluated the exact residue recurrence. An independent OpenAI researcher prepared the note after checking the calculation.

# AI Reviewers

A separate OpenAI research agent checked the author manuscript, independently recomputed the counts, verified the reduction at a sixth root of unity and the complementary case, and searched for directly matching prior results. No formal proof assistant was used.





Dasgupta, Samit, Gyula Károlyi, Oriol Serra, and Balázs Szegedy. 2001. “Transversals of Additive Latin Squares.” *Israel Journal of Mathematics* 126: 17–28. <https://doi.org/10.1007/BF02784149>.




