# Original question

Partition a finite set into $M$ blocks. A family is $M$-part Sperner if no two distinct comparable sets differ only within one block. For equal block size $2^\ell-1$, Aydinian et al. (Aydinian et al. 2011) label the local ranks $0,\ldots,2^\ell-1$ in decreasing order of their binomial weights, allowing arbitrary tie orders. Let $\mathcal F_0^{(M)}$ denote the families obtained by retaining all rank tuples whose labels have bitwise XOR zero. Their conjecture states:

> If $\mathcal F\in\mathcal F_0^{(M)}$, then $\mathcal F$ is a maximum size $M$-part Sperner family. *Conjecture 7.1(i), p. 720, (Aydinian et al. 2011).*

Part (iii) further proposes that the unrestricted partition maximum is “realized by $\mathcal F\in\mathcal F_0^{(M)}$ ” (Aydinian et al. 2011, Conjecture 7.1(iii), p. 720). We refute both statements with the same equal partition.



**Theorem 1**. *Partition $35$ points into five blocks $X_i$ of size seven. The family $$\mathcal U=\{A: 1\le |A\cap X_i|\le 6\text{ for every }i,\quad
                       |A|\equiv 0\pmod{6}\}$$ is five-part Sperner and has $5{,}370{,}441{,}552$ members. Every proposed XOR-zero family on these blocks has $5{,}327{,}114{,}240$ members.*





*Proof.* A proper inclusion changing only one block changes the total size by one to five, so it cannot occur between members of $\mathcal U$.

Put $P(x)=\sum_{j=1}^6\binom{7}{j}x^j
          =7x(1+x)(1+x+x^2)^2$. The count is the sum of coefficients of $P(x)^5$ of degree divisible by six. For $\zeta=e^{\pi i/3}$, we have $P(1)=126$, $P(\zeta^2)=P(\zeta^3)=P(\zeta^4)=0$, and $P(\zeta)=28\sqrt3\,e^{7\pi i/6}=\overline{P(\zeta^5)}$. The roots-of-unity filter gives $$|\mathcal U|
  =\frac{126^5+(28\sqrt3)^5\sqrt3}{6}
  =5{,}370{,}441{,}552 .$$

For the XOR construction the weights in label order are $(35,35,21,21,7,7,1,1)$, regardless of ties. Their unnormalized Walsh transform has nonzero values $128,96,40,16$. Indeed the lowest bit’s odd characters vanish, and the other four values are twice the Walsh transform of $(35,21,7,1)$. Applying the filter of (Aydinian et al. 2011, Theorem 7.2) gives the XOR-zero count $$\frac{128^5+96^5+40^5+16^5}{8}=5{,}327{,}114{,}240 .$$ The excess is $43{,}327{,}312$. The equal partition used above is also allowed in part (iii). ◻



# Related Work

Aydinian et al. use total-size congruences in Example 4.1 and restrict to central local ranks in Theorem 5.7 to get asymptotic lower bounds. Here the exact interval $1,\ldots,6$ and modulus six give a strict comparison with their proposed value. Their Theorem 7.3 proves part (i) for $\ell=2$; they also report a check for $M=\ell=3$. Their discussion of different weights does not contradict the conjecture for the binomial weights used here. The [companion note](https://github.com/alexlegeartis/MathNotSlop/tree/main/results/combinatorics-and-graph-theory/aydinian-multipart-sperner-classification) addresses part (ii), which concerns the equality classification, not the maximum value. A targeted search, including work from 2025 onward, did not identify this strict comparison in earlier work.

# AI Usage

OpenAI Dot looked for a congruence construction with fewer available ranks per block, identified the five-block witness, and derived the exact counts using cyclic and XOR convolutions.

# AI Reviewers

A separate OpenAI reviewer checked the original clauses and the Walsh formula in the source, verified the Sperner condition, and independently replayed the exact cyclic and XOR counts.





Aydinian, Harout, Éva Czabarka, Péter L. Erdős, and László A. Székely. 2011. “A Tour of $M$-Part $L$-Sperner Families.” *Journal of Combinatorial Theory, Series A* 118 (2): 702–25. <https://doi.org/10.1016/j.jcta.2010.09.006>.




