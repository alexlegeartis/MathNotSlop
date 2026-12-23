# Original question

Diaconis and Saloff-Coste study probability weights proportional to $\theta^{d(\sigma,\sigma_0)}$ under a random-transposition Metropolis chain. Following their theorem for the Cayley metric, they write:

> “We conjecture that order $n\log n$ steps are necessary and suffice for any reasonable metric” *Diaconis and Saloff-Coste, Remark 3 after Theorem 2.1, [p. 114](https://www2.stat.duke.edu/~scs/Courses/Stat376/Papers/ConvergeRates/DiaconisMetropWhatDoWeKnow.pdf#page=3) (Diaconis and Saloff-Coste 1995)*

Journal Remark 3 (Diaconis and Saloff-Coste 1998, 22) explicitly names the footrule (2.2b). The conference footrule is (2.2a) on p. 113, misnumbered in Remark 3.

Take the center and starting state to be the identity permutation on $[n]=\{1,\ldots,n\}$. The footrule energy and target law are $$D(\sigma)=\sum_{i=1}^{n}|\sigma(i)-i|,
 \qquad
 \pi_{\theta,n}(\sigma)=Z_{\theta,n}^{-1}\theta^{D(\sigma)}
 \quad(0<\theta<1).$$ Each step proposes swapping two independent uniform positions, equivalently two uniform labels. Accept with probability $\min\{1,\theta^{D(\sigma')-D(\sigma)}\}$; equal positions stay put. The symmetric proposal gives detailed balance since the stationary flow equals the proposal probability times the smaller stationary weight. Time counts all proposals.

# A fixed prefix



**Theorem 1**. *Let $d_{\mathrm{id}}(t)$ be the total variation distance to $\pi_{\theta,n}$ after $t$ steps from identity. Write $r=\theta^2$. For each even $m$ with $2\le m\le n$, $$d_{\mathrm{id}}(t)\ge
 1-(1+r)^{-m/2}
 -\frac{t}{n^2}\left(\frac{2mr}{1-r}+\frac{4r}{(1-r)^2}\right).$$ Thus for each fixed $\theta$ the identity-start $1/4$-mixing time is $\Omega_\theta(n^2)$. In fact $d_{\mathrm{id}}(t_n)\to1$ whenever $t_n=o(n^2)$.*





*Proof.* Let $A_m=\{\sigma:\sigma(i)=i \text{ for }1\le i\le m\}$. For each subset $S$ of the $m/2$ adjacent pairs $(1,2),(3,4),\ldots,(m-1,m)$, swap the entries at the pairs in $S$. The resulting images of $A_m$ are disjoint, since the first $m$ entries identify $S$; each swap map is injective. The energy rises by $2|S|$, so the sum of the masses of these images is $\pi_{\theta,n}(A_m)(1+r)^{m/2}$. In particular, $$\pi_{\theta,n}(A_m)\le(1+r)^{-m/2}.$$

Next bound the probability of leaving $A_m$ from any $\sigma\in A_m$. A suffix swap does not leave. For $i<j\le m$ the energy rises by $2(j-i)$, so the sum of acceptances over these unordered pairs is at most $m\sum_{k\ge1}r^k=mr/(1-r)$. If $i\le m<j$, put $v=\sigma(j)$. The contribution of the two positions changes by $$(v-i)+(j-i)-|v-j|=2(\min(v,j)-i).$$ The acceptance probability is then at most $r^{v-i}+r^{j-i}$. The values $v$ range over the suffix, just as $j$ does. Hence the sum of the cross-prefix acceptances is at most $$2\sum_{i\le m<j}r^{j-i}
 \le 2\sum_{a\ge0}\sum_{b\ge1}r^{a+b}
 =\frac{2r}{(1-r)^2}.$$ Each unordered pair is proposed with probability $2/n^2$. Conditional on no previous exit, the one-step exit probability is therefore bounded by $C_m/n^2$, with $C_m=2mr/(1-r)+4r/(1-r)^2$. Since the chain starts in $A_m$, its probability to be in $A_m$ at time $t$ is at least $1-tC_m/n^2$. Testing this event gives the stated bound.

Fix even $m$ with $(1+r)^{-m/2}\le1/4$: distance stays at least $1/2$ up to $n^2/(4C_m)$. For $t_n=o(n^2)$, the liminf is at least $1-(1+r)^{-m/2}$ for every fixed even $m$; let $m$ increase. ◻



# Related Work

The Cayley result (Diaconis and Saloff-Coste 1995, 1998) uses another energy. Zhong’s footrule lower bound (Zhong 2021, sec. 3.4, Theorem 3.7) uses $\beta=-\log\theta$ of order $1/n$; here $\beta>0$ is fixed. No matching upper bound or cutoff is claimed.

# AI Usage

OpenAI Dot developed the fixed-prefix and disjoint-toggle proof and checked both original versions.

# AI Reviewers

An independent AI reviewer checked the fixed parameter, energy changes, proposals, stationary mass and total variation bounds.





Diaconis, Persi, and Laurent Saloff-Coste. 1995. “What Do We Know about the Metropolis Algorithm?” In *Proceedings of the Twenty-Seventh Annual ACM Symposium on Theory of Computing*, 112–29. ACM. <https://www2.stat.duke.edu/~scs/Courses/Stat376/Papers/ConvergeRates/DiaconisMetropWhatDoWeKnow.pdf>.





———. 1998. “What Do We Know about the Metropolis Algorithm?” *Journal of Computer and System Sciences* 57 (1): 20–36. <https://doi.org/10.1006/jcss.1998.1576>.





Zhong, Chenyang. 2021. “Mallows Permutation Models with $L^1$ and $L^2$ Distances I: Hit and Run Algorithms and Mixing Times.” <https://arxiv.org/abs/2112.13456>.




