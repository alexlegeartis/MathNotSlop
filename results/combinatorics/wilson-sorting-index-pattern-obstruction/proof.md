# Original question

Wilson (Wilson 2010, sec. 4, p. 9) asks whether $\operatorname{DIS}$ can be written as a Mahonian $d$-function for some $d$. In the terminology of Babson and Steingrímsson (Babson and Steingrímsson 2000), a $d$-function is a fixed linear combination of counts of generalized permutation patterns of length at most $d$, allowing required position adjacencies and endpoint restrictions. We prove a stronger obstruction for mesh patterns (Brändén and Claesson 2011), which can require specified cells of the position–value grid of an occurrence to be empty. This includes the generalized patterns in the question.

Write $C(\pi)$ for the cost of selection-sorting $\pi$: put the largest remaining entry in the rightmost remaining position, and add the distance of each swap. In Wilson’s notation $\operatorname{DIS}(\pi)=C(\pi^{-1})$ and $\operatorname{IDIS}(\pi)=C(\pi)$.



**Theorem 1**. *Neither $\operatorname{DIS}$ nor $\operatorname{IDIS}$ is a fixed rational function of finitely many mesh-pattern counts that is defined on all permutations. In particular neither is a $d$-function for any finite $d$.*



# The two-step rotation

Put $\pi_n=3\,4\,\cdots\,n\,1\,2$, with $\pi_2=1\,2$, and set $c_n=C(\pi_n)$. For $n\ge4$, the largest entry $n$ moves from position $n-2$ to $n$, and $n-1$ then moves from $n-3$ to $n-1$. Both swaps have distance two. The remaining prefix is $\pi_{n-2}$, so $c_n=c_{n-2}+4$. Since $c_2=0$ and $c_3=3$, $$c_n=\begin{cases}
 2n-4,&n\text{ even},\\
 2n-3,&n\text{ odd}.
 \end{cases}$$ Thus $\operatorname{IDIS}(\pi_n)=\operatorname{DIS}(\pi_n^{-1})=c_n$.

Fix a mesh pattern of length $d$. Separate its possible occurrences on $\pi_n$ by the subset of the two terminal sites that is selected. If $u$ sites must come from the long increasing block, their order relative to one another and to all selected terminal sites is fixed, so the case either has the required order type or contributes zero. The choice of those sites is described by their $u+1$ nonnegative gaps with total $n-2-u$.

Every omitted point in a particular long-block gap lies in one fixed position–value cell relative to the selected points. Indeed the long block increases, lies before the terminal block, and has larger values than that entire block. The cell of an omitted terminal site is likewise fixed. A shading restriction therefore either rejects the whole case or sets some of the long-block gaps to zero. If $s>0$ gaps remain free, the resulting count is, for sufficiently large $n$, $$\binom{n-2-u+s-1}{s-1},$$ and if none remain it is eventually zero. Summing over the finitely many terminal subsets makes every fixed mesh count on $\pi_n$ eventually polynomial in $n$. The same holds for $\pi_n^{-1}$, since inversion transposes the permutation plot and the chosen mesh cells.

Any fixed rational expression of these counts, where defined, is thus eventually a rational function of $n$ on either family. If it equals $2n-4$ on all large even integers, it is identically $2n-4$: the polynomial numerator of the difference has infinitely many roots. It then cannot equal $2n-3$ on the odd integers. This proves both obstructions.

# Related work and scope

Wilson excluded equality with a list of known statistics and posed the finite-$d$ question. Petersen (Petersen 2011) independently studied and generalized the sorting index. The obstruction here concerns fixed finite expressions in pattern counts; it makes no claim about infinite expansions or other descriptions of selection sort.

# AI Usage

OpenAI Dot found the parity witness, proved eventual polynomiality for mesh counts by gap enumeration, and checked the original $\operatorname{DIS}$ and $\operatorname{IDIS}$ conventions and related work.

# AI Reviewers

A separate OpenAI reviewer checked the rotation recurrence, anchored and mesh count argument, inverse convention and rational-function extension.





Babson, Eric, and Einar Steingrímsson. 2000. “Generalized Permutation Patterns and a Classification of the Mahonian Statistics.” *Séminaire Lotharingien de Combinatoire* 44: B44b.





Brändén, Petter, and Anders Claesson. 2011. “Mesh Patterns and the Expansion of Permutation Statistics as Sums of Permutation Patterns.” *Electronic Journal of Combinatorics* 18 (2): P5. <https://doi.org/10.37236/2001>.





Petersen, T. Kyle. 2011. “The Sorting Index.” *Advances in Applied Mathematics* 47 (3): 615–30. <https://doi.org/10.1016/j.aam.2011.02.001>.





Wilson, Mark C. 2010. “An Interesting New Mahonian Permutation Statistic.” *Electronic Journal of Combinatorics* 17 (1): R147. <https://doi.org/10.37236/419>.




