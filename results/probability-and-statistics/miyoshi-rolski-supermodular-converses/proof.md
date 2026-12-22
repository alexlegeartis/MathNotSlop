#### Original questions.

Miyoshi and Rolski (Miyoshi and Rolski 2004, Remark 1) ask whether (i) decrease of $(X_0,X_n)$ in supermodular order for $n\geq0$ implies a stochastically monotone transition matrix $P$, and whether (ii) supermodular regularity of the entire stationary chain implies that $P$ and its time reversal are both stochastically monotone. Here $P$ is stochastically monotone if $P(x,A)$ is nondecreasing in $x$ for each upper set $A$.

#### Supermodular regularity.

A function $f$ on a product of ordered spaces is supermodular if $f(x)+f(y)\le f(x\wedge y)+f(x\vee y)$, using coordinatewise minimum and maximum. A stationary process $Z$ is supermodular-regular if for every such test $f$ the quantity $$\mathbb E f(Z_0,Z_{g_1},Z_{g_1+g_2},\ldots,Z_{g_1+\cdots+g_k})$$ is nonincreasing separately in the nonnegative integer gaps $g_1,\ldots,g_k$. This includes $g_i=0$.



**Lemma 1**. *If $C$ and $U$ are independent stationary supermodular-regular processes and $h$ is increasing in each coordinate, then $h(C,U)$ is supermodular-regular.*





*Proof.* Fix two gap vectors $g\le g'$, and denote the corresponding observations of the two processes by $\mathbf C_g,\mathbf U_g$, and so on. With $\mathbf U_g=u$ fixed, the map $$c\longmapsto f\bigl(h(c_0,u_0),\ldots,h(c_k,u_k)\bigr)$$ is supermodular, because each component map preserves minimum and maximum. Independence therefore permits replacing $\mathbf C_g$ by $\mathbf C_{g'}$ without increasing the expectation. In the resulting intermediate expectation, condition on $\mathbf C_{g'}$ and do the same for $\mathbf U_g$. The argument uses the actual observation vectors at each set of times and so also covers repeated times. ◻





**Theorem 1**. *The two converse implications in Remark 1 are false, even for strictly positive reversible transition matrices with uniform stationary distribution.*





*Proof.* Let $C$ and $U$ be independent stationary binary chains with transition kernels $$K_a(i,j)=(1-a)/2+a\,\mathbf 1_{\{i=j\}},\qquad i,j\in\{0,1\},$$ using $a=3/4$ for $C$ and $a=1/4$ for $U$. Both chains are reversible and forward and backward stochastically monotone, so they are supermodular-regular by Miyoshi and Rolski’s Theorem 1 (Miyoshi and Rolski 2004), originally due to Hu and Pan (Hu and Pan 2000). Set $X_j=2U_j+C_j$. This increasing encoding gives regularity by the lemma. It is also bijective, so the resulting process is a Markov chain, with transition matrix in the order $0<1<2<3$ given by $$P=\frac1{64}
 \begin{pmatrix}
 35&5&21&3\\
 5&35&3&21\\
 21&3&35&5\\
 3&21&5&35
 \end{pmatrix}.$$ It is positive and symmetric. But $P(1,\{3\})=21/64$ and $P(2,\{3\})=5/64$, so neither the forward kernel nor its time reversal is stochastically monotone in the scalar order. Regularity already contains the two-time decrease in (i), so the same chain refutes both implications. ◻



# Related Work

The sufficient implications of Hu and Pan (Hu and Pan 2000) and Miyoshi and Rolski (Miyoshi and Rolski 2004) remain valid. The construction addresses their two converse questions for stationary discrete-time chains.

# AI Usage

An OpenAI research agent derived the preservation of regularity under the independent two-coordinate construction and designed the four-state counterexample.

# AI Reviewers

An independent OpenAI research agent checked the original questions, the conditioning argument including zero gaps, and all transition probabilities.





Hu, Taizhong, and Xiaoming Pan. 2000. “Comparisons of Dependence for Stationary Markov Processes.” *Probability in the Engineering and Informational Sciences* 14 (3): 299–315. <https://www.cambridge.org/core/journals/probability-in-the-engineering-and-informational-sciences/article/abs/comparisons-of-dependence-for-stationary-markov-processes/C70F361737DAF12D177BC3A0BC423D15>.





Miyoshi, Naoto, and Tomasz Rolski. 2004. “Ross-Type Conjectures on Monotonicity of Queues.” *Australian & New Zealand Journal of Statistics* 46 (1): 121–31. <https://math.uni.wroc.pl/~rolski/Publications/darylF2f.pdf#page=8>.




