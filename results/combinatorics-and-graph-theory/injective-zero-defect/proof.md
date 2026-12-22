For a finite word $w$, let $D(w)$ be $|w|+1$ minus the number of its distinct palindromic factors, including the empty word. For an infinite word $u$, define $D(u)$ as the supremum of $D(w)$ over finite factors $w$. A word of defect zero is called *rich*. An injective substitution means injective on the entire free monoid, not merely on letters.

The unrestricted Zero Defect conjecture was proposed in 2008. Bucci and Vaslet found a ternary counterexample in 2012, but its substitution is not injective. The 2013 Fields workshop list formulates the injective version for generalized palindromic defect and explicitly singles out the classical case as open (Fields Institute Workshop on Challenges in Combinatorics on Words 2013, sec. 9 and §11(4)). In the classical case, the conjecture is:

> If an infinite word is a fixed point of primitive injective morphism, then its set of factors has either $G$-defect 0 or $+\infty$. *[Fields workshop (2013), §11(4)](https://www.fields.utoronto.ca/programs/scientific/12-13/words/OpenProblemList.pdf#page=6)*

# Related Work

The binary case of the original conjecture was proved by Labbé, Pelantová and Starosta (Labbé, Pelantová, and Starosta 2017). The earlier noninjective example can be expressed as a palindromic expansion of a rich binary fixed point (Labbé, Pelantová, and Starosta 2017, sec. 8); we use that architecture, but construct an injective substitution. A targeted search through December 2026 did not identify an earlier counterexample to the injective assertion.



**Theorem 1**. *There is a primitive injective morphism whose fixed point $u$ is aperiodic and satisfies $0<D(u)<\infty$.*



#### The substitution.

Set $Q=\texttt{bcebecb}$ and $P=\texttt{d}Q\texttt{d}$. Let $\pi(0)=\texttt{a}$ and $\pi(1)=P$. Define a morphism $\beta$ by $$\begin{array}{c|ccccc}
x & \texttt{a}&\texttt{d}&\texttt{b}&\texttt{c}&\texttt{e}\\\hline
\beta(x)&\texttt{010}&\texttt{0110}&\texttt{11}&\texttt{101101}&\texttt{1011101}
\end{array}$$ and put $\varphi=\pi\beta$, $\mu=\beta\pi$. The five $\beta$-images are prefix-free, as are the two $\pi$-images, so $\varphi$ is injective. Every $\varphi$-image contains $P$ and hence contains $\texttt{d}$, whose image also contains $\texttt{a}$. Thus $\varphi^2$ sends each letter to a word containing all five letters. The binary morphism $\mu$ is primitive and prolongable on $0$; if $v=\mu^\omega(0)$, then $u=\pi(v)=\varphi^\omega(\texttt{a})$ by $\varphi\pi=\pi\mu$.

#### The binary word is rich.

We apply Dolce–Pelantová’s criterion (Dolce and Pelantová 2022, Theorem 5): a primitive binary morphism conjugate to a $P_{\mathrm{ret}}$ morphism has rich fixed points if $\nu(01)w$ is rich, where $\nu$ is the rightmost conjugate and $w$ its marker. Here the rightmost conjugate is $$\nu(0)=\texttt{100},\qquad
 \nu(1)=\texttt{1001101110110110111011110111011011011101}.$$ Indeed $\texttt{10}\mu(x)=\nu(x)\texttt{10}$ for both letters, and the last letters of the two $\nu$-images differ. The marker is $w=\texttt{1001}$: each $\nu(x)w=\texttt{10}\mu(x)\texttt{01}$ is a palindrome, and its only occurrences of `1001` are at the two ends (the only `00` factors are there). The images are suffix-free, so $\nu$ is injective. These are the $P_{\mathrm{ret}}$ conditions.

For the finite richness check, the word $\nu(01)w$ is $$\texttt{10010011011101101101110111101110110110111011001}.$$ The following are the lengths of the longest palindromic suffixes of its 47 successive nonempty prefixes. In each prefix the listed suffix occurs exactly once: $$\begin{gathered}
 1,1,2,4,3,5,7,2,4,3,5,3,5,7,9,11,6,8,7,9,11,13,15,17,19,7,\\
 4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44.
\end{gathered}$$ To verify, at each end position scan the starting positions from left to right for the first substring equal to its reversal, then count its occurrences in that prefix. This certifies richness and the theorem of Dolce–Pelantová gives that $v$ is rich.

#### Transferring finite defect.

In $u$ the letter $\texttt{a}$ is exactly a one-letter token; all other letters belong to copies of $P$. Between two consecutive occurrences of $\texttt{d}$ either the intervening word is $Q$ (inside a copy of $P$), or it consists only of $\texttt{a}$’s, possibly none (between copies). Thus a factor containing at least two $\texttt{d}$’s identifies whether its first and last $\texttt{d}$ open or close copies of $P$. It also identifies the offsets of any partially visible endpoint tokens.

Take a prefix of $u$ and the shortest prefix of $v$ whose image contains it. Let $s$ be the longest palindromic suffix of that prefix of $v$. It is unique in the prefix, by richness. The length of $s$ tends to infinity as the prefix grows: for any length bound, every palindrome in that finite list which occurs in $v$ already occurs in a fixed initial segment. Uniform recurrence then ensures that $s$ contains at least three $1$’s for every sufficiently long prefix.

If the prefix of $u$ ends at a token boundary, take the palindromic suffix $\pi(s)$. Otherwise it ends inside a copy of $P$, and $s$ begins and ends with $1$. Delete the same number of letters from both ends of $\pi(s)$ so that its right end is the end of the given prefix. In either case the resulting palindrome contains at least two $\texttt{d}$’s. An occurrence elsewhere in the prefix has the same decoded tokens and endpoint offsets, by the delimiter rule. Restoring any partially visible endpoint tokens would give another occurrence of $s$ in the chosen prefix of $v$. Indeed, an occurrence ending in its last token at the prescribed offset would end at exactly the same position in $u$, not be an earlier occurrence. So this palindromic suffix is unique. It adds a new palindrome at every sufficiently long prefix, and the defect stops growing. Since extending a word cannot decrease its defect, this also bounds the defect of every finite factor. The language is closed under reversal, if required: by uniform recurrence every factor occurs in a sufficiently long palindrome, and hence so does its reversal.

#### Positive defect and aperiodicity.

The factor $Q$ has just seven distinct palindromes: the empty word, $\texttt{b},\texttt{c},\texttt{e},\texttt{ebe},
\texttt{cebec},\texttt{bcebecb}$. Its length is seven, so $D(u)\ge1$.

For aperiodicity, a periodic fixed point of an injective growing substitution must have pairwise distinct letters in its primitive period, as follows. Under any iterate, distinct phases of the period must map to distinct phases: otherwise the images of their two rotated period words have equal lengths and start at the same phase, so injectivity would make the rotations equal. But for an iterate whose letter-images have length at least the period, equal letters at distinct phases would give equal period-length words at their image phases, contradicting this phase injectivity. Now $\mu(1)$ contains $11$, so $u$ contains $\texttt{dd}$ and also other letters. Its primitive period cannot consist of distinct letters. Uniform recurrence excludes ultimate periodicity as well.

# AI Usage

An OpenAI research agent derived the injective expansion construction, searched exact binary templates for the literal substitution, and proved finite-defect transfer and aperiodicity. The only finite check used in the proof is the listed 47-letter richness certificate.

# AI Reviewers

A separate OpenAI research agent independently checked the original scope, recomputed the finite certificate, and verified the proof.





Dolce, Francesco, and Edita Pelantová. 2022. “On Morphisms Preserving Palindromic Richness.” *Fundamenta Informaticae* 185 (1): 1–25. <https://doi.org/10.3233/FI-222102>.





Fields Institute Workshop on Challenges in Combinatorics on Words. 2013. “Open Problems.” <https://www.fields.utoronto.ca/programs/scientific/12-13/words/OpenProblemList.pdf>.





Labbé, Sébastien, Edita Pelantová, and Štěpán Starosta. 2017. “On the Zero Defect Conjecture.” *European Journal of Combinatorics* 62: 132–46. <https://doi.org/10.1016/j.ejc.2016.12.006>.




