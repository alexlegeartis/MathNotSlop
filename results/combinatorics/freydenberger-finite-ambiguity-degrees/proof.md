# Original question

A pattern is a word in terminal letters and variables. A nonerasing substitution fixes the terminal letters and replaces each variable by a nonempty terminal word. The degree of ambiguity is the largest number of substitutions giving the same output, or infinity if those numbers are unbounded. Only variables occurring in the pattern are counted. Freydenberger asked (Crochemore et al. 2014, Question 6, §3.7.1, p. 37):

> Are there patterns with degree of ambiguity $k$ such that $k$ is not of the form $k=2^m3^n$ ($m,n\geq0$)?

# Two published patterns

Over $\{a,b,c\}$ let $$\begin{aligned}
 u&=a^4 b a^8 b a^4,\\
 v&=b a^7 \mathtt{bcacaabcab},\\
 w&=\mathtt{caabcbcabcabcbcabc},\qquad D=uvw,
\end{aligned}$$ and use the Mateescu–Salomaa patterns $$\alpha(X,Y)=XuvXvwuYuvwY,\qquad
 \beta(Q,R)=QabQbcaRabcR .$$ Each has at most two preimages at every target (Mateescu and Salomaa 1994, Lemma 9, Corollary 10 and Lemma 11). We use two features of Claim A1 in their proof of Lemma 9. For different preimages of $\alpha$ with first entries $x_-,x_+$ in increasing order of length, $x_+=x_-Dh$ for a possibly empty word $h$. In particular the added part starts with $a$. For $\beta$, the same claim applied with $(u,v,w)=(a,b,c)$ says the first entries of both preimages start with $c$, so every output with two preimages starts with $c$. The first-entry lengths cannot tie in two distinct preimages, since the output then fixes both entries.

We combine pattern outputs with the injective word map $$\Gamma(U,V)=UaVUbV$$ from (Mateescu and Salomaa 1994, Theorem 5). Indeed, the output splits into equal-length halves $UaV$ and $UbV$. If two possible first arguments have different lengths, cancellation forces the nonempty suffix of the longer beyond the shorter to start with both $a$ and $b$. Equal lengths give the same pair. By iteration there is an injective pattern map $\Gamma_j$ on $j$ words: $\Gamma_1$ is the identity and $\Gamma_{j+1}(U_0,\ldots,U_j)=\Gamma(U_0,\Gamma_j(U_1,\ldots,U_j))$.

# Replication with one shared selector

For $r\geq1$ take distinct pairs of leaf variables $(Q_i,R_i)$ and one shared pair $(X,Y)$. The pattern is $$P_r=\Gamma_{r+1}\bigl(\alpha(X,Y),X\beta(Q_1,R_1),\ldots,X\beta(Q_r,R_r)\bigr).$$ Here the notation means literal substitution of the displayed arguments into the pattern $\Gamma_{r+1}$. In particular all leaves use the same $X$.

For a fixed target, injectivity determines all component outputs $(A,B_1,\ldots,B_r)$. If only one choice of $(X,Y)$ is feasible, the $\beta$ bound gives at most $2^r$ preimages. Otherwise write the two possible first entries $x_-$ and $x_+=x_-Dh$. The longer branch again contributes at most $2^r$. Each $B_i$ starts with $x_+$, so on the shorter branch its residual target for $\beta$ starts with the first letter of $Dh$, namely $a$. That branch therefore has at most one preimage in every leaf, giving a global upper bound $2^r+1$.

For equality, use the data from (Mateescu and Salomaa 1994, Lemma 11, Claim C2): $$\begin{aligned}
(x_-,y_-)&=(wu,uvwvw),\\
(x_+,y_+)&=(wuuvw,vw),\\
T&=\beta(\mathtt{ca},\mathtt{abcbc})\\
 &=\beta(\mathtt{caabc},\mathtt{bc})\\
 &=\mathtt{caabcabcaabcbcabcabcbc}.
\end{aligned}$$ The two $\alpha$ outputs agree, since applying the morphism $(a,b,c)\mapsto(u,v,w)$ sends the displayed equality for $\beta$ to their equality. Also $$\beta(a^4 b a^7,T)=DT.$$ To check the last identity, split the left side into successive blocks of lengths $18,18,18,22$; the blocks are $u,v,w,T$. All substitutions are nonempty. Now choose $A$ to be the common $\alpha$ output and every $B_i=x_+T$. With $X=x_+$ the leaves independently have the two displayed choices for $T$. With $X=x_-$ they all use $(a^4ba^7,T)$. This gives exactly $2^r+1$ preimages.

# Related work and scope

Mateescu and Salomaa (Mateescu and Salomaa 1994) supplied the two component patterns, the injective word map and the degree-three construction, which is the case $r=1$ above. Their multiplication construction gives $2^m3^n$. Here the extra values come from using one common selector, rather than multiplying the degree of the entire pattern. The case $r=2$ answers the 2014 question; the stronger 1994 conjecture asking for *every* positive integer degree is not settled.

# AI Usage

OpenAI Dot selected and screened the question, identified the shared-selector replication, and checked the nonempty word witnesses by exact string evaluation. The proof uses the published two-preimage lemma and does not rely on a search.

# AI Reviewers

A separate OpenAI research agent checked the source scope, wrapper injectivity and conditional preimage counts, and independently replayed the terminal identities.





Crochemore, Maxime, James D. Currie, Gregory Kucherov, and Dirk Nowotka. 2014. “Combinatorics and Algorithmics of Strings (Dagstuhl Seminar 14111).” *Dagstuhl Reports* 4 (3): 28–46. <https://doi.org/10.4230/DagRep.4.3.28>.





Mateescu, Alexandru, and Arto Salomaa. 1994. “Finite Degrees of Ambiguity in Pattern Languages.” *RAIRO. Informatique Théorique Et Applications* 28 (3–4): 233–53. <https://www.numdam.org/item/ITA_1994__28_3-4_233_0/>.




