# Original question

For odd $n=2m+1$, Das, Gan and Sudakov (Das, Gan, and Sudakov 2015, sec. 5) give a family of size $2\binom{2m}{m}$ whose comparable pairs form a matching. They ask whether it is also largest

> without a set that contains two other sets.

Only that orientation is forbidden, and the two contained members need not be incomparable.

# Four sections

Let $r=m-2$. Choose disjoint sets $H,D\subseteq[n]$ of sizes two and three, and set $E=[n]\setminus H$, of size $2r+3$. For each proper subset $A\subsetneq H$, take all members $A\cup C$ with $C\subseteq E$ and $|C|=r+2$. In the full $H$-section take $H\cup C$ in the two cases $$|C|=r,\quad C\cap D=\varnothing,
  \qquad\text{or}\qquad
  |C|=r+1,\quad C\cap D\ne\varnothing.$$

Among the proper sections, containment fixes the $E$-part and can only run from the empty $H$-section to a singleton $H$-section. Each such upper set has one lower member. There are no containments between a proper and the full section: the former has the larger $E$-part and the latter has the larger $H$-part. In the full section an upper set can contain a chosen D-disjoint $r$-subset only if its $E$-part meets $D$ in one element, whose deletion gives the unique lower member.

The proper sections give $3\binom{2r+3}{r+2}$ sets. The full section gives $$\binom{2r+3}{r+1}-\binom{2r}{r+1}+\binom{2r}{r}
 =\binom{2r+3}{r+2}+\frac1{r+1}\binom{2r}{r}.$$ Thus the total is $$4\binom{2r+3}{r+2}+\frac1{r+1}\binom{2r}{r}
 =2\binom{2m}{m}+\frac1{m-1}\binom{2m-4}{m-2}.$$ Out-of-range binomial coefficients are zero, so this includes $n=5$, where the family has 13 members instead of 12.

#### Related work.

The matching construction and the question are in (Das, Gan, and Sudakov 2015, sec. 5), which credits Katona and Tarján for the general one-sided upper bound. The family above contains pairs of supersets with a common lower member; it does not contradict the result forbidding both orientations. We do not determine the new maximum.

#### AI Usage.

OpenAI Dot explored fixed-coordinate rank sections and derived the four-section construction and binomial count. The proof does not depend on the search.

#### AI Reviewers.

A separate OpenAI agent independently checked the original scope, all cross-section containments and the exact size.





Das, Shagnik, Wenying Gan, and Benny Sudakov. 2015. “Sperner’s Theorem and a Problem of Erdős, Katona and Kleitman.” *Combinatorics, Probability and Computing* 24 (4): 585–608. <https://doi.org/10.1017/S0963548314000273>.




