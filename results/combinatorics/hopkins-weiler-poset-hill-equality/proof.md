# Original question

A permutation of a finite poset $P$ is a listing of all its elements, not necessarily a linear extension. A subsequence is an occurrence of $A=\{1\}\{1,2\}\{2\}$ when its middle element is above two incomparable elements. It is an occurrence of $B=\{1\}\{2\}\{1,2\}$ when its last element is above its first two, which are incomparable. Let $\operatorname{Av}_P(A)$ and $\operatorname{Av}_P(B)$ be the respective avoidance counts.

Conjecture 10 in the first version of Hopkins and Weiler (Hopkins and Weiler 2016, sec. 6, pp. 13–14 of v1) asks for $\operatorname{Av}_P(A)\le\operatorname{Av}_P(B)$, with strict inequality if and only if $P$ contains either of two induced subposets $R_1,R_2$. The final preprint states the inequality in Conjecture 7 and discusses the exact strictness criterion in the following remark. The weak inequality alone was posed again on MathOverflow (Hopkins 2015) and proved by Deng (Deng 2026).



**Theorem 1**. *The inequality is strict exactly when $P$ contains at least one of the following induced subposets:*

- *$R_1$: $a<d<y$ and $b<y$, with $b\mathbin{\|}a,d$;*

- *$R_2$: three lower elements $a,b,c$ and two upper elements $y,z$, with the only strict comparisons $a<y,\ b<y,\ b<z,\ c<z$.*

*Here $x\mathbin{\|}x'$ denotes incomparability.*



# The swap and its inverse

Call a listing admissible if its latest $A$-end is no later than its earliest $B$-end, taking $-\infty$ and $+\infty$ for absent patterns. Deng’s forward step on a listing $w$ with $B$ chooses the earliest $B$-end $k$ and then the smallest possible middle $j$ at that end. Let $u=w_i$, $x=w_j$, $y=w_k$ witness this occurrence, so $i<j<k$, $u\mathbin{\|}x$, and $u,x<y$. The step swaps $j,k$, creating $A$ at $(i,j,k)$. The potential $\sum_r r\lambda(w_r)$, with $\lambda$ an order-preserving linear-extension labelling, strictly decreases.

We include the inverse check. If $w$ is admissible, its image $w'$ has no $B$-end before $k$. An occurrence ending before $j$ is unchanged; one with new top $y$ at $j$ would give a smaller middle at the old end $k$; one with an unchanged top between $j$ and $k$ using the new low $y$ would have had the two incomparable lows $u,x$ below that top before the swap.

There is no $A$-end after $k$ in $w'$. For such a hypothetical occurrence, if its top is at $j$, move that top $y$ back to $k$ in $w$. If its top is at $k$, replace $x$ by the old $y>x$; its first low cannot be $y$ at $j$. If its first low is at $j$ and the top is unchanged, move that low $y$ to $k$ when the top is after $k$; when the top is between $j$ and $k$, it would have ended a $B$ in $w$ with lows $u,x$. If the first low is at $k$, move it back to $j$. With neither swapped position, the occurrence was already in $w$. All cases contradict the old conditions. Finally, an $A$ at end $k$ with a middle $h>j$ cannot have $y$ as its first low, since $y>x$. Thus in $w$ its two incomparable lows were already before its top at $h<k$, again impossible.

Consequently $w'$ is admissible, has latest $A$-end $k$, and has largest $A$-middle $j$ at that end. The reverse rule $r$ swaps precisely these two positions. Forward iteration from $A$-avoiders gives Deng’s injection into $B$-avoiders. In particular, if an admissible listing contains $A$ and its reverse is not admissible, its terminal $B$-avoider is not in the image. Indeed every forward step between admissible states is inverted by $r$, and all listings along that particular forward chain contain $A$, so an inverse chain cannot stop early at an $A$-avoider.

# Equality without the two subposets

Write $D(x)=\{v:v<x\}$. In an $R_1$-free poset, incomparable $x,x'$ below a common upper element $y$ have $D(x)=D(x')$: any $v<x$ not below $x'$ would be incomparable with $x'$ and give $R_1$. Distinct elements with the same lower set are incomparable. It follows that $D(y)$ is a sequence of totally ordered antichain layers, each layer made up of elements with the same lower set. Indeed elements in different layers must be comparable, and two such comparisons cannot point in opposite directions, since this would force a comparison within one layer by transitivity.

Assume that $P$ has neither obstruction. Take an admissible $w$ with $A$, choose its latest $A$-end $k$ and greatest middle $j$ there, and use notation $u=w_i$, $y=w_j$, $x=w_k$ for a witness with $u\mathbin{\|}x$ and $u,x<y$. The reverse step gives $v=r(w)$. It creates a $B$ with end $k$ and middle $j$. There are no earlier ends: before $j$ nothing changes; an end at $j$ with new top $x$ was already a $B$ at $j$ with $y$; an end at $h$ strictly between $j$ and $k$ must use the new low $x$, so the same top and lows were an $A$ in $w$ with middle $h>j$ and end $k$. A $B$ at $k$ with middle smaller than $j$ would have been a $B$ at $j$ in $w$. Hence the forward rule on $v$ returns $w$.

To show $v$ is admissible, suppose an $A$ in $v$ ends at $z$ after $k$. If it uses neither swapped position it already occurred in $w$. If its first low is the new $y$ at $k$, move that low back to $j$; if the top is the new $x$ at $j$, replace it by the old $y>x$. Both would give an $A$ in $w$ ending after $k$.

If its top is $y$ at $k$, let $h$ be its first low. The incomparable $h,z<y$ are in the same layer of $D(y)$, as are $u,x$. If the two layers coincide, then $(u,y,z)$ is a later $A$ in $w$. If the $h,z$ layer is below the $u,x$ layer, then $(h,x,z)$ is a later $A$ in $w$. If the $h,z$ layer is above, either $h$ is before $j$ in $w$, giving $(h,y,z)$, or $h$ is between $j$ and $k$, giving the $A$ occurrence $(u,h,x)$ in $w$ with middle larger than $j$ at end $k$.

The remaining case has first low $x$ at $j$ and an unchanged top $t$. If $t$ is after $k$, move $x$ back to $k$ in $w$. Otherwise $t$ is between $j$ and $k$. The common uppers $y,t$ for the incomparable pairs $u,x$ and $x,z$ imply $D(u)=D(x)=D(z)$, so $u,x,z$ are pairwise incomparable. If $u<t$, then $(u,t,x)$ contradicts the choice of $j$; if $z<y$, then $(u,y,z)$ contradicts the choice of $k$. If neither holds, the lower elements $u,x,z$ and upper elements $y,t$ induce $R_2$. Indeed $y,t$ cannot be comparable without forcing one of the two missing comparisons, and the reverse cross comparisons contradict the lower antichain. This is impossible.

Thus reverse iteration from any $B$-avoider stays admissible. It strictly increases the same bounded potential and must terminate at an $A$-avoider. The injection is onto.

# Strictness in the presence of a subposet

In the following constructions, append all elements not yet listed in any linear extension of their induced subposet. No $A$ with its top in this final suffix can end in the suffix, because a later element there cannot be below an earlier one.

Suppose first that $R_1$ occurs. Choose witnesses $a,d,b,y$ as in the theorem minimizing $\lambda(a)+\lambda(b)$ over all such copies. Then $b$ is minimal in $C=\{t<y:t\mathbin{\|}a\}$. If $c<b$ were in $C$ and $c\mathbin{\|}d$, replace $b$ by $c$. If $c<d$, use $c<b<y$ for the long branch and $a<y$ for the incomparable short branch. The remaining relation $d<c$ is impossible. Both replacements would lower the minimized sum.

List $a,y$, then a reverse linear extension of $C$ ending at $b$, then the final suffix. There is no $B$-end through $b$: $y$ has only one earlier low, and members of $C$ have none. The latest $A$-end is $b$ with top $y$, because $C$ includes all lows below $y$ incomparable with $a$. This listing is admissible. The reverse swap of $y,b$ creates $B=(a,b,y)$ ending at the old position of $b$ and $A=(b,y,d)$ ending later. Its reverse is not admissible, so the injection misses a $B$-avoider.

Suppose instead that $R_1$ is absent and $R_2$ occurs. Use $a,b,c,y,z$ as in the theorem. The common-upper observation gives $D(a)=D(b)=D(c)$. Let $C$ be the elements of this lower-set class below $y$; it contains $a,b$ but not $c$. List $a,y,z$, then $C\setminus\{a\}$ in any order ending at $b$, then the final suffix. The only possible top of an $A$ or $B$ in the prefix is $y$: $z$ has no earlier low, and $z$ cannot be below a member of the antichain $C$ since $b<z$. The latest $A$-end is $b$ with top $y$, and there is no $B$-end through $b$. Again the listing is admissible. Swapping $y,b$ creates $B=(a,b,y)$ ending at the old position of $b$ and $A=(b,z,c)$ ending later in the suffix. This reverse is not admissible, proving strictness.

# AI Usage

OpenAI Dot traced the original structural conjecture, checked the exact scope of Deng’s weak proof, developed the reverse admissibility criterion and the two missed-predecessor constructions, and drafted the argument. The theorem does not rely on computer enumeration.

# AI Reviewers

A separate OpenAI reviewer checked the historical statement, forward inversion, the lower-set layers, every reverse case, and the two strictness constructions.





Deng, William. 2026. “A Proof of the Poset Pattern Avoidance Conjecture.” Note dated 3 November, made public by Sam Hopkins. <https://www.samuelfhopkins.com/docs/poset_pattern_avoidance.pdf>.





Hopkins, Sam. 2015. “Pattern Avoidance in Poset Permutations.” MathOverflow question 212683, updated November 2026. <https://mathoverflow.net/questions/212683/pattern-avoidance-in-poset-permutations>.





Hopkins, Sam, and Morgan Weiler. 2016. “Pattern Avoidance in Poset Permutations.” *Order* 33 (2): 299–310. <https://doi.org/10.1007/s11083-015-9367-7>.




