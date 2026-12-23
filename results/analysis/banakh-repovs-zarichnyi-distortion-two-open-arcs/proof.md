# Question and related work

A metric space $(X,d)$ has property $\mathrm{GP}_1$ if, whenever three points lie in a closed ball of radius $r$, two of them are at distance at most $r$. We give the interval its Euclidean metric. For an embedding $f$, let $C=\operatorname{Lip}(f)\operatorname{Lip}(f^{-1})$. Banakh, Repovš and Zarichnyi proved that an interval embedded by a similarity in a locally connected $\mathrm{GP}_1$ space is open (Banakh, Repovš, and Zarichnyi 2010, Corollary 1.8). They asked (Banakh, Repovš, and Zarichnyi 2010, Problem 1.9, p. 645):

> *Can the equality $\operatorname{Dist}(f)=1$ in Corollary 1.8 be replaced by the inequality $\operatorname{Dist}(f)<2$?*

Their Theorem 1.10 proves this under Nagata’s stronger property $\mathrm{NP}_1$. Their Example 1.11 gives a locally connected $\mathrm{NP}_1$ triode whose horizontal interval is not open at the branch point and has distortion exactly two. For a similarity their Lemma 2.1 determines the full interval of nearest parameters nearby. We need only a bound on its span, obtained by comparing two translations.

# Nearest parameters and openness



**Theorem 1**. *If $X$ is a locally connected $\mathrm{GP}_1$ metric space and $f:(0,1)\to X$ has distortion $C<2$, then $f$ is an open embedding.*



Rescale $d$ so that $$|s-t|/C\le d(f(s),f(t))\le |s-t|.$$ Fix $0<a<b<1$. Set $I=f([a,b])$, $D(x)=d(x,I)$, and $$U=\{x:d(x,\{f(a),f(b)\})>2D(x)\}.$$ The open set $U$ contains $f((a,b))$ but neither endpoint. For $x\in U\setminus I$, write $D=D(x)>0$ and let $K=\{t\in[a,b]:d(x,f(t))=D\}$; compactness gives a nonempty compact $K$.



**Lemma 1**. *$\max K-\min K\ge2D$. In particular two nearest points on $I$ are at distance at least $2D/C>D$.*





*Proof.* Every $t\in K$ has parameter distance greater than $D$ from both endpoints: for example $t-a\ge d(f(t),f(a))\ge d(x,f(a))-D>D$. For every $CD/2<s<D$, put $x,f(t-s),f(t+s)$ in the closed ball about $f(t)$ of radius $D$. The two arc points have mutual distance at least $2s/C>D$. The $\mathrm{GP}_1$ condition therefore forces at least one of $t-s,t+s$ to lie in $K$.

Suppose the span $w=M-m$ of $K$ is less than $2D$, where $m=\min K$, $M=\max K$. For every $\max\{CD/2,w/2\}<s<D$, the midpoint $(m+M)/2$ cannot belong to $K$: neither of its two translates lies in $[m,M]$. This already excludes $w=0$. Let $L,H$ be the lower and upper halves of $K$, cut at that fixed midpoint. If $t\in L$, its negative translate lies outside $[m,M]$, so $t+s\in H$. If $t\in H$, the same argument gives $t-s\in L$. Consequently $H=L+s$. The fixed nonempty compact sets $L,H$ cannot satisfy $\min H=\min L+s$ for two distinct choices of $s$ in this open interval. ◻





*Proof of the theorem.* Suppose $x\in U\setminus I$, $D(y)>D(x)$ and $d(x,y)\le D(x)$. The ball about $x$ of radius $D(x)$ contains $y$ and the two nearest arc points supplied by the lemma. These three points have pairwise distances strictly greater than $D(x)$, a contradiction. Hence $D$ is locally constant on $U\setminus I$: if $y\in U$ and $d(x,y)<D(x)/3$, then $D(y)>2D(x)/3$ by the triangle inequality, and the same argument may be applied in either order.

For every $p\in f((a,b))$, take a connected open neighborhood $V$ of $p$ in $U$. Every positive level of $D$ in $V$ is both open, by local constancy, and closed, by continuity. Since $D(p)=0$, no such level is nonempty. Thus $V\subset I$, and the endpoints are excluded from $U$, so $V\subset f((a,b))$. Such intervals form a base, proving openness. ◻



# AI Usage

OpenAI Dot developed the two-translation argument and wrote the proof, and compared its hypotheses and endpoint with the original article.

# AI Reviewers

An independent OpenAI Dot review checked the source question, the midpoint split for all admissible steps, local constancy in both directions, and the connected-neighborhood conclusion. No formal verification is claimed.





Banakh, Taras, Dušan Repovš, and Ihor Zarichnyi. 2010. “On Metric Spaces with the Properties of de Groot and Nagata in Dimension One.” *Topology and Its Applications* 157: 643–50. <https://doi.org/10.1016/j.topol.2009.11.005>.




