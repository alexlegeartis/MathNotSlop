#### Original question.

Problem 7.4 of Rampersad’s 2004 thesis (Rampersad 2004, 56) asks for the lexicographically greatest strictly increasing $a:\mathbb N_0\to\mathbb N_0$ satisfying $a(a(n))=dn$ for all $n\ge0$, his Equation (6.1). Allouche, Rampersad and Shallit obtained the lexicographically *least* root and automatic first differences (Allouche, Rampersad, and Shallit 2005); the extremum in the other direction is at issue here.



**Theorem 1**. *For $d=1$ the only root is the identity; for $d=2$ there is no strictly increasing root on all of $\mathbb N_0$. For $d\ge3$, put $b=\lfloor(d+1)/2\rfloor$ and define $$W=(d-2b+2,1^{\,b-2}),\qquad
\sigma(\ell)=(d-\ell+1,1^{\,\ell-1})\quad(1\le\ell\le d).$$ Here $1^m$ denotes $m$ consecutive ones, and $\sigma$ acts on words letter by letter. The difference word $(a(n+1)-a(n))_{n\ge0}$ of the lexicographically greatest root is $$b\,W\,\sigma(W)\,\sigma^2(W)\,\cdots.$$*





*Proof.* Every such root has $a(0)=0$, and if $d>1$ then $a(n)>n$ for positive $n$; otherwise monotonicity would give $a(a(n))\le n$. If $a(1)=b$, then $a(b)=d$, so strict increase gives $2\le b\le\lfloor(d+1)/2\rfloor$. This proves the $d=2$ assertion. For $d=1$ either strict inequality $a(n)>n$ or $a(n)<n$ would persist upon applying $a$, so $a(n)=n$.

Choose any feasible $b$. On the integer interval $[1,b]$, the values of $a$ may have any positive difference vector with $b-1$ entries summing to $d-b$. For each already specified successive pair $a(n),a(n+1)$ of difference $\ell$, force $$a(a(n))=dn,\qquad a(a(n+1))=d(n+1).$$ The $\ell$ differences on the target interval $[a(n),a(n+1)]$ can be any composition of $d$ into $\ell$ positive parts. These blocks tile the next interval $[b,d]$ and agree on endpoints. Initially $\ell\le d-b<d$, and each new difference is at most $d$, so this extension can be repeated without obstruction: the successive domain intervals are $$[1,b],\ [b,d],\ [d,bd],\ [bd,d^2],\ \ldots .$$ They exhaust the positive integers. The construction imposes the iterate equation on every interval as soon as the next is filled. Conversely every root must arise from such choices.

Consequently any feasible choice extends to a full root. To maximize lexicographically, take the largest $b$, then in each fixed-sum difference block put all the excess beyond ones in its first entry. The first different value is decided by the first different difference. The greedy initial block is $W$ and each subsequent greedy block substitution is exactly $\sigma$. ◻



#### Digit computation.

The square substitution is $$\tau(\ell)=\sigma^2(\ell)=(\ell,1^{\,d-\ell},d^{\,\ell-1}),$$ of constant length $d$. Write $g_0,\dots,g_{d-1}$ for the word $bW\sigma(W)$. For positive input $n$ in base $d$, let $c$ be its leading digit. Start with state $e=g_c$ and value $v=\sum_{j<c}g_j$. For each following digit $r$, replace $$(v,e)\ \longmapsto\
\left(dv+\sum_{j<r}\tau(e)_j,\ \tau(e)_r\right),
\quad\text{with zero-based letter indices.}$$ The output is $a(n)$. Indeed applying $\tau$ to the difference word between two successive powers of $d$ gives the difference word on the scaled interval, and $a(dm)=d a(m)$ follows by computing $a(a(a(m)))$ in two ways. This yields the stated update by summing the differences after $dm$. In particular the differences are $d$-automatic. For $d=4$, the values start $0,2,4,7,8,10,11,12,16,19,20,24$.

#### Scope.

The $d=2$ obstruction and the $d=3$ uniqueness are already recorded in the thesis. The result here determines the greatest root in the nonunique regime $d\ge4$. It does not claim a result on the separate third-iterate problem.

# AI Usage

OpenAI Dot derived a composition parametrization of the gaps, proved that every locally admissible choice extends, and converted the lexicographic maximizer to a digit algorithm.

# AI Reviewers

A separate OpenAI Dot review checked the exact original question, the maximal initial value, the absence of an extension obstruction, and the digit algorithm.





Allouche, Jean-Paul, Narad Rampersad, and Jeffrey Shallit. 2005. “On Integer Sequences Whose First Iterates Are Linear.” *Aequationes Mathematicae* 69: 114–27. <https://doi.org/10.1007/s00010-004-2750-x>.





Rampersad, Narad. 2004. “Infinite Sequences and Pattern Avoidance.” Master’s thesis, University of Waterloo. <https://uwspace.uwaterloo.ca/bitstreams/aa2248fe-3edc-48d2-8a8d-8e10b8074732/download>.




