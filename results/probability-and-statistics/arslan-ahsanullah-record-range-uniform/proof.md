# The question

Count the first observation as a record. Each subsequent record is either below all previous observations or above all of them. The *record range* $W_n$ is the largest minus the smallest value observed by the time of the $n$th such record. Arslan, Ahsanullah and Bayramoglu (Arslan, Ahsanullah, and (Bairamov) 2005, Remark 2.1, p. 720) ask:

> *It is an open problem to characterize the uniform distribution by the distributional properties of $W_n^r$ for $n>2$.*

Their Theorem 2.2 uses a comparison law formed from the unknown parent, not a uniform reference. We retain that feature.



**Theorem 1**. *Fix $n\ge2$. Suppose $F$ is a nonatomic law symmetric around $1/2$. Let $H$ be the $(n-1)$st upper record from an iid sequence whose terms are distributed as the minimum of two independent draws from $F$. Then $W_n$ and $H$ have the same law if and only if $F$ is uniform on $[0,1]$.*



# The split at the two record endpoints

Let $U<V$ be the lower and upper endpoints at the $n$th record of an iid uniform sequence. Their joint density on $0<u<v<1$ is $h_n(v-u)$, with $$h_n(d)=A_n[-\log(1-d)]^{n-2},\qquad A_n=\frac{2^{n-1}}{(n-2)!}.$$ This standard formula (Arnold, Balakrishnan, and Nagaraja 1998, 275) follows from $h_2=2$ and $h_{n+1}(d)=2\int_0^d h_n(s)/(1-s)\,ds$: after a record interval of length $s$, the next record is uniform on its complement. Hence $D=V-U$ has density $(1-d)h_n(d)$. This is precisely the $(n-1)$st upper-record density for the minimum of two independent uniforms (Arslan, Ahsanullah, and (Bairamov) 2005, 719), proving sufficiency.

For an arbitrary nonatomic law write $Q$ for its increasing quantile function. Applying $Q$ to the underlying uniform sequence preserves all ranks almost surely, so $$W_n\stackrel d=Q(V)-Q(U),\qquad H\stackrel d=Q(D).$$ Assume the two laws coincide. Since $D$ has positive density throughout $(0,1)$, nonnegativity of $W_n$ forces $F$ to be supported on $[0,\infty)$. Symmetry gives support in $[0,1]$. At any interior continuity point of $Q$, two nearby quantiles differ arbitrarily little. Their endpoint pair has positive probability in every open subtriangle, so $\inf\operatorname{supp} W_n=0$. Consequently the essential endpoints of $F$ are $0$ and $1$, and $0<F(t)<1$ for $0<t<1$.

Write $S=1-V$ and $R=U+S=1-D$. The pair $(U,S)$ has strictly positive density on $u,s>0$, $u+s<1$. Symmetry gives $Q(1-v)=1-Q(v)$ almost everywhere, sufficient even if $Q$ jumps across support gaps. Therefore the assumed equality reads $$Q(U)+Q(S)\ \stackrel d=\ Q(R).
 \label{split}$$

# Small ranges and endpoint concentration

The record comparison gives $$\mathbb P(W_n\le w)=\mathbb P(D\le F(w))
 \sim \frac{A_n}{n-1}F(w)^{n-1}
 \quad(w\downarrow0).$$ We show that this forces $\liminf_{w\downarrow0}F(w)/w>1$ unless $F$ is uniform. Of the $n!$ rankings of the first $n$ observations, $2^{n-1}$ make every observation a record: reconstruct the ranks backwards by removing a maximum or a minimum. This event is independent of the order statistics. On it $W_n$ is their ordinary sample range, hence $$\mathbb P(W_n\le w)\ge \frac{2^{n-1}}{n!}\,n
 \int [F(x+w)-F(x)]^{n-1}\,dF(x).$$ The factor $n$ accounts for the choice of the minimum. If $F$ has density $f$, divide by $A_n w^{n-1}/(n-1)$ and apply Fatou’s lemma and differentiation of $F$. This gives $$\liminf_{w\downarrow0}(F(w)/w)^{n-1}\ \ge\ \int_0^1 f(x)^n\,dx.$$ The right side exceeds one unless $f=1$ almost everywhere, by strict Jensen, including the case of an infinite integral.

If the law has a nonzero singular part, some compact null set has mass $\delta>0$. Cover it by $k$ intervals with total length at most $\eta$. At most $\eta/w+2k+2$ grid cells of length $w$ meet these intervals. The probability that all $n$ samples lie in one such cell is at least $\delta^n/(\eta/w+2k+2)^{n-1}$. On this event the ordinary range is at most $w$. Use the same independent ranking event, let $w\downarrow0$, then $\eta\downarrow0$: the resulting $\liminf F(w)/w$ is infinite.

# Why the split cannot have the proposed law

Suppose $F$ is not uniform, and choose $1<c<\liminf_{w\downarrow0}F(w)/w$. Since $F(1)=1$ there is $t<1$ with $F(t)/t<c$. Let $t_*$ minimize $F(x)/x$ on $(0,t]$; continuity and the endpoint bound ensure attainment. Write $m=F(t_*)/t_*>0$ and $r=mt_*<1$. Then $F(x)\ge mx$ for $0<x\le t_*$, so $Q(u)\le u/m$ on $(0,r)$.

There is strict slack on an interval: choose small $x<t_*$ with $F(x)>mx$ and a closed nondegenerate interval $I\subset(mx,F(x))\cap(0,r)$. For some $\gamma>0$ one has $Q(u)\le x\le u/m-\gamma$ throughout $I$. If $u+s\le r$, then $Q(u)+Q(s)\le r/m=t_*$. But the same inequality also holds for $u\in I$ and $s=r-u+h$ whenever $$0<h<\tfrac12\min\{m\gamma,\inf I,1-r\}.$$ Indeed $s<r$ and the slack absorbs $h/m$. This extra strip has positive area, lies in $r<u+s<1$, and has positive split probability. Consequently $$\mathbb P(Q(U)+Q(S)\le t_*)>\mathbb P(R\le r)=\mathbb P(Q(R)\le t_*),$$ contradicting <a href="#split" data-reference-type="eqref" data-reference="split">[split]</a>.

# Related Work and Scope

The endpoint law and the uniform comparison record law are classical (Arnold, Balakrishnan, and Nagaraja 1998; Arslan, Ahsanullah, and (Bairamov) 2005). The original authors proved the $n=2$ characterization for absolutely continuous symmetric laws. The theorem above uses just *one* higher record order, does not assume a continuous positive density, and even excludes singular nonatomic laws. We do not assert the characterization without symmetry or for parent laws with atoms.

# AI Usage

OpenAI Dot developed the small-range and split argument, derived the singular-measure extension, checked the historical statement and wrote the note.

# AI Reviewers

A separate OpenAI Dot review checked the two record transforms, the small-range bounds for both absolutely continuous and singular laws, and the strict split at a running minimum. No human review or machine formalization is claimed.





Arnold, Barry C., N. Balakrishnan, and H. N. Nagaraja. 1998. *Records*. New York: Wiley.





Arslan, G., M. Ahsanullah, and I. G. Bayramoglu (Bairamov). 2005. “On Characteristic Properties of the Uniform Distribution.” *Sankhyā: The Indian Journal of Statistics* 67 (4): 715–21. <https://dm.ieu.edu.tr/Ism/sankhya.pdf>.




