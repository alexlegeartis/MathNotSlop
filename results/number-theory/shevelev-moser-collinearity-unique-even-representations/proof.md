# Proof

Sources: Shevelev, [arXiv:0811.0290v1](https://arxiv.org/abs/0811.0290v1), Questions 3 and 4, pp.7 and 9; [v5](https://arxiv.org/abs/0811.0290v5), Questions 2 and 3, pp.11 and 13. The first is interpreted using the weighted decomposition explicitly used in Theorem 3 and v1 Eqs.16–17; the printed prose omission of coefficient 2 makes the displayed unweighted decompositions impossible for odd numbers.

Let \(m(u)=\sum_j\varepsilon_j4^j\) when \(u=\sum_j\varepsilon_j2^j\), and \(M=\{m(u):u\ge0\}\). Classical digit splitting gives the unique expression \(x=m(u)+2m(v)\) of each nonnegative integer (Raikov and Stöhr 1937, Moser 1962; see Schmitt 2005, §3.2.6, p.86). In the source \(s_k=1+2m(k-1)\), and the intended coordinates of odd \(n>1\) are \(n=s_k+2s_\ell\). In particular \(x=(n-3)/2=m(u)+2m(v)\), \(k=u+1,\ell=v+1\).

## The collinearity question
The map \(m\) is strictly increasing because each power of 4 dominates the sum of preceding powers. Thus the smaller odd integers at least 3 sharing the first coordinate number \(v\), and those sharing the second number \(u\). These are disjoint, and 1 is stipulated noncollinear. Hence \(\psi(1)=0\) and \(\psi(n)=(n-1)/2-u-v\) for odd \(n\ge3\).

Induction using \(m(2w)=4m(w),m(2w+1)=4m(w)+1\) gives \((w^2+2w)/3\le m(w)\), and expanding the square of the binary sum gives \(m(w)\le w^2\). For \(q=u+v\),
\[
2q^2/9\le(u^2+2v^2)/3\le x\le u^2+2v^2\le2q^2,
\]
the first inequality following from \((u-2v)^2\ge0\). Therefore \(\psi(n)\sim n/2\), and the scaled deficit \(q/\sqrt n\) has lower and upper limits at least \(1/2\) and at most \(3/2\), respectively. Choose \(u=0,v=2^j\) to reach \(1/2\); choose \(u=2^j-1,v=2^{j-1}-1\) to reach \(3/2\), since then \(x=4^j/2-1\) and \(q=3\cdot2^{j-1}-2\). All 18 displayed values agree.

## Even representation question
The union is \(T=(1+2M)\cup(1+4M)\). The printed duplicate 1 is not counted twice as a value: the source lists 4 as uniquely represented by \(1+3\). Use unordered numerical pairs, admitting equal summands. The affine map \(t\mapsto(t-1)/2\) identifies representations of \(2+2x\) with representations of \(x\) from \(M\cup2M\).

Write \(D\) for the nonnegative integers having digits 0,1,2 in base 4, and \(f(y)=0\) unless \(y\in D\); for \(y\in D\), \(f(y)=2^{\max(h(y)-1,0)}\), where \(h(y)\) counts its digits 1. There is exactly one cross pair from \(M,2M\), whose intersection is only \(\{0\}\). Addition within \(M\) has no base-four carries: a digit 0 or 2 forces the summand digits, and a digit 1 allows two choices. Thus there are \(2^{h(x)}\) ordered pairs, one diagonal pair when \(h(x)=0\), and interchange orbits of size two otherwise. Exactly \(f(x)\) unordered pairs occur within \(M\), and \(f(x/2)\) within \(2M\).

The cross pair belongs also to the first same-type collection iff \(x\in M\), and to the second iff \(x\in2M\). The two same-type collections intersect only at the pair \(\{0,0\}\), which is precisely the triple intersection too. Inclusion–exclusion gives
\[
R(x)=1+f(x)+f(x/2)-\mathbf1_M(x)-\mathbf1_M(x/2).
\]
The nonnegative difference \(f(y)-\mathbf1_M(y)\) is positive exactly on \(D\setminus(\{0\}\cup\{4^j:j\ge0\})\). The two contributions thus give the exact exception set \((D\cup2D)\setminus\{0,1\}\): every \(4^j\) for \(j\ge1\) lies in \(2(D\setminus M)\), and every \(2\cdot4^j\) lies in \(D\setminus M\).

The counts in \(0\le x<4^b\) of \(D\) and \(2D\) are \(3^b\) and \(2\cdot3^{b-1}\), by considering the padded digits of \(x\) or \(x/2\). The intersection counts the multiplication-by-2 carry paths on states 0 and 1 with initial/terminal state zero and output digits only 0,1,2. From carry 0 there are two paths to carry 0, one to carry 1; from carry 1 one path leads to each and the other digit is forbidden. Thus the intersection size is the upper-left entry of \(\begin{pmatrix}2&1\\1&1\end{pmatrix}^b\), which is \(F_{2b+1}\) since the matrix is the square of the Fibonacci matrix. Removing the intersection and the two unique values 0,1 leaves \((5/3)3^b-F_{2b+1}-2\). Since the Fibonacci exponential base is \((3+\sqrt5)/2<3\), monotone interpolation gives \(\Theta(X^{\log_4 3})\) even exceptions up to \(X\). The uniquely represented integers have density \(1/2\) (relative density one among evens). Every printed example agrees; the list is not exhaustive. The first 50 OEIS A145866 values also agree.
