# Corrected continued-fraction expansions in Burger–Kollett's Conjecture 4 (1996)

## Exact historical source and scope

Edward B. Burger and Christopher S. Kollett, *On the Structure of Quadratic Irrationals Associated with Generalized Fibonacci and Lucas Numbers*, Fibonacci Quarterly **34**, no. 3 (June–July 1996), 200–212, DOI [10.1080/00150517.1996.12429064](https://doi.org/10.1080/00150517.1996.12429064). The printed article dates to 1996 (submitted July 1994); the publisher's online digitization in 2024 is not its original publication. See [Conjecture 4, pp. 202–203](https://www.fq.math.ca/Scanned/34-3/burger.pdf#page=3).

In the notation of this note, for a positive integer a, let U_0=0, U_1=1, V_0=2, V_1=a, with both sequences satisfying T_{j+2}=aT_{j+1}+T_j. Set φ=(a+√(a²+4))/2. Burger–Kollett write these as script F, script L and φ_a. Their Theorem 3 establishes the classical a=1, m=3 case for all n≥4. Immediately afterwards, Conjecture 4 says “Suppose m ≥ 3 is an odd integer and n ≥ 4.” It specifies all three continued-fraction words reproduced below.

There is an apparent index omission in the preceding definitions of the four sums. As printed, they are sums of U_{2k+1} and V_{2k} (signed or unsigned), with no n. The conjecture's own m=3 specialization, compared with Theorem 3 on the same page, instead requires U_{2n+1} and V_{2n}. The literal printed equation is already false, e.g. a=1,m=3,n=4: the printed signed sum would make the first partial quotient U_3−1=1 instead of U_9−1=33. We explicitly correct the sums by supplying the missing n indices, then prove the full substantive continuation of Theorem 3 for all a,n,m, including all three cases and primitive periods. This correction is justified by comparison with Theorem 3.

Define H=(m−1)/2 and the corrected sums:
$$
F=\sum_{k=1}^{H}U_{2kn+1},\quad F_1=\sum_{k=1}^{H}(-1)^k U_{2kn+1},
\quad L=\sum_{k=1}^{H}V_{2kn},\quad L_1=\sum_{k=1}^{H}(-1)^k V_{2kn}.
$$
For words, juxtaposition means concatenation, a superscript indicates repetition, and a superscript rev means reverse order. Define for even n
$$
\mathcal U=(1,a^2+1,1,(a^2,1)^{(n-4)/2},a^2-1,1),
\quad
\mathcal V=((a^2,1)^{(n-2)/2},a^2+2).
$$
For odd n define \(\mathcal W_n=((a^2,1)^{(n-5)/2})\); this is the empty word for n=5.

## Theorem

Let x=(U_{mn}/V_n)φ. The following three expressions give its continued fraction; the overlined words are the primitive (shortest) periods after the stated zero normalization.

If n is odd, then
$$
x=[F;\overline{1,a^2+1,1,\mathcal W_n,a^2+1,a^2L+a^2-1,\mathcal W_{n+2}^{\mathrm{rev}},1,a^2+2,L}].
$$
If n is even and m≡1 (mod 4), then
$$
x=[F_1;\overline{\mathcal U,L_1,\mathcal V,L_1}].
$$
If n is even and m≡3 (mod 4), then
$$
x=[-F_1-1;\overline{\mathcal V^{\mathrm{rev}},-L_1-2,\mathcal U^{\mathrm{rev}},-L_1-2}].
$$
The arrows on the source's odd-n W and reversed even-n words have been respected. When a=1, the zero a²−1 in \(\mathcal U\) is interpreted as a formal continued-fraction entry and normalized by merging its immediate positive neighbors. There are no other zeros. The overlines above are valid ordinary CF periods once this normalization is made.

## Proof

Write \(s=(-1)^n\), \(\epsilon=(-s)^H\), \(u=U_n\), \(v=U_{n-1}\), \(D=V_n=au+2v\), and \(r=U_{mn}/D\). Let
$$
J=\sum_{k=1}^H(-s)^{H-k}U_{2kn},\quad
A_0=\sum_{k=1}^H(-s)^{H-k}U_{2kn+1},\quad
b_0=\sum_{k=1}^H(-s)^{H-k}V_{2kn}.
$$
Set \(A=A_0-(1-\epsilon)/2\) and \(b=b_0-(1-\epsilon)\). Thus if n is odd, (A,b)=(F,L); if n is even and m≡1 mod 4, (A,b)=(F_1,L_1); and if n is even and m≡3 mod 4, (A,b)=(−F_1−1,−L_1−2).

### Step 1: reduce the parameters m and n

The standard addition identities
$$
U_{j+n}=V_n U_j-s U_{j-n},\qquad V_{j+n}=V_n V_j-s V_{j-n}
$$
follow directly from the roots φ and ψ=(a−√(a²+4))/2, whose product is −1. Iterate with j=(m−1)n, then (m−3)n, and so on. The terminal term is index n. This gives
$$
r=J+\epsilon u/D,\qquad V_{mn}/D=b_0+\epsilon=b+1.
$$
Since \(2U_{j+1}-V_j=aU_j\) for each j≥1, we also have \(2A-b=aJ\), hence
$$
2A-b+\epsilon a u/D=ar. \tag{1}
$$
Finally the standard norm identity \(V_j^2-(a^2+4)U_j^2=4(-1)^j\), also immediate from the two roots, gives because m is odd
$$
(b+1)^2-4s/D^2=(a^2+4)r^2. \tag{2}
$$

The quantity b is positive and exceeds a²+2. Indeed the V_j are strictly increasing for j≥1. If all weights in b_0 are +1, b≥V_{2n}. If the weights alternate and H is odd, b≥V_{2n}−2; if they alternate and H is even, b≥V_{4n}−V_{2n}≥V_{2n}−2 using \(V_{4n}=V_{2n}^2-2\). The latter lower bound exceeds a²+2 as \(V_{2n}\ge V_4=a^4+4a^2+2\) for n≥4 and a≥1.

### Step 2: compute the continued-fraction matrix

For any partial quotient t let \(M(t)=\begin{pmatrix}t&1\\1&0\end{pmatrix}\); for a word let M(word) be the ordered matrix product, with the identity for an empty word. This standard CF device is used in the original article's Section 2 and Theorem 3, which we explicitly credit. The reverse word gives the transpose because each individual M(t) is symmetric.

Let \(R=M(a^2)M(1)\). It is conjugate by diag(a,1) to \(M(a)^2\); hence for k≥0,
$$
R^k=\begin{pmatrix}U_{2k+1}&aU_{2k}\\ U_{2k}/a&U_{2k-1}\end{pmatrix}.
$$
For k=0 interpret U_{−1}=1 by the recurrence. Equivalently handle k=0 separately as the identity. Multiplying the fixed short blocks and this power gives the following identities, displayed explicitly to make the algebra reproducible.

For even n put \(E=M(\mathcal U)\), \(G=M(\mathcal V)\); their matrices are
$$
E=\begin{pmatrix}
D&(a^2u+3av-2u)/a\\
au+v&(a^2u+av-u)/a
\end{pmatrix},\qquad
G=\begin{pmatrix}
D&v\\(2u-av)/a&(u-av)/a
\end{pmatrix}.
$$
For example these follow by writing \(R^{(n-4)/2}=R^{n/2}R^{-2}\) in the U word and \(R^{(n-2)/2}=R^{n/2}R^{-1}\) in the V word. The powers with negative exponent are legitimate invertible matrices in these algebraic reductions.

For odd n let
$$
E'=M(1)M(a^2+1)M(1)M(\mathcal W_n)M(a^2+1),\qquad
G'=M(\mathcal W_{n+2}^{\mathrm{rev}})M(1)M(a^2+2).
$$
Use \(R^{(n-1)/2}=\begin{pmatrix}u&av\\ v/a&u-av\end{pmatrix}\), so the powers in W_n and W_{n+2} are this matrix times R^{-2} and R^{-1}, respectively, and reverse means transpose. This yields
$$
E'=\begin{pmatrix}D/a&(a^2v-au+2v)/a\\(au+v)/a&v/a\end{pmatrix},
\qquad G'=\begin{pmatrix}D/a&v/a\\2u-av&u-av\end{pmatrix}.
$$

Now let \(P=\begin{pmatrix}p&q\\h&t\end{pmatrix}\) be the product matrix of the prescribed period word in the theorem. In the three cases it is respectively
$$
P=E'M(a^2b+a^2-1)G'M(b),\qquad
P=EM(b)GM(b),\qquad P=G^{\mathsf T}M(b)E^{\mathsf T}M(b).
$$
Direct multiplication of these displayed two-by-two matrices gives the following simple coefficients:
$$
q=(b+1)D^2,\qquad p-t=(b+1)D(bD-\epsilon au), \tag{3}
$$
and
$$
h=(b+1)\begin{cases}
bD(au+v)+u^2 & \epsilon=1,\\
bDv+u^2 & \epsilon=-1.
\end{cases} \tag{4}
$$
These are homogeneous algebraic identities in a,u,v,b (with D=au+2v); explicit substitution verifies each. For clarity, (3) and (4) imply
$$
\frac{(p-t)^2+4qh}{q^2}
=b^2+2b+(a^2+4)u^2/D^2
=(b+1)^2-4s/D^2, \tag{5}
$$
where the final equality uses the norm identity at n. The formula is the same in both signs because the cross term from the square combines with the b term of (4), using D=au+2v.

### Step 3: identify the value of the continued fraction

All prescribed period entries are positive except for one zero in U when a=1. In that case the elementary matrix identity \(M(c)M(0)M(d)=M(c+d)\) removes the zero with its two positive neighbors, preserving P. The normalization is entirely within the U block, including its reversal. Thus the usual positive continued fraction with normalized periodic word converges. If \(z=[0;\overline{\mathrm{word}}]\), its reciprocal is the positive fixed point of the Möbius map represented by P. Equivalently \(qz^2+(p-t)z-h=0\). Since q,h>0, the positive solution is
$$
z=\frac{-(p-t)/q+\sqrt{((p-t)^2+4qh)/q^2}}2.
$$
Using (3), (5), and then (1), (2), we get
$$
A+z=\frac{2A-b+\epsilon au/D+\sqrt{(b+1)^2-4s/D^2}}2
=\frac{ar+\sqrt{a^2+4}\,r}2=r\varphi.
$$
Here r>0 and the positive square roots have been used. This proves all three value identities; A is indeed the ordinary integer partial quotient because the normalized z lies in (0,1).

### Step 4: primitive periods

For even n and a≥2, the largest entries in the period are precisely two occurrences of b, because b>a²+2. If the word were a proper repetition, the repetition multiplicity could only be two; the two cyclic distances between occurrences of b would then be equal. But the intervening U and V have unequal lengths n+1 and n−1. For a=1, after the one zero in U is merged with its two neighbors, U contains no 3 whereas V contains a 3. Thus again the two intervening blocks cannot be identical, even though their lengths are now equal. Reversal does not change this argument.

For odd n and a≥2 the largest entry is the unique \(a^2b+a^2-1>b\); no proper repetition can have a unique largest entry. For odd n and a=1, this entry equals b and there are exactly two largest entries; one intervening block has no 3, and the other contains the entry a²+2=3. Again the two blocks differ. This establishes minimality in every case, not just equality of a nonprimitive displayed repeat.


## Related work

Long and Jordan, [A Limited Arithmetic on Simple Continued Fractions—II](https://www.fq.math.ca/Scanned/8-2/long.pdf), *The Fibonacci Quarterly* 8 (1970), 135–157, [DOI:10.1080/00150517.1970.12431099](https://doi.org/10.1080/00150517.1970.12431099), initiated the study of continued fractions of positive rational multiples of generalized golden ratios; they noted on p. 157 the difficulty of deriving general expansions at arbitrary pairs of indices. Burger and Kollett's 1996 Theorem 3 gives the case a=1, m=3; the proof above uses their matrix method and resolves the full odd-multiple-index Conjecture 4 after the index correction. French, [Fifth Roots of Fibonacci Fractions](https://www.fq.math.ca/Papers1/44-3/quartfrench03_2006.pdf), *The Fibonacci Quarterly* 44 (2006), 209–215, [DOI:10.1080/00150517.2006.12428312](https://doi.org/10.1080/00150517.2006.12428312), treats a different family of continued-fraction prefixes.

## AI Usage

An OpenAI research agent derived the proof and checked the historical source and related literature.

## AI Reviewers

An independent OpenAI Dot agent checked the complete proof, the exact source, indexing correction and relevant prior work. No Lean formalization is claimed.
