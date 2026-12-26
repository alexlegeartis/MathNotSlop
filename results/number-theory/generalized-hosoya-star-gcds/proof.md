# Generalized Hosoya star-of-David gcds: complete classification and refutation

Original: Rigoberto Flórez, Robinson A. Higuita and Leandro Junes, *GCD Property of the Generalized Star of David in the Generalized Hosoya Triangle*, Journal of Integer Sequences 17 (2014), Article 14.3.6, published 16 February 2014. Primary https://cs.uwaterloo.ca/journals/JIS/VOL17/Florez/florez3.pdf. Definition and six vertices p. 8, general Fibonacci gcd Theorem 5 p. 9, Open Questions 1 and 2, and Conjecture 13, §5 p. 15. The authors handle lengths 2 and 3 and ask for conditions for all lengths, the common gcd, and conjecture a single fixed Q for each length satisfying the divisibility test below. Here all lengths are resolved with an explicit criterion, common gcd formula, and their conjectured special pattern is refuted already for length 4.

## Definitions and theorem
Let G_1=a, G_2=b, G_{j+2}=G_{j+1}+G_j, with integer a,b not both zero. Write d=gcd(a,b)>0 and G'_j=G_j/d. (All-zero sequence gives all gcds zero and is trivial.) Let h=l−1≥1, m≥1 and n>2h. The six vertices of a star of David in the generalized Hosoya triangle, as defined in the paper p.8, are
A=(G_{m+h}G_{n-2h}, G_m G_n, G_{m+2h}G_{n-h}),
B=(G_m G_{n-h}, G_{m+2h}G_{n-2h}, G_{m+h}G_n).
The GCD property asks gcd(A)=gcd(B), taking nonnegative gcds even for signed terms.

Let L_h be the ordinary Lucas number (L_0=2,L_1=1). Let g_x=gcd(G'_m,G'_{m+h}), g_y=gcd(G'_n,G'_{n-h}), and set normalized triples
x=(x_0,x_1,x_2)=(G'_m,G'_{m+h},G'_{m+2h})/g_x,
y=(y_0,y_1,y_2)=(G'_n,G'_{n-h},G'_{n-2h})/g_y.
These g_x,g_y are positive, since a nontrivial order-two recurrence cannot have two zero terms separated by fixed h≥1 (equivalently the formula below and gcd of consecutive original terms is 1).
Define R_h=L_h rad(L_h), with rad(1)=1.

**Theorem.** A has the same gcd as B if and only if
gcd(x_0,y_0,R_h)=gcd(x_2,y_2,R_h).
When they coincide, the common gcd is
d² g_x g_y gcd(x_0,y_0,L_h).
The two normalizing factors can also be expressed as g_x=gcd(G'_m,F_h) and g_y=gcd(G'_n,F_h), where F_h is the ordinary Fibonacci number. These formulas answer both Open Questions 1 and 2 for every allowable length and all a,b,m,n.

### Proof
The Fibonacci step matrix T=[[0,1],[1,1]] has trace L_h and determinant (−1)^h after taking hth power. Cayley–Hamilton gives the step-h recurrence G'_{m+2h}=L_h G'_{m+h}−e G'_m with e=(−1)^h. The backward recurrence gives G'_{n−2h}=e L_h G'_{n−h}−e G'_n. Thus after normalizing,
x_2=L_h x_1−e x_0,
y_2=eL_h y_1−e y_0.
The recurrence's first coefficient may be nonunit but the coefficient of the older value is a unit; therefore gcd of consecutive entries within each triple and gcd of all three are the chosen normalizing factors before division, and are 1 after normalization.

For g_x formula, G'_{m+h}=F_hG'_{m+1}+F_{h−1}G'_m, and gcd(G'_m,G'_{m+1})=1 follows from gcd(a/d,b/d)=1 and the unit determinant recurrence. Therefore g_x=gcd(G'_m,F_h). For y, the same forward formula from n−h shows g_y=gcd(G'_{n−h},F_h); G'_n≡F_{h−1}G'_{n−h} mod F_h, and gcd(F_{h−1},F_h)=1, so g_y=gcd(G'_n,F_h). All these formulas remain valid when some G' terms are zero, with nonzero F_h.

Remove factor d² g_xg_y from both gcds. The normalized products are
A'=(x_1 y_2,x_0 y_0,x_2 y_1),
B'=(x_0 y_1,x_2 y_2,x_1 y_0).
Fix prime p, use v_p(0)=∞. No two neighboring entries in either primitive triple are divisible by p.

If p∤L_h, no endpoint pair can be simultaneously divisible either, since the recurrence would force its middle entry divisible. Hence each triple has at most one divisible entry. Each listed product uses every entry of each triple once, so at most two products can be divisible by p: both normalized gcd valuations vanish.

If p|L_h, the recurrences show that x_0,x_2 are either both divisible or both not divisible, and likewise y_0,y_2. If at least one triple has no divisible endpoint, it has at most one divisible entry, its middle. If the other triple has no divisible endpoint either, at most two products can be covered; if it has both endpoints divisible, its middle is a unit and is paired with an endpoint of the first triple in both A' and B' (check x_2 y_1 in A', x_0 y_1 in B', or x_1 y_2 in A', x_1 y_0 in B', respectively). Thus both gcd valuations are zero in all these cases, as are min(v_px_0,v_py_0) and min(v_px_2,v_py_2).

It remains to consider both endpoint pairs divisible. Both middle entries are units. Write t_i=v_p(x_i), u_i=v_p(y_i), c=min(t_0,u_0), e'=min(t_2,u_2), and r=v_p(L_h)≥1.
The normalized gcd valuations are precisely
v_p(gcd(A'))=min(e',t_0+u_0),
v_p(gcd(B'))=min(c,t_2+u_2).
Since c,e'≥1, t_0+u_0≥2c and t_2+u_2≥2e'. If c=e', both equal c. If c<e', the second gcd valuation is c and the first strictly larger; if c>e' the reverse holds. Infinite endpoint valuations cause no problem since the recurrences with middle units imply min(t_0,t_2)≤r and min(u_0,u_2)≤r. In particular min(c,e')≤r. Therefore c=e' iff min(c,r+1)=min(e',r+1). The latter is precisely the equality of the p-adic valuations in gcd(x_0,y_0,L_hrad(L_h)) and gcd(x_2,y_2,L_hrad(L_h)). In the equality case the common valuation c≤r is v_p(gcd(x_0,y_0,L_h)).
All p covered, proving the theorem. Note for h=1, L_1=F_1=1 gives universal gcd d², matching prior length-2 Theorem 9.

## Refutation of Conjecture 13
The exact proposed statement on p. 15 is that for each fixed length l there exists Q depending only on l such that the star has the GCD property if and only if gcd(G'_{m+i},G'_{n-i},Q)≠Q for every i=0,...,2h. We disprove this even for ordinary Fibonacci numbers G'=F (a=b=1) and l=4 (h=3). If Q was meant to be positive, the below rules out all positive Q; Q≤0 would make the inequalities automatic on our positive Fibonacci examples, also failing on the bad star.

Use three stars:
1. (m,n)=(12,12). The two product triples are (4880,20736,87856) and (4896,20672,87840), with gcds 16 and 32. The seven simultaneous gcds gcd(F_{m+i},F_{n-i}) are [144,1,1,2,21,1,8]. These are exact small Fibonacci terms (or use gcd(F_u,F_v)=F_gcd(u,v)). A putative criterion must reject this star, so Q divides one of these seven integers. Thus Q divides 144 or 21.
2. (m,n)=(9,15). The two product triples coincide as (4896,20740,87840), hence satisfy the GCD property (common gcd 4). At i=3, F_{m+i}=F_{n-i}=F_12=144. Any Q dividing 144 makes their proposed divisibility test falsely reject this good star.
3. (m,n)=(8,8). The triples are (89,441,1885) and (105,377,1869); both gcds 1. At i=0 both terms are F_8=21. Any Q dividing 21 falsely rejects this good star.

Every candidate Q is eliminated. This refutation is only three explicit stars, but the preceding classification is a full theorem for arbitrary lengths, all coprime or non-coprime integer initial conditions, and all star coordinates.

## Priority and scope
Primary article p.8 and §5 p.15 verified, journal index lists all three authors. Authors' current websites list the 2014 paper and related later polynomial Hosoya studies. Indexed follow-up 2025 Jacobsthal study cites prior length-two/three results, no general solution located by exact-title/conjecture searches. Current SLOP main, the complete public Left to Solve feed, direct aiXiv corpus, and indexed arXiv, Zenodo, Hexagon and ProbXiv searches found no exact prior solution. Direct Zenodo API was unavailable. ProbXiv website search returned no Hosoya records. The root independently reviewed all arguments and gave a mathematical PASS. Source Theorem 12 already gives an endpoint criterion with L₂² for length three; the present result treats all lengths. No prize is claimed. The two open questions and conjecture are treated together in a single note, not counted as three separate notes.
