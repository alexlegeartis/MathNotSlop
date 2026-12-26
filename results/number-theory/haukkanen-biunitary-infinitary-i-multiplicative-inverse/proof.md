# Biunitary and infinitary inverses of I-multiplicative functions (2000)

## Question and theorem
[Haukkanen (2000), p. 444 after (3.6)](https://www.fq.math.ca/Scanned/38-5/haukkanen.pdf#page=5) asks whether the previously established identity of inverses for completely multiplicative functions extends to all I-multiplicative functions. Yes, even over any commutative coefficient ring with identity.

Fix a prime p. Write A_j=f(p^(2^j)). Binary-support coprimality in infinitary divisibility gives f(p^a)=product of A_j over the ones in the binary expansion of a. Define g(n)=(-1)^J(n)f(n), where J(n) is the sum of the binary digit counts of the prime exponents. The infinitary inverse formula is due to Cohen–Hagis (1993); directly, on each nontrivial prime power the sum is f(p^a)(1−1)^{s_2(a)}=0.

Form local formal power series F(t)=sum f(p^a)t^a and G(t)=sum g(p^a)t^a. Binary uniqueness gives F=∏(1+A_j t^{2^j}), G=∏(1−A_j t^{2^j}), hence FG=∏(1−A_j² t^{2^{j+1}}). The coefficient at odd degree is zero; that at degree 2m is f(p^m)g(p^m). Biunitary convolution on p^a is the full coefficient with the midpoint subtracted when a>0 is even. Therefore its value on p^a is zero for a>0, and 1 for a=0. Multiplicativity and factorization of allowed exponent splits extend the identity to n; uniqueness follows recursively because f(1)=1. This proves the claimed equality.

No closure under biunitary convolution is asserted: 1*_2 1 takes the values 2,4,6 on p,p⁴,p⁵, incompatible with I-multiplicativity. Haukkanen's distinct p443 question is not addressed. See references in [TeX](note.tex). Independent AI mathematical review passed; no human/Lean certification or prize claim.
