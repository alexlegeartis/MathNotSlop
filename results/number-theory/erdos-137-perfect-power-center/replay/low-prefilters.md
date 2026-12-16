# Completeness of the low-kernel accelerations

The proof's lattice reduction provides two primitive ideal-lattice vectors. If the long exponent is (ein{2,3}), the short exponent is (d=5-e), their normalized squared lengths are (n,m), and their product has target norm (m^d n^e) and trace (pm T), (Tin{1,4}). The short and long ideal lattices have indices (a^e,a^d) in the maximal-order lattice, respectively. Dividing the ring product by (a^6) is exactly the same as first dividing each vector by the square root of its index, since (ed+de=12). It also agrees with multiplying the two normalized norm powers. These are just the normalizations used in `ordinary_low.cpp` and `missing_low.cpp`.

Below are proofs of the necessary conditions used by the accelerated replay. They introduce no substitutions of numerical approximations for exact checks.

## Continued fractions for the long vector

Scale the reduced long-basis vectors (u,v) by the square root of their lattice index. In these coordinates their covolume is (mathcal A=sqrt{|operatorname{disc}K|}/2gesqrt3/2), their squared lengths are positive integers, and the angle condition is (|cosangle(u,v)|le1/2). For a fixed normalized short vector the trace is
[
 F(w)=2operatorname{Re}(Cw^e),qquad |C|=m^{d/2}.
]
The search for (m<32) uses the exact Stern–Brocot cone algorithm instead. For (mge32) the CF search uses the following bounds.

1. Test both primitive basis axes separately. On an interior ray write (w=ju+kv), allowing the absolute trace to choose (j>0) by a common sign. Swap the basis if needed so (j^2|u|^2ge k^2|v|^2), assigning ties to the first orientation. These two orientations cover every primitive ray up to sign. For any (w) with (|w|^2le L), reduction gives
   [
   |w|^2ge 	frac34j^2|u|^2,qquad
   |w|^2ge 	frac34k^2|v|^2,
   ]
   by completing the square after bounding the absolute mixed term. Thus (jle J=lfloorsqrt{4L/(3|u|^2)}floor), with the analogous bound (K) for (|k|). Both square-root bounds are computed by exact integer comparisons.

2. If (e=2), the homogeneous discriminant (as a binary form) has square root (4|C|mathcal A). This follows by writing (2operatorname{Re}(C(x+iy)^2)) in real coordinates and taking the determinant of the change of basis. If the univariate (F(u+xv)) has degree two, let (alpha) be its closer root to (k/j). By factoring the quadratic and using that the farther distance is at least half the root separation,
   [
    |k/j-alpha|le rac{2T}{j^2cdot4|C|mathcal A}
       lerac{T}{mlfloorsqrt mfloor,j^2}<rac{1}{4j^2}.
   ]
   For degree one, the nonzero linear coefficient has absolute value (4|C|mathcal A), giving a still stronger bound. The lost root is the already treated projective axis at infinity.

3. If (e=3), choose a nearest homogeneous root line to (w) and let their angle modulo (pi) be (delta), with (|delta|lepi/6). The three root lines are spaced by (pi/3), and (|sin(3delta)|=T/(2m|w|^3)le1/2), so (|delta|lepi/18). Since (|w|le2j|u|),
   [
   |sinangle(w,v)|=rac{jmathcal A}{|w||v|}
       ge rac{mathcal A}{2|u||v|}gerac{sqrt3}{4}.
   ]
   The sine at the chosen root line is at least half this sine, by the Lipschitz bound and (pi/18<sqrt3/8). In particular the root is finite in the chosen slope coordinate; writing it as (u+alpha v), comparison of the absolute wedges of (u+(k/j)v) and of (u+alpha v) with (v) bounds the latter vector's length by twice the former. Also (|sin(3delta)|ge2|sindelta|) on (|delta|lepi/6). Taking the wedge of (u+(k/j)v) and (u+alpha v) yields the following conservative bounds, the second using (|w|ge j/2):
   [
   |k/j-alpha|lerac{T}{mmathcal A |w|j^2}<rac{1}{4j^2},
   qquad
   |k/j-alpha|lerac{4T}{m j^3}.
   ]

4. The code brackets the finite roots with disjoint rational sign intervals or exact points. A fast bracket is accepted only after exact sign validation and after the number of disjoint brackets equals the polynomial degree. Signs are found by directed integer interval arithmetic, with a GMP fallback for ambiguous signs or native overflow. Suggested trigonometric directions do not certify a bracket. If the fast check fails, rational Sturm variations isolate all roots, counting an exact midpoint root separately and using one-sided variations for boundary roots. The homogeneous roots are all simple. The exact maximum bracket width is less than (1/(8J^2)).

5. The bracket midpoint (widehatalpha) therefore satisfies (|widehatalpha-k/j|<1/(2j^2)). The reduced (k/j) is a continued-fraction convergent of this rational midpoint. To see the rational version of the standard criterion: when (j>1), the two finite expansions of (k/j) give extension intervals on its two sides. Each has as other endpoint the mediant of (k/j) with the preceding convergent, and length (1/(j(j+j'))>1/(2j^2)), because the preceding denominator (j'<j). For an integer (k/j=k), the right half-interval gives first term (k), and the left half-interval gives (k) as the convergent of ([k-1;1,ldots]). This proves the criterion in all cases. The solver enumerates both finite expansions, including the extra penultimate convergent of the alternate expansion. If a canonical denominator has already exceeded (J) before that last term, the alternate extra denominator cannot be below that preceding denominator: the canonical final term is at least two. The cheap proximity tests use the exact quadratic or cubic bounds above plus the certified bracket radius. All candidate vectors are then checked by exact signed trace, normalized norm and center arithmetic.

## Necessary modular filters

For a given short vector, a prime-square sieve only rejects if no primitive long residue is compatible with both a permitted trace and a permitted center. In particular, an admitted short vector need not admit a long vector with the required integer value. The center residue modulo (p^2) must be in (B^3(mathbb Z/p^2)^2), and neither neighbor can have an odd prime divisor of exponent one.

### Direct tensor table at (p=3)

Both integer ideal bases give coefficient residues modulo (p^2). Enumerate all primitive pairs on each side, meaning not both coefficients vanish modulo p. Each mixed coefficient of degree (d) in the short basis and (e) in the long basis has integral trace after division by (a^6): the unnormalized product lies in (I^6overline I^6=(a^6)). Compute these coefficients exactly before reduction, and use the integral normalized quadratic norms. Enumerating those residues computes the two exact values
[
 operatorname{Tr}(u_s^d u_l^e/a^6)mod p^2,qquad
 M=ig(operatorname{Nm}(u_s)/a^eig)^d
       ig(operatorname{Nm}(u_l)/a^dig)^emod p^2 .
]
Depending on the mode, recover (N=4M-1) or (N=M/4-1) modulo (p^2) (4 is invertible). Require the target trace up to sign, (N) in the center square class, and (Npm1) not divisible by p exactly once. Changing the sign of a vector does not affect the norm and affects the trace at most by sign; hence the table may use one representative of each opposite pair. No coprimality of a and 3 is needed.

### Cached table at (p=5,7,11,13), only when (p
mid a)

Both lattice bases are invertible modulo (p^2). Absorb (a^6) by rescaling the long vector by the unit (a^{-6/e}). This is legitimate since (emid6), and it does not affect primitivity. Write the maximal-order residue ring as
[
  (mathbb Z/p^2)[X]/(X^2-D_0),qquad
  sqrt{-B}mapsto R X,
  qquad R^2D_0equiv -Bpmod{p^2},
]
where (D_0in{1,g,p,pg}) and (g) is a fixed quadratic nonresidue. Such a unit R exists: for (p
mid B) choose its nonzero root modulo p and lift it; for (pmid B), squarefreeness makes the equality after dividing by p an exact nonzero congruence modulo p, with any lift sufficient. The sign and norm operations are the ones of the quadratic ring. The center square class is unchanged on replacing (B^3) by ((-D_0)^3), since their relation is multiplication by the unit square (R^6).

It is enough to store the short row modulo p, keeping the long rows modulo (p^2). If the short row is a unit, its two lifts differ by a factor (1+pz). Power (e) is bijective on such principal units (it multiplies z by e), so the change in the short power can be absorbed in the long factor without altering the full product or changing long primitivity. In the split case, if one component of a primitive short row is nonunit, that component of its d-th power vanishes modulo (p^2), as (dge2); the unit component is handled by the same principal-unit argument. In the inert case every primitive short row is a unit. In the ramified case a nonunit short row would make the normalized norm product (M) divisible by p and force (Nequiv-1pmod p), impossible since (pmid B). Thus using the canonical short lift is a necessary test for every solution, including all cases of the two nonunit residue types.
