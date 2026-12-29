# Strictly dominated threshold strategies in the Mabinogion urn (2018)

## Primary sources and exact scope

> **Paraphrase.** Is every fixed threshold strategy optimal for some discount? [Stenlund (2018), Section 3](https://arxiv.org/pdf/1802.07054v1#page=10).

David Stenlund, "On the Mabinogion urn model", Advances in Applied Probability 50(2) (2018), 327–346, DOI https://doi.org/10.1017/apr.2018.16 ; author preprint https://arxiv.org/pdf/1802.07054v1#page=9 (submitted February 20, 2018; manuscript dated December 14, 2017) and p10. In §3, p9 defines the q-policy with strict proportion greater than q after removal and explicitly gives the removal count. On p10 (Figure 4, using 50 white and 50 black balls initially), the paper conjectures from the plotted curves that each q-policy is best among the policies for at least one discount. It then asks how to choose q given a fixed discount. The discussion is not a theorem.

David Stenlund, "Hitting times in urn models and occupation times in one-dimensional diffusion models", doctoral dissertation, Åbo Akademi University (2020), printed p24/PDF p38, https://www.doria.fi/bitstream/10024/177860/2/stenlund_david.pdf#page=38 . Exact indexed primary text calls the same statement a conjecture: "for any q there is a certain value of μ for which that particular strategy is optimal." The thesis text is available through the indexed primary source. We answer this universal optimality claim in its original fixed-threshold family, not a control problem over arbitrary adaptive policies and not the separate mean-time peak question on p9.

Original dynamics: start with w white and b black balls. Draw one uniformly, return it, and replace one ball of the other color by the drawn color (if both colors present). At time zero and immediately after each draw, the controller may permanently remove white balls, without affecting black count. If only one color remains, stop. The threshold q-policy removes the *least* number of white balls needed to make black fraction strictly greater than q; q belongs to (0,1), and the all-white removal policy R is also discussed. With b>0 and total n, the post-removal total is n'=min(n,ceil(b/q)−1). If b=0 the process has no black reward. If w=0 it has already stopped. Let H be the number of draws; terminal reward e^(−μ H) B_H with μ≥0. Write z=e^(−μ) in (0,1]. Immediate removal of all whites costs no draw and yields reward b.

## Full negative theorem: strict dominance for an entire positive-length continuum, all b≥4

Fix any b≥4 and any w≥1, in particular the paper's w=b=50. Let h0=floor(b/2), q0=b/(b+2), qR=b/(b+1). For every

  (h0+1)/(h0+2) ≤ q < b/(b+1),

and every z∈[0,1], the expected discounted reward of q is **strictly** smaller than the maximum of the rewards of q0 and qR. Here z=0 is the infinite-discount limit; the result in particular includes every finite nonnegative μ, including μ=0. Thus none of these q-strategies is optimal for any discount, even allowing ties. Both comparison policies have q∈(0,1); qR simply acts as R on this starting state. This refutes the 2018/2020 conjecture even in the exact equal initial counts used in Fig. 4, not merely a smaller experiment. For b=50, all q in [26/27,50/51) are strictly dominated. The minimal-size example b=w=4 suffices as well.

### Proof

First consider q in the full one-white regime

  b/(b+2) ≤ q < b/(b+1).

It leaves exactly one white ball at time zero: any state with at least two whites has black fraction at most b/(b+2)≤q and must be trimmed, whereas black fraction with one white is b/(b+1)>q. Put h=h(q)=floor(q/(1−q)). The half-open regime above is equivalent to h0≤h≤b−1, and every such integer h occurs (h0 at q=q0). A successful draw with k black and one white produces k+1 black and no white, and stops. A failed draw instead gives k−1 black and two whites. Since k−1≤b, the fraction with two whites is at most b/(b+2)≤q, so trimming always leaves at most one white. It leaves exactly one if and only if (k−1)/k>q, equivalent to k−1>h. Otherwise it removes both and stops. Crucially, the threshold is strict: the equality case k−1=h and q=h/(h+1) also retires. There is no hidden further state or increase of black count without stopping.

Consequently, starting with k∈{h,...,b}, the one-white retry value U^h_k satisfies

  U^h_h(z)=h,
  U^h_k(z)=z[ k + U^h_{k−1}(z)/(k+1) ]  (h<k≤b).

The first term follows since black success has probability k/(k+1) and yields k+1 black; failure has probability 1/(k+1) and transfers to k−1. For actual starting w≥1, the q-reward is U^h_b. For qR, black fraction with one white is exactly qR, so all whites are removed and reward b.

Define the one-extra-step break-even threshold

  t_k = k(k+1)/(k²+2k−1),

the unique z making z[k+(k−1)/(k+1)]=k. For k≥2, 0<t_k<1, with t_2=t_3=6/7; for k≥4, t_k>t_{k−1}, since
  t_k−t_{k−1}= k(k−3)/[(k²+2k−1)(k²−2)].
(The k=1 case t_1=1 will not arise.)

If q belongs to the interval in the theorem, then h≥h0+1≥3, while h≤b−1. Consider two disjoint ranges of z.

1. For 0≤z≤t_h, we have z<t_{h+1} and z<t_k for every k≥h+1. Starting with U^h_h=h, induction yields
 U^h_k=z[k+U^h_{k−1}/(k+1)] ≤ z[k+(k−1)/(k+1)] < k
 for k=h+1,...,b. Therefore U^h_b<b, strictly dominated by qR. This includes the potential equality boundary z=t_h, since t_{h+1}>t_h.
2. For t_h<z≤1, each k=h0+1,...,h has t_k≤t_h<z. Start U^{h0}_{h0}=h0. Induction gives U^{h0}_k≥z[k+(k−1)/(k+1)]>k at every such k. In particular U^{h0}_h>h=U^h_h. From h through b both policies have the same recursion, so
 U^{h0}_b−U^h_b = z^(b−h) (h+1)!/(b+1)! (U^{h0}_h−h)>0.
Hence q0 dominates strictly. These cases exhaust every z, proving the theorem.

For b=4 example: qR=4/5, q_high=3/4, q0=2/3 and U^3_4=23z/5, U^2_4=z(40+7z)/10, competing against 4. At z≤6/7, 23z/5≤138/35<4; at z>6/7, difference U^2_4−U^3_4=z(7z−6)/10>0. All numbers exact. For b=50, q_high=49/50, q0=25/26, h(q_high)=49, h0=25.

### Strong complementary result: exact optimal high-threshold strategy and one transition

For every q≥q0 (q<1), only two possible policies can maximize: q0 (or a q producing the same h0 policy) and qR (or any q that immediately retires). This follows from the strict dominance theorem: q∈[q0,qR) has h∈[h0,b−1]; h>h0 is strictly dominated, and every q≥qR yields the constant b. The optimal value over q≥q0 is therefore max{b,U^{h0}_b(z)}.

Unrolling the recursion gives the completely explicit polynomial
  U^h_b(z) = Σ_{k=h+1}^b k z^(b−k+1) (k+1)!/(b+1)!
                + h z^(b−h) (h+1)!/(b+1)!.
All coefficients are nonnegative and at least one strictly positive; it increases strictly from 0 to a value greater than b at z=1 (all t_k<1 for k≥h0+1). Thus the equation U^{h0}_b(z*)=b has exactly one solution z*∈(0,1). Moreover t_{h0+1}<z*<t_b: at z=t_{h0+1}, the first recurrence U_{h0+1}=h0+1 is equality, subsequent k strictly larger has t_k>t_{h0+1} because h0≥2 and then k≥4, giving U_b<b. At z=t_b, every lower k from h0+1 to b−1 has t_k<t_b for b≥4, so U_{b−1}>b−1, and U_b>b even though the last one-step comparison is equality. Hence qR is exactly optimal for 0≤z<z*, q0 for z>z*, both at equality, modulo equal policies. This assertion is only among q≥q0, not all q or arbitrary controls.

### Exact finite algorithm for the paper's adjacent fixed-discount q optimization (companion)

For total initial N=w+b, the complete family of q-policies changes only at rational black fractions k/n with 1≤k<n≤N. Values are constant on the half-open subintervals with these rational numbers as left endpoints (strict inequality determines inclusion), and below 1/N all policies act identically. To obtain an exact optimum at any given discount, include these breakpoints, one representative below 1/N, and the immediate-removal policy; if only q≥1/2 is desired omit the lower region. There are O(N²) representatives. This is not a continuum approximation.

For each fixed q, compute values F_q(n,k) for state n total, k black, *before* removal, in ascending n. Boundary F_q(n,0)=0 and F_q(n,n)=n. For 0<k<n with k/n≤q, F_q(n,k)=F_q(ceil(k/q)−1,k), already computed at smaller total. For the remaining consecutive interval of k with k/n>q and k<n, the equations are
 F_q(n,k)=z[(n−k)/n F_q(n,k−1)+k/n F_q(n,k+1)].
They form a tridiagonal linear system with known boundary values at the two ends. It is nonsingular for z∈[0,1]: in the homogeneous problem a nonzero maximum absolute value cannot occur at a boundary; for z<1 it cannot occur internally by the averaging equation either; for z=1 the equality forces both adjacent active values to have the same extremal magnitude and sign, propagating to the zero boundary. This also follows from finite-time absorption at one of the boundaries almost surely. The usual tridiagonal elimination makes O(n) arithmetic operations (positive pivots can be proven by induction: normalized diagonal starts 1; each new effective diagonal is > its remaining right coefficient because left+right≤1, previous pivot > previous right, with boundary left known). Thus O(N²) arithmetic operations per q and O(N⁴) overall. For variable z each is a rational function with nonvanishing denominator on [0,1]; multiplying denominators and comparing polynomials yields an exact semialgebraic upper-envelope description if desired. This gives a finite exact method for selecting optimal q, not a closed formula for the optimum across all q and not an asymptotic result about the location of the absorption-time maximum. It uses standard finite Markov chain recurrences, so no claim of novelty for the recurrence.


## Related Work and verification

The uncontrolled urn analysis of Philippe Flajolet and Thierry Huillet (2008) is credited; their article is DOI 10.46298/dmtcs.3591. Stenlund's finite-state recurrence and Williams' undiscounted result are prior. The present theorem refutes the exact 2018 conjecture, explicitly repeated in 2020, but not the separate mean-time peak question.

Research led by OpenAI Dot.

## AI Reviewers

The note was Independently reviewed by OpenAI Dot for the mathematics, exact primary source and scoped priority.

No human or proof-assistant verification is claimed.
