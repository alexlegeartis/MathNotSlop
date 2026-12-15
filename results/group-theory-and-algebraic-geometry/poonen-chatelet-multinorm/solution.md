# Poonen’s Châtelet Surface Question (2007)

**Question.** In [Poonen, *Existence of rational points on smooth projective varieties*, JEMS 11 (2009), p. 542, §12(ii)](https://ems.press/content/serial-article-files/31670?nt=1#page=14) (original [preprint §11(ii)](https://arxiv.org/pdf/0712.1782v1#page=10)), he asks: “Is there a proof of Proposition 5.1 that does not require such explicit calculations?” This is Proposition 4.1 in the 2007 preprint; journal Proposition 5.1 asserts that every number field admits a Châtelet surface with local points everywhere and no rational point. The argument below still uses class field theory and global reciprocity, but does not evaluate Hilbert symbols for specific choices of coefficients and does not count finite-field points.

## 1. A biquadratic extension with cyclic decomposition groups

Fix \(k\). Choose independent square classes \(a,b\in k^\times/k^{\times2}\) such that \(L=k(\sqrt a,\sqrt b)\) has cyclic decomposition groups at all places. This is the \(C_2\times C_2\) case of [Frei–Loughran–Newton, *The Hasse norm principle for abelian extensions*, Proposition 5.5](https://arxiv.org/pdf/1508.02518#page=33), attributed there to Shafarevich. An elementary alternative for this case is in the last paragraph below. At every completion either both are squares, only \(a\) is nonsquare, only \(b\) is nonsquare, or they have the same nonsquare class (so \(ab\) is square). The cases with only \(a\) nonsquare and with both nonsquare each occur at some finite unramified place, by Chebotarev on the two appropriate nonidentity elements of \(\operatorname{Gal}(L/k)\).

## 2. A nontrivial class for the product of three norms

Write \(N_d=N_{k(\sqrt d)/k}(k(\sqrt d)^\times)\) for \(d=a,b,ab\). The fact about the product \(N_aN_bN_{ab}\) used here belongs to Colliot-Thélène's [*Groupe de Brauer non ramifié d’espaces homogènes de tores*, JTNB 26 (2014), 69–83, Proposition 5.1(d)](https://www.numdam.org/article/JTNB_2014__26_1_69_0.pdf#page=14), which considers exactly the multinorm variety of these three subfields. The same character is stated by [Hürlimann, 1986, p. 114](https://doi.org/10.1007/BF01193679), for a biquadratic norm form rather than the surface used here. It already appears in the Serre–Tate exercises in Cassels–Fröhlich, *Algebraic Number Theory* (1967), Exercise 5.2, p. 360; see [Bayer–Fluckiger–Lee–Parimala, Example 8.8](https://arxiv.org/pdf/1507.06277#page=33) for this attribution. For completeness, the needed part of that obstruction has the following direct proof.

Define the additive order-two character
\[
\Phi(d)=\sum_{v:\,b\in k_v^{\times2}} \operatorname{inv}_v(a,d),\qquad d\in k^\times ,
\]
where \((a,d)\) denotes the quaternion Brauer class. This is a finite sum. Each of \(N_a,N_b,N_{ab}\) is in its kernel. For \(N_a\), \((a,d)\) vanishes at every place. For \(N_{ab}\), on the indicated set of places the square classes of \(a\) and \(ab\) coincide, so each summand is zero. For \(N_b\), on the *complement* of that set either \(a\) is a square or the classes of \(a,b\) coincide, since the local decomposition group is cyclic. Thus all invariants on that complement vanish, and global reciprocity implies \(\Phi(d)=0\). This agrees with Colliot-Thélène's displayed expression after interchanging \(a,b\) and using reciprocity.

Take two finite places \(v_1,v_2\) where, respectively, only \(a\) is nonsquare and both \(a,b\) are nonsquare. By Albert–Brauer–Hasse–Noether there exists a Brauer class \(\beta\) of invariant \(1/2\) at each of \(v_1,v_2\) and zero elsewhere. It restricts to zero over \(k(\sqrt a)\): at both possibly nonzero places the local degrees are 2, and the global-to-local Brauer map of that quadratic field is injective. The cyclic-algebra description of the relative Brauer group for \(k(\sqrt a)/k\) expresses \(\beta=(a,c)\) for some \(c\in k^\times\). Then \(\Phi(c)=1/2\) because \(b\) is square at \(v_1\) but not at \(v_2\). Consequently \(c\notin N_aN_bN_{ab}\). No coefficient-specific local symbols have been evaluated.

## 3. The two-dimensional slice and its projective model

Put \(f(x)=(x^2-b)(x^2-ab)\). Use the affine surface
\[
y^2-a z^2=c f(x)
\]
and its standard projective conic-bundle model \(S\to\mathbb P^1_k\). More explicitly \(F(X,T)=(X^2-bT^2)(X^2-abT^2)\) is a section of \(\mathcal O(4)\), and the model is \(Y^2-aZ^2=cF(X,T)W^2\) in the projective bundle whose fiber coordinates \(Y,Z,W\) are valued in \(\mathcal O(2),\mathcal O(2),\mathcal O\) respectively. Equivalently use the \(x\) chart and the chart \(u=1/x\) substituting \(Y'=u^2Y,Z'=u^2Z\); the new right coefficient is \(c f_\infty(u)W^2\) with \(f_\infty(u)=(1-bu^2)(1-abu^2)\). This is Poonen's standard conic construction in §§3,5. The four roots of \(F\) are distinct because the classes \(a,b,ab\) are all nontrivial, \(a\ne1\), and the characteristic is not two. Over each root the only singular point of the conic fiber is \([0:0:1]\); in \(W=1\) the derivative of the defining equation in the base parameter is nonzero at that point by simplicity of the root. All other points are smooth already in their fibers. Thus \(S\) is smooth. It is projective and geometrically integral: its generic conic is geometrically integral, and no component is vertical since the hypersurface in a smooth projective-plane bundle is pure dimension two and every fiber has dimension one.

If \(P\in S(k)\) has finite base coordinate \(x\), neither factor of \(f(x)\) is zero, since \(b,ab\) are nonsquares in \(k\); also \(W=0\) would give \(Y=Z=0\) since \(a\) is nonsquare. In \(W=1\), the displayed equation forces
\[
c=\frac{N_{k(\sqrt a)/k}(Y+\sqrt a\,Z)}
        {N_{k(\sqrt b)/k}(x+\sqrt b)\,N_{k(\sqrt{ab})/k}(x+\sqrt{ab})}
\in N_aN_bN_{ab}.
\]
On the open subset where both quadratic factors are nonzero, this gives a rational map to the multinorm torsor. Its other two coordinates are the inverses of \(x+\sqrt b\) and \(x+\sqrt{ab}\). The smooth vertices used below are deliberately outside that open subset. At infinity the conic is \(Y'^2-aZ'^2=cW^2\); again \(W\ne0\), so a point would force \(c\in N_a\). Thus \(S(k)=\varnothing\).

For any completion \(k_v\), if \(a\) is a square the conic norm splits into two linear factors and has a point, for example in the fiber at infinity. Otherwise cyclic decomposition forces one of \(b,ab\) to be a square; choose a square root \(x_0\in k_v\) and take \((x_0,0,0)\) on the affine surface. It is the vertex of a degenerate fiber, but it is a smooth point of the surface by the nonvanishing base derivative already checked above. This proves local solubility at every place, without a finite-field search. By properness there is an adelic point.

**Comparison with the prior.** Poonen's Lemmas 5.2–5.3 and the end of §5 compute Hilbert symbols at specified ramified primes and use counts of points on finite-field conics (in particular at his \(v_a,v_b\)). Here the *global* obstruction is the already known one for three quadratic norms, and *local* points survive on the slice because one quadratic factor splits whenever the binary norm does not. The ordinary count is replaced by the smooth vertex of that fiber. This answers the request for a different, less computational proof, not a claim of dispensing with reciprocity or discovering the multinorm obstruction. [Hu–Liang, §2.10](https://arxiv.org/pdf/2106.10643#page=10) adapts earlier calculations of Wu for base-change control and explicitly computes local symbols; it is not this transfer. The argument is an application of the classical multinorm obstruction, not a priority claim. OpenAI Dot assisted in developing and checking the proof.

## Elementary construction of the extension Choose rational primes \(p\equiv1\pmod8\) and \(q\equiv1\pmod{8p}\), both unramified in \(k\), by Dirichlet. Take \(a=p,b=q\). They give independent squareclasses in \(k\) by the valuations at any primes over \(p\) and \(q\). Over \(\mathbb Q\) both are squares at 2 and in the reals; \(q\) is a square at \(p\), and \(p\) a square at \(q\) by quadratic reciprocity and the ordinary unit square criterion. At any other odd finite place both are units and unramified quadratic extensions are unique. Thus the local compositum over \(\mathbb Q\) always has degree at most two, which persists under base change to all completions of \(k\).

## Example over the rationals

The multinorm example in [Colliot-Thélène, Remark 5.2](https://www.numdam.org/article/JTNB_2014__26_1_69_0.pdf#page=15) uses the squareclasses \(13,17,221\) and the scalar \(5\). This gives the explicit slice \(y^2-13z^2=5(x^2-17)(x^2-221)\).
