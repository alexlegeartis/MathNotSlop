# Graham–Zang arbitrary-multiplicity split arrangements: full path enumeration
Date 2026-12-26. Independent discrete lane, ordinary SLOP, no prize. Candidate for root audit; no Git. One original full enumeration target, circulated 2007 and published 2008. 

Primary Ron Graham and Nan Zang, “Enumerating split-pair arrangements,” JCTA 115(2) (2008), 293–303, DOI 10.1016/j.jcta.2007.06.003, author PDF https://fanchung.ucsd.edu/ron/papers/08_02_split_pairs.pdf#page=9. Section 4 p301 explicitly asks generalization to three copies, “… or more generally with k copies of each integer.” In the cyclic-action motivation on pp293–294 this means each pair of adjacent symbols alternates in projection (between two consecutive copies of i exactly one i+1, including the wrap interval; the wrap follows automatically from equal counts). We count LINEAR words with positions distinguished, as in the original s_n, not necklaces. The symbols themselves form a path 1—2—…—n, with no closing n—1 constraint. The previous paragraph of Section 4 raises that separate cycle constraint; this is prior-implied by Johnston's toroidal bead exact volume and is not claimed new. The separate earlier request for a bijection between known k=2 models is not addressed.

## Theorem
Let C(n,k) be number of words with k copies each of 1,…,n and each pair i,i+1 alternating in projection. n,k≥1. Put r=floor(k/2) and e_r the elementary symmetric function of a summable positive sequence (e_0=1). Then
\[
C(n,2r)=(2rn)!\,2^{n-1}4^r\,e_r\big(((2j+1)\pi)^{-2n}:j=0,1,\dots\big),\quad r\ge1,
\]
\[
C(n,2r+1)=((2r+1)n)!\,4^r\,e_r\big((2\pi j)^{-2n}:j=1,2,\dots\big),\quad r\ge0.
\]
Thus all cases can be evaluated by finite rational arithmetic, without enumerating words. For the even and odd cases respectively define power sums
\[
p_\ell=\pi^{-2n\ell}(1-2^{-2n\ell})\zeta(2n\ell),\qquad
p_\ell=(2\pi)^{-2n\ell}\zeta(2n\ell).
\]
Use the finite Newton recurrence E_0=1, \(E_j=j^{-1}\sum_{\ell=1}^j(-1)^{\ell-1}p_\ell E_{j-\ell}\); then e_r=E_r. Euler's evaluation \(\zeta(2s)/\pi^{2s}=(-1)^{s+1}2^{2s}B_{2s}/(2(2s)!)\) cancels every π. This is a finite rational expression for all n,k. k=1 gives n!, k=2 recovers Graham–Zang Thm1, k=3 gives \((-1)^{n+1}2(3n)!B_{2n}/(2n)!\), i.e. 1,2,24,792,54600, … .

## Proof
Write Δ_k={0<x_1<…<x_k<1}, Lebesgue measure. Let I(x,y)=1 on the two strict alternating total orders of x and y, otherwise zero. T has kernel I and is real symmetric bounded Hilbert–Schmidt. Sorting all nk coordinates of n ordered k-tuples gives each admissible word a simplex of volume 1/(nk)!; ties have measure zero. Hence C(n,k)/(nk)!=<1,T^{n-1}1>. Exact for n=1 also by T^0 identity.

For c≠1 put A_c(x,y)=1 for x<y and c for x>y. The determinant for sorted k-tuples is (1−c)^{k−1} if x_1<y_1<…<x_k<y_k, and (1−c)^{k−1}(-1)^{k−1}c for the reverse alternating order; zero otherwise. Proof: any internal consecutive x gap without y makes equal consecutive rows; any internal consecutive y gap without x makes equal columns. A nonalternating word has such an internal gap because both multiplicities equal k. In alternating cases replace rows 1,…,k−1 by original row i minus row i+1 simultaneously, a determinant-one operation; they each have a single 1−c entry in columns 1,…,k−1 or 2,…,k, and last-row surviving entry respectively 1 or c. This also handles k=1 via no row subtraction. Define T_c=det[A_c]/(1−c)^{k−1}. In even k, T=T_{−1}; in odd k, T=lim_{c→1 positive} T_c in Hilbert–Schmidt norm (indeed kernels scalar weights 1 and c on the alternating events). This is the standard interlacing determinant mechanism, independently rediscovered, already credited to Johnston 2025 Lemma 3.3; its use for free endpoints below is the distinctive part.

The one-particle A_c operator sends f(x)=e^{s x} to λ f(x), where e^s=c, λ=(c−1)/s (with continuous extension at zero). Direct integration c∫_0^x f+∫_x^1 f proves it. For c=−1 the s=i(2m+1)π, m∈Z, eigenfunctions orthonormal complete since multiplying periodic Fourier basis by e^{iπx} is unitary. For c>0 the s=log c+2πim, and eigenfunctions are multiplication of periodic Fourier basis by c^x; bounded invertible similarity. On Δ_k let Φ_M(x)=det[e^{s_a x_b}] for each k-element frequency set M (any fixed order). Sorted determinant orthonormality when s imaginary follows from cube determinant orthogonality divided by k!, and completeness by unique antisymmetric extension of functions on Δ_k to cube. In the c>0 case multiply those basis functions by c^{Σx_b}, a bounded invertible similarity. Applying T_c to Φ_M gives
\[
T_c\Phi_M=(1-c)^{1-k}\prod_{a\in M}\frac{c-1}{s_a}\,\Phi_M .
\]
Indeed expanding the two determinants and integrating their product over Δ_k yields determinant of one-particle integrals: on the cube the product is symmetric so restrict by k!, and the factor k! from permutation expansion cancels. No normalization factor missing.

For odd k take c→1+. For each fixed frequency set, Φ_M(c) converges uniformly to periodic basis Φ_M(1), so kernel norm convergence and eigenvalue limit prove TΦ_M(1)=μ_MΦ_M(1). If zero frequency is absent, μ_M=0 (one excess factor c−1); if present, λ_0→1 and k−1 even gives
\[
\mu_M=\prod_{m\in M\setminus\{0\}}(2\pi i m)^{-1}
\]
(the sign (-1)^{k−1}=1). This is a complete diagonalization since the ordinary periodic determinant basis is complete. For even k, c=−1, eigenvalue is \(2^{1-k}\prod_{a\in M}[-2/(i\alpha_a)]\) with α_a=(2m+1)π.
   
The crux: the constant function has overlaps only on opposite-frequency pairs, plus zero for odd k. We evaluate directly with de Bruijn's classical ordered determinant integral (N. G. de Bruijn, “On some multiple integrals involving determinants,” J. Indian Math. Soc. 19 (1955), 133–151): for even k, ∫_{Δ_k}det[f_a(x_b)] dx=Pf(D), where D_ab=∫_{0<x<y<1}(f_a(x)f_b(y)−f_b(x)f_a(y)) dxdy. For odd k augment D by one column v_a=∫_0^1f_a and corresponding negative row and zero corner. The identity follows by the permutation expansion of the Pfaffian: pair integrations with x<y, then partition domain into all possible total orders, whose signed sum cancels except the ordered determinant integral. Equivalently use standard de Bruijn with ordered measure. No factor 2^r or r! for integration on the ordered simplex.
   
For both frequencies nonzero, s_a=iα_a,s_b=iα_b, compute
\[
D_{ab}=\Big(\frac1{i\alpha_a}-\frac1{i\alpha_b}\Big)\int_0^1e^{i(\alpha_a+\alpha_b)y}dy-\frac{1}{i\alpha_a}\int_0^1e^{i\alpha_b y}dy+\frac{1}{i\alpha_b}\int_0^1e^{i\alpha_a y}dy .
\]
In antiperiodic case α is oddπ, one-frequency integrals −2/(iα), last two terms cancel; α_a+α_b is even multiple of π, so first integral is 1 iff opposite, otherwise 0. In periodic case nonzero α is multiple of 2π and one-frequency integrals vanish, same conclusion. Thus D_ab=2/(iα_a) when α_b=−α_a and zero otherwise. For even k, Pfaffian nonzero only if all frequencies come in opposite pairs; overlap magnitude squared is ∏4/α² over positive frequencies. For odd k, augmented column v nonzero only at zero frequency, which must be present and paired with the augmentation; arbitrary entries D_{0,m} therefore do not matter. All remaining frequencies must be opposite pairs and their overlap magnitude squared is again ∏4/α². This also covers n=1 and k=1 (constant basis coefficient 1).

For paired set M with positive frequencies α_1,…,α_r, even-k eigenvalue equals 2^{1−2r} ∏ (4/α_j²)=2∏α_j^{-2}; odd-k eigenvalue ∏α_j^{-2}. By Parseval and the complete diagonalization, <1,T^{n−1}1>=sum |overlap|² μ_M^{n−1}, including n=1 (zero eigenvalue power zero interpreted as 1). The preceding values give exactly the claimed formulas; series absolutely converge since sum_j α_j^{-2n}<∞. Newton recurrence gives finite evaluation. For sanity n1 yields one word for every k, n2 two words (the two alternatings) for every k.

## Optional sharp fixed-k growth
For positive r the top r positive frequencies uniquely maximize product of inverse squares. Let M0 select the first r, q=(α_r/α_{r+1})²<1, with α_j indexed positive in order. Relative contribution of all other sets to e_r(α^{-2n}) is ≤q^{n−1} sum_{M≠M0} ∏_{j∈M}α_j^{-2}/∏_{j∈M0}α_j^{-2}, finite because n=1 sum converges. Thus exact principal exponential and relative O_k(q^n). k=1 formula exact. No asymptotic in joint k,n claimed.

## Exact diagnostic
Independent dynamic count tracks p=(positions of copies of current last symbol), 0 based. Delete last symbol from each legal word, retaining prior p. At step i, each candidate k-tuple q of new positions in length ik gives b_j=q_j−j (0-based j), count of old letters before its jth copy. Insertions alternate iff either all b_j≤p_j and (j=0 or b_j>p_{j−1}), or all b_j>p_j and (j=k−1 or b_j≤p_{j+1}). Each admissible q contributes prior count for p. This is exact and independent of spectral proof. Tested at n=1..5, k=1..5 with nk≤18: all 22 cases agree exactly with rational Bernoulli formula (Python Fraction + SymPy Bernoulli). Table n=1: all1; n=2 all2; n=3 k1..5 =6,12,24,48,96; n4 k1..4 =24,136,792,4616; n5 k1..3 =120,2480,54600. The general formula proves all cases, diagnostic not part of proof.

## Source and priority screen
- Graham–Zang primary actual Sec4 p301, received Jan10 2007, online Aug9 2007, journal 2008. https://fanchung.ucsd.edu/ron/papers/08_02_split_pairs.pdf#page=9. 
- 2025 thesis https://diva-portal.org/smash/get/diva2%3A1961783/FULLTEXT01.pdf#page=65 specifically repeats Graham–Zang three-copy question as an open avenue. No direct equivalent formula found in indexed searches by topic or authors. 
- Johnston, “Continuous Kasteleyn theory for the bead model,” arXiv2207.13538v6 / JEMS 2025 DOI10.4171/JEMS/1728 https://arxiv.org/pdf/2207.13538 ; exact determinant lemma 3.3 and toroidal finite volume are close prior, including an alternate proof from dimer limits arXiv2208.00839. Torus is a trace over configurations and closes neighbor labels n and 1, exactly the source's *other* question. Do not count as new circular result. Our path integral is a constant-boundary matrix coefficient; the overlap calculation suppresses all unpaired frequencies, giving a different elementary-symmetric Bernoulli formula.
- Metcalfe–O'Connell–Warren, “Interlaced processes on the circle”, AIHP 45(4) (2009),1165–1184, DOI10.1214/08-AIHP305, https://maths.ucd.ie/~noconnell/pubs/mow09.pdf. Determinantal interlacing Markov operators and spectral structure are established, stationary cylinders/invariant-measure boundaries rather than free constant ends. Credit these foundations, not novelty for Fourier eigenvectors.
- Foata–Han Ramanujan J23 (2010),107–126 https://irma.math.unistra.fr/~guoniu/papers/p66dimertriangle.pdf, doubloons and k=2 count/alternate André bijection question, not arbitrary multiplicity.
- Main README fetched current blob 20070d12449dbdfebdc91ef31909e66d2b2688f1, no split-pair/doubloon/Graham–Zang match. LTS direct full solved list 91,952 rows, no matching split-pair/doubloon/Graham–Zang. Direct aiXiv and EulerSolve403, DataCite timeout. Indexed archive searches combined exact author/topic no exact result (not absolute priority). ProbXiv direct search returned page 38k bytes, no Graham or doubloon; retry of direct page timed out; no claim complete comments review. 
- Earlier pre-screen Donnelly et al 2020 Fibonacci ribbon Conj6.3 and extension exact prior Tenn 2608.13401 and SSRN7368879, no attempt. Shin–Zeng 2008 local indegree-type question has related 2011 EJC v18i1p188; no attempt, pivot. Gelineau–Shin–Zeng 2010 §6.3 reduced tangent/André interpretation prior Foata–Schützenberger, related split-pair bijection still unclear, not claimed.

## Independent review
Root mathematical and source review PASS on December 26, 2026, including exact path vs cyclic scope, sorted simplex, determinant parity and odd limit, Fourier wedge normalization and de Bruijn Pfaffian signs, Newton recurrence and k=2,3. No human or Lean verification.
