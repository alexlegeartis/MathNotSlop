# Stroethoff (1997): all three exclusive local essential-commutation behaviors on different Gleason parts


Primary Karel Stroethoff, "The Berezin transform and operators on spaces of analytic functions", Banach Center Publications 38 (1997), 361–380, DOI as printed official publisher https://doi.org/10.4064/-38-1-361-380 (https://impan.pl/en/publishing-house/banach-center-publications/all/38/0/109727/the-berezin-transform-and-operators-on-spaces-of-analytic-functions). Full primary https://matwbn.icm.edu.pl/ksiazki/bcp/bcp38/bcp38122.pdf#page=12 (printed p372 Theorem4.10), https://matwbn.icm.edu.pl/ksiazki/bcp/bcp38/bcp38122.pdf#page=13 (p373 exact question): for nonconstant bounded harmonic symbols satisfying condition (b) of Theorem4.10, can "the behavior ... be different on distinct Gleason parts other than D"? Theorem4.10 says [T_f,T_g] compact on Bergman A²(D) iff on each corona Gleason part G at least one of:
 (i) f,g analytic on G;
 (ii) f,g coanalytic on G;
 (iii) some nontrivial COMPLEX linear combination af+bg is constant on G, a,b∈C not both0.
This is author's 1993 main theorem, not a new equivalence. Precise source Karel Stroethoff, "Essentially commuting Toeplitz operators with harmonic symbols", Canadian Journal of Mathematics 45 (1993), 1080–1093, DOI10.4153/CJM-1993-059-2, received December 27, 1991. Full primary https://www.cambridge.org/core/services/aop-cambridge-core/content/view/1BFFFA2669B4AA409D3CE239D26615DF/S0008414X00018290a.pdf/div-class-title-essentially-commuting-toeplitz-operators-with-harmonic-symbols-div.pdf ; p1081 Theorem1, p1083 Lemma5 compact-uniform Hoffman-map convergence, p1092 §7 separate Bloch/Hardy questions. We answer 1997 p373 only.

## Explicit theorem
Choose distinct ζ_1,ζ_2,ζ_3∈∂D, for instance 1,−1,i. Let bounded singular inner functions
 h_j(z)=exp(−(ζ_j+z)/(ζ_j−z)).
Construct bounded harmonic symbols
 f=h_1+overline(h_2)+h_3+overline(h_3),
 g=h_1²+overline(h_2²)+h_3+overline(h_3).
For every corona Gleason part one or more alternatives (i),(ii),(iii) holds, so [T_f,T_g] compact by the cited theorem. Moreover there exist three distinct nontrivial corona Gleason parts G_1,G_2,G_3 where respectively ONLY (i), ONLY (ii), ONLY (iii) holds, and both symbols nonconstant on each. Thus the original question has strong affirmative answer, not merely trivial overlap/constant behavior.

## Proof
Let M=M(H∞(D)) be weak-* compact maximal ideal space. Corona theorem embeds D as dense evaluations. Standard Hoffman map L_m:D→G(m) for m∈M, L_m(0)=m, maps onto the Gleason part (one-to-one if nontrivial), and h∘L_m analytic for every h∈H∞. For a net z_α→m in M, h∘φ_{z_α}→h∘L_m uniformly on compact subsets of D, with φ_z(w)=(z−w)/(1−\bar z w), by Stroethoff1993 p1081 and Lemma5 p1083. Bounded harmonic functions extend continuously to M in his setting; here f,g explicitly finite sums of H∞ and conjugates, hence extension immediate. Analytic/coanalytic on a part defined by pullback through L_m, independent of representative by same source.

Write Z(z)=z coordinate in H∞. If m∈M\D, then |Z(m)|=1: if Z(m)=λ∈D, for every h∈H∞ the function (h−h(λ))/(Z−λ) belongs to H∞ (removable singularity locally and bounded outside small disk); multiplicativity then forces m(h)=h(λ), i.e. evaluation at λ, contradiction. For ζ=Z(m)∈∂D, the analytic function Z∘L_m has modulus≤1 and reaches unit modulus at 0, so is constant ζ by maximum principle. Thus a corona part lies wholly inside one fiber M_ζ.

Each h_j holomorphic and bounded in D (real part of positive-half-plane fraction >0), with continuous holomorphic extension across every boundary point except ζ_j. For ζ≠ζ_j, h_j has constant extension value h_j(ζ) throughout M_ζ: choose net of disk evaluations converging to m∈M_ζ by Corona density, their coordinates converge Euclidean to ζ, so values converge h_j(ζ). Thus on M_{ζ_1}, all terms involving h_2,h_3 and conjugates are constant and f,g pull back to h_1∘L_m +constant, (h_1∘L_m)²+constant, analytic. On M_{ζ_2}, f,g are coanalytic similarly. On M_{ζ_3}, g−f is constant, which is exactly a complex linear relation with coefficients (−1,1). On any other fiber both symbols constant. Every corona part is in one of these fibers, verifying (b) on all of them. The 1993/1997 theorem yields compact commutator.

To get NONTRIVIAL parts with exclusive alternatives, fix j and put w_l=1+2π i l, z_l=ζ_j(w_l−1)/(w_l+1). Then z_l∈D and z_l→ζ_j. Moreover
 h_j(z_l)=e^{-1}, and
 (1−|z_l|²)|h_j'(z_l)|=2(1−|z_l|²)|h_j(z_l)|/|ζ_j−z_l|²=2 e^{-1}.
Here Re((ζ+z)/(ζ−z))=(1−|z|²)/|ζ−z|², equal to 1 at z_l. Take a convergent subnet z_l→m_j∈M by compactness, with m_j∈M_{ζ_j}. The analytic functions h_j∘φ_{z_l} tend compact-uniformly to H_j=h_j∘L_{m_j}; derivative at 0 converges by Cauchy's formula, and |φ'_z(0)|=1−|z|². Hence |H'_j(0)|=2/e>0. So H_j nonconstant, and part G_j=G(m_j) nontrivial. Distinct from each other as coordinate fibers differ.

On G_1 the pullbacks f=H_1+c, g=H_1²+d are nonconstant analytic, not coanalytic (analytic and coanalytic simultaneously implies constant). No complex linear relation a f + b g constant except a=b=0, since then polynomial a H_1+b H_1² would be constant and nonconstant analytic H_1 has open image; polynomial constant on open set has both coefficients zero. Thus exclusively (i). On G_2 use conjugation of the same proof to obtain exclusively (ii), including arbitrary complex coefficients (conjugate them). On G_3 both pullbacks equal H_3+overline(H_3) plus possibly different constants. This real-valued nonconstant harmonic part is nonconstant because H_3 analytic nonconstant; its ∂ and \bar∂ derivatives not identically zero, so neither analytic nor coanalytic. Yet g−f constant. Thus exclusively (iii). Both f,g globally nonconstant as their restrictions already are. This proves entire stronger claim.

## Priority

