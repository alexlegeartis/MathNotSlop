import ChartInvariant
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.MeasureTheory.Measure.Regular
open Set Function MeasureTheory MeasureTheory.Measure Filter
open scoped ENNReal Topology Pointwise BigOperators
namespace BF
noncomputable section

-- Upper semicontinuity of the actual slice measure, without invoking the
-- published sectional bound: open neighborhoods of a compact slice may be
-- chosen with arbitrarily small measure excess. Nearby slices are contained in
-- that neighborhood since the projection of the closed bad part is compact.
theorem slice_measure_usc {m d : ℕ} {K : Set (Space m d)} (hK : IsCompact K) :
    UpperSemicontinuous (fun s : ℝ => (volume : Measure (H m d)) (slice K s)) := by
  intro s r hr
  have hsc := section_compact hK s
  obtain ⟨U,hU,hUo,hUr⟩ := hsc.exists_isOpen_lt_of_lt (μ:=volume) r hr
  let E := Prod.snd '' (K ∩ Prod.fst ⁻¹' Uᶜ)
  have hEc : IsClosed E := ((hK.inter_right (hUo.isClosed_compl.preimage continuous_fst)).image continuous_snd).isClosed
  have hEs : s∈Eᶜ := by
    rintro ⟨p,⟨hp,hpU⟩,he⟩
    apply hpU
    apply hU
    change (p.1,s)∈K
    rw [←he]; exact hp
  filter_upwards [hEc.isOpen_compl.mem_nhds hEs] with t ht
  apply lt_of_le_of_lt (measure_mono ?_) hUr
  intro x hx
  by_contra hn
  exact ht ⟨(x,t),⟨hx,hn⟩,rfl⟩

-- The rootMax used above is actually attained by an ordinary real section in
-- the source's maximization domain (not merely a supremum surrogate).
theorem rooted_max_attained {m d : ℕ} (hD : 0<m+d) {K : Set (Space m d)} (hK : Body K) :
    ∃ y∈K,rootMax m d K=rootSection m d K y.2 ∧
      (∀ z∈K,rootSection m d K z.2≤rootSection m d K y.2) := by
  let T := Prod.snd '' K
  have hTc : IsCompact T := hK.1.image continuous_snd
  have hTn : T.Nonempty := (hK.2.2.mono interior_subset).image Prod.snd
  have hU : UpperSemicontinuousOn (fun s : ℝ => (volume : Measure (H m d)) (slice K s)) T :=
    (slice_measure_usc hK.1).upperSemicontinuousOn T
  obtain ⟨s,hs,hm⟩ := hU.exists_isMaxOn hTn hTc
  obtain ⟨y,hy,hyh⟩ := hs
  have hroot : ∀ z∈K,rootSection m d K z.2≤rootSection m d K y.2 := by
    intro z hz
    have hh := hm (show z.2∈T from ⟨z,hz,rfl⟩)
    rw [←hyh] at hh
    have hv : vol (slice K z.2)≤vol (slice K y.2) :=
      ENNReal.toReal_mono (section_compact hK.1 y.2).measure_ne_top hh
    exact Real.rpow_le_rpow (vol_nonneg _) hv (by positivity)
  exact ⟨y,hy,rootMax_eq_of_max hD hK hy hroot,hroot⟩

theorem original_counterexample :
    ∃ (K : Set (Space 4 4)) (p y : Space 4 4),
      Module.finrank ℝ (Space 4 4)=9 ∧ Body K ∧ RationalPolytope K ∧
      sym K=1/4 ∧ SymmetryPoint K p ∧ (∀ q,SymmetryPoint K q→q=p) ∧
      y∈K ∧ 0<rootSection 4 4 K y.2 ∧
      (∀ z∈K,rootSection 4 4 K z.2≤rootSection 4 4 K y.2) ∧
      rootSection 4 4 K p.2/rootSection 4 4 K y.2<2/3 := by
  obtain ⟨hn,hK,hpoly,huni,hr⟩ := rational_nine_counterexample
  obtain ⟨hα,hu⟩ := unique_symmetryPoint hK huni
  obtain ⟨y,hy,hmax,hm⟩ := rooted_max_attained (by norm_num : 0<(4:ℕ)+4) hK
  have hpos := rootMax_pos hK
  rw [hmax] at hpos
  unfold ratio at hr
  rw [hmax] at hr
  exact ⟨K9,0,y,hn,hK,hpoly,hα,(hu 0).mpr rfl,fun q hq=>(hu q).mp hq,hy,hpos,hm,hr⟩

-- Source form with any direction and a genuinely attained maximal parallel slice.
theorem direction_max_attained {m d : ℕ} (hD : 0<m+d) {K : Set (Space m d)} (hK : Body K)
    {v : Space m d→ₗ[ℝ]ℝ} {e : Space m d≃L[ℝ]Space m d} (he : IsChart v e) :
    ∃ y∈K,rootMax m d (e ⁻¹' K)=rootSection m d (e ⁻¹' K) (v y) ∧
      (∀ z∈K,rootSection m d (e ⁻¹' K) (v z)≤rootSection m d (e ⁻¹' K) (v y)) := by
  obtain ⟨y,hy,hmax,hm⟩ := rooted_max_attained hD (pullback_body hK e)
  have hyy := he y
  refine ⟨e y,hy,by rw [hyy]; exact hmax,?_⟩
  intro z hz
  rw [hyy,←symm_height he z]
  exact hm (e.symm z) (by simpa using hz)

#print axioms slice_measure_usc
#print axioms rooted_max_attained
#print axioms original_counterexample
#print axioms direction_max_attained
end
end BF
