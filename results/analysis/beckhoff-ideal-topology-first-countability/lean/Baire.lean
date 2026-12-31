import Exclusion
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Baire.Lemmas
open scoped ENNReal NNReal Topology ComplexConjugate BigOperators InnerProductSpace
open Filter Set TopologicalSpace
namespace Beckhoff
noncomputable section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
theorem compact_interior_forces_finite (K : Set H) (hK : IsCompact K)
    (hi : (interior K).Nonempty) : FiniteDimensional ℂ H := by
  obtain ⟨x,hx⟩ := hi
  obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  have hclosed : Metric.closedBall x (r/2) ⊆ K :=
    (Metric.closedBall_subset_ball (by linarith)).trans (hsub.trans interior_subset)
  exact FiniteDimensional.of_isCompact_closedBall ℂ (by positivity)
    (hK.of_isClosed_subset Metric.isClosed_closedBall hclosed)
theorem sphere_not_compact_cover [CompleteSpace H] (hd : ¬FiniteDimensional ℂ H)
    (E : ℕ→Set (Sphere H)) (hE : ∀ n, IsCompact (E n)) :
    ¬ (∀ v : Sphere H, ∃ n, v∈E n) := by
  intro hc
  let K (p : ℕ×ℕ) : Set H := {0} ∪
    (fun z : ℂ×Sphere H => z.1 • z.2.val) '' (Metric.closedBall (0:ℂ) (p.2:ℝ) ×ˢ E p.1)
  have hk (p : ℕ×ℕ) : IsCompact (K p) :=
    isCompact_singleton.union (((isCompact_closedBall (0:ℂ) (p.2:ℝ)).prod (hE p.1)).image
      (continuous_fst.smul (continuous_subtype_val.comp continuous_snd)))
  have hcover : ⋃ p, K p = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases hx : x=0
    · exact mem_iUnion.mpr ⟨(0,0),Or.inl hx⟩
    · have hp : 0<‖x‖ := norm_pos_iff.mpr hx
      let v : Sphere H := ⟨(‖x‖⁻¹:ℂ) • x,by
        rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,
          inv_mul_cancel₀ (ne_of_gt hp)]⟩
      obtain ⟨n,hn⟩ := hc v
      obtain ⟨m,hm⟩ := exists_nat_ge ‖x‖
      refine mem_iUnion.mpr ⟨(n,m),Or.inr ⟨((‖x‖:ℂ),v),⟨?_,hn⟩,?_⟩⟩
      · change dist (‖x‖:ℂ) 0≤(m:ℝ)
        simpa [dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp.le] using hm
      · change (‖x‖:ℂ) • ((‖x‖⁻¹:ℂ) • x)=x
        rw [smul_smul,mul_inv_cancel₀ (by exact_mod_cast (ne_of_gt hp)),one_smul]
  obtain ⟨p,hp⟩ := nonempty_interior_of_iUnion_of_closed (fun p => (hk p).isClosed) hcover
  exact hd (compact_interior_forces_finite _ (hk p) hp)
variable {B : Type} [NormedRing B] [NormedAlgebra ℂ B]
def Lines (q : QData B H) : Set (Id B) := {I | I=base q ∨ ∃ v, I=line q v}
theorem base_in_lines (q : QData B H) : base q∈Lines q := Or.inl rfl
theorem line_in_lines (q : QData B H) (v : Sphere H) : line q v∈Lines q := Or.inr ⟨v,rfl⟩
theorem no_countable_local_base (q : QData B H) [CompleteSpace H]
    (hd : ¬FiniteDimensional ℂ H) (hw : WeakSubseq H) (t : TopologicalSpace (Id B))
    (hcompact : ∀ U, @IsOpen _ t U → base q∈U → IsCompact (Excluded q U))
    (hsep : ∀ C : Set B, IsCompact C → @IsOpen _ t (avoid C)) :
    ¬ (@nhdsWithin _ t (base q) (Lines q)).IsCountablyGenerated := by
  letI : TopologicalSpace (Id B) := t
  intro hc
  haveI : (𝓝[Lines q] base q).IsCountablyGenerated := hc
  obtain ⟨S,hS⟩ := (𝓝[Lines q] base q).exists_antitone_basis
  have H (n : ℕ) : ∃ U : Set (Id B), IsOpen U ∧ base q∈U ∧ U∩Lines q⊆S n := by
    have hs : S n∈𝓝[Lines q] base q := hS.1.mem_iff.mpr ⟨n,trivial,subset_rfl⟩
    obtain ⟨V,hV,hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hs
    obtain ⟨U,hUV,hU,hb⟩ := mem_nhds_iff.mp hV
    exact ⟨U,hU,hb,(inter_subset_inter_left _ hUV).trans hsub⟩
  choose U hU hbase hsub using H
  apply sphere_not_compact_cover hd (fun n => Excluded q (U n))
    (fun n => hcompact _ (hU n) (hbase n))
  intro v
  obtain ⟨C,hC,hb,hl⟩ := separation q v
  have hmem : avoid C∈𝓝[Lines q] base q := mem_nhdsWithin_of_mem_nhds ((hsep C hC).mem_nhds hb)
  obtain ⟨n,hn,hN⟩ := hS.1.mem_iff.mp hmem
  refine ⟨n,?_⟩
  intro hv
  exact hl (hN (hsub n ⟨hv,line_in_lines q v⟩))
theorem no_countable_Inf (q : QData B H) [CompleteSpace H] (hd : ¬FiniteDimensional ℂ H)
    (hw : WeakSubseq H) :
    ¬ (@nhdsWithin _ (tauInf B) (base q) (Lines q)).IsCountablyGenerated :=
  no_countable_local_base q hd hw (tauInf B) (fun _ hU hb => excluded_compact q hw hU hb)
    (fun _ hC => avoid_openInf hC)
theorem no_countable_C (q : QData B H) [CompleteSpace H] (hd : ¬FiniteDimensional ℂ H)
    (hw : WeakSubseq H) :
    ¬ (@nhdsWithin _ (tauC B) (base q) (Lines q)).IsCountablyGenerated :=
  no_countable_local_base q hd hw (tauC B) (fun _ hU hb => excluded_compactC q hw hU hb)
    (fun _ hC => avoid_openC hC)
end
end Beckhoff
