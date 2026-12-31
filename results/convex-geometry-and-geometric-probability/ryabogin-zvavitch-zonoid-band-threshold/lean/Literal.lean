import Faces
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.InnerProductSpace.Dual

noncomputable section
open Set Metric MeasureTheory
open scoped RealInnerProductSpace
namespace RZ
variable {n : ℕ}

def ActualSupport (K : Set (E n)) (h : F n) : Prop :=
  ∀ u : S n, IsGreatest ((fun p : E n => ⟪p,(u : E n)⟫) '' K) (h u)

-- Every nonempty closed convex set with a finite attained support in all
-- unit directions is its Wulff body. Separation and Riesz are existing
-- checked Mathlib theorems, not additional external assumptions.
theorem actual_support_Wulff {K : Set (E n)} {h : F n} (hK : IsClosed K)
    (hc : Convex ℝ K) (hn : K.Nonempty) (hs : ActualSupport K h) : Wulff h = K := by
  apply Subset.antisymm
  · intro p hp
    by_contra hpK
    obtain ⟨f,c,hfc,hcp⟩ := geometric_hahn_banach_closed_point hc hK hpK
    let w : E n := (InnerProductSpace.toDual ℝ (E n)).symm f
    have H (q : E n) : ⟪q,w⟫ = f q := by
      rw [real_inner_comm w q]; exact InnerProductSpace.toDual_symm_apply
    have hw : w ≠ 0 := by
      obtain ⟨q,hq⟩ := hn
      intro h0
      have H1 := H q; have H2 := H p
      rw [h0,inner_zero_right] at H1 H2
      linarith [hfc q hq]
    let u := normalize w hw
    obtain ⟨q,hq,hqu⟩ := (hs u).1
    have Hle := mul_le_mul_of_nonneg_left (hp u) (norm_nonneg w)
    rw [← hqu,inner_normalize_mul p w hw,inner_normalize_mul q w hw,H p,H q] at Hle
    linarith [hfc q hq]
  · intro p hp u; exact (hs u).2 ⟨p,hp,rfl⟩

-- Actual compact convex bodies provide the full support-function model,
-- including continuity and origin symmetry, without a smoothness assumption.
def ActualBody (K : Set (E n)) : Prop := IsCompact K ∧ Convex ℝ K ∧
  (interior K).Nonempty ∧ (∀ p ∈ K, -p ∈ K)

theorem actual_body_bridge {K : Set (E n)} {h : F n} (hk : ActualBody K) (hs : ActualSupport K h) :
    Wulff h = K ∧ Body h ∧ Continuous h ∧ Even h := by
  have hn : K.Nonempty := hk.2.2.1.mono interior_subset
  have he := actual_support_Wulff hk.1.isClosed hk.2.1 hn hs
  have hb : Body h := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · rw [he]; exact hk.1
    · rw [he]; exact hk.2.1
    · rw [he]; exact hk.2.2.1
    · rw [he]; exact hk.2.2.2
    · intro u; obtain ⟨p,hp,hpu⟩ := (hs u).1
      refine ⟨p,hpu,fun v => (hs v).2 ⟨p,hp,rfl⟩⟩
  obtain ⟨q,hq,hmax⟩ := hk.1.exists_isMaxOn hn continuous_norm.continuousOn
  let M : NNReal := ⟨‖q‖,norm_nonneg q⟩
  have hL : LipschitzWith M h := by
    apply LipschitzWith.of_dist_le_mul
    intro u v
    obtain ⟨p,hp,hpu⟩ := (hs u).1
    obtain ⟨a,ha,hav⟩ := (hs v).1
    have hu : ⟪a,(u : E n)⟫ ≤ h u := (hs u).2 ⟨a,ha,rfl⟩
    have hv : ⟪p,(v : E n)⟫ ≤ h v := (hs v).2 ⟨p,hp,rfl⟩
    change |h u-h v| ≤ ‖q‖*dist u v
    rw [abs_le]; constructor
    · have h₁ : h v-h u ≤ ‖a‖ * dist u v := by
        rw [← hav]
        calc
          _ ≤ ⟪a,(v : E n)⟫ - ⟪a,(u : E n)⟫ := by linarith
          _ = ⟪a,(v : E n)-(u : E n)⟫ := by rw [inner_sub_right]
          _ ≤ _ := by rw [dist_comm u v]; exact real_inner_le_norm _ _
      have hn₁ : ‖a‖ ≤ ‖q‖ := hmax ha
      linarith [mul_le_mul_of_nonneg_right hn₁ (dist_nonneg : 0 ≤ dist u v)]
    · have h₁ : h u-h v ≤ ‖p‖ * dist u v := by
        rw [← hpu]
        calc
          _ ≤ ⟪p,(u : E n)⟫ - ⟪p,(v : E n)⟫ := by linarith
          _ = ⟪p,(u : E n)-(v : E n)⟫ := by rw [inner_sub_right]
          _ ≤ _ := real_inner_le_norm _ _
      have hn₁ : ‖p‖ ≤ ‖q‖ := hmax hp
      exact h₁.trans (mul_le_mul_of_nonneg_right hn₁ dist_nonneg)
  have hev : Even h := by
    intro u
    obtain ⟨p,hp,hpu⟩ := (hs u).1
    obtain ⟨q,hq,hqu⟩ := (hs (-u)).1
    have H₁ := (hs (-u)).2 (show ⟪-p,((-u : S n) : E n)⟫ ∈ (fun p : E n => ⟪p,((-u : S n) : E n)⟫) '' K from ⟨-p,hk.2.2.2 p hp,rfl⟩)
    have H₂ := (hs u).2 (show ⟪-q,(u : E n)⟫ ∈ (fun p : E n => ⟪p,(u : E n)⟫) '' K from ⟨-q,hk.2.2.2 q hq,rfl⟩)
    simp [hpu] at H₁
    simp only [coe_neg_sphere,inner_neg_right] at hqu
    simp only [inner_neg_left] at H₂
    exact le_antisymm (by linarith) H₁
  exact ⟨he,hb,hL.continuous,hev⟩

-- Every exposed point of a Wulff body lies on its topological boundary.
theorem face_subset_boundary (h : F n) (u : S n) : Face h u ⊆ frontier (Wulff h) := by
  intro p hp
  obtain ⟨hpW,hpu⟩ := hp
  refine ⟨subset_closure hpW,?_⟩
  intro hi
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hi
  let y : E n := p+(r/2) • (u : E n)
  have hd : dist y p = r/2 := by
    change ‖y-p‖ = _
    have he : y-p = (r/2) • (u : E n) := by dsimp [y]; abel
    simp [he,norm_smul,Real.norm_eq_abs,abs_of_pos (half_pos hr),hr.le]
  have hy : y ∈ Wulff h := interior_subset (hball (by change dist y p < r; rw [hd]; linarith))
  have H := hy u
  simp [y,inner_add_left,real_inner_smul_left,hpu] at H; linarith

end RZ
