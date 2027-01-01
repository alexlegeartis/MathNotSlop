import HolDisk
import Mathlib.Analysis.Convex.Uniform
open Set
namespace BK
noncomputable section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
def modSet (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] (t : ℝ) : Set ℝ :=
  {δ | ∃ u v : X, ‖u‖ ≤ 1 ∧ ‖v‖ ≤ 1 ∧ t ≤ ‖u-v‖ ∧ δ = 1-‖mid u v‖}
def modulus (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] (t : ℝ) : ℝ :=
  sInf (modSet X t)
lemma mod_bdd (t : ℝ) : BddBelow (modSet X t) := by
  refine ⟨0,?_⟩
  rintro y ⟨u,v,hu,hv,ht,rfl⟩
  rw [norm_mid]
  linarith [norm_add_le u v]

lemma mod_witness [Nontrivial X] {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    t/2 ∈ modSet X t := by
  obtain ⟨e,he⟩ := exists_norm_ne_zero X
  have hn : 0 < ‖e‖ := lt_of_le_of_ne (norm_nonneg _) he.symm
  let u := (↑(‖e‖⁻¹):ℂ) • e
  have hu : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hn.le),inv_mul_cancel₀ hn.ne']
  let v := (↑(1-t):ℂ) • u
  have hv : ‖v‖ = 1-t := by
    dsimp [v]
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht'.le),hu,mul_one]
  have hsub : u-v = (↑t:ℂ) • u := by
    change u - (↑(1-t):ℂ) • u = (↑t:ℂ) • u
    calc
      _ = (1:ℂ) • u - (↑(1-t):ℂ) • u := by rw [one_smul]
      _ = _ := by
        rw [← sub_smul]
        congr 1
        push_cast
        ring
  have hsum : u+v = (↑(2-t):ℂ) • u := by
    change u + (↑(1-t):ℂ) • u = (↑(2-t):ℂ) • u
    calc
      _ = (1:ℂ) • u + (↑(1-t):ℂ) • u := by rw [one_smul]
      _ = _ := by
        rw [← add_smul]
        congr 1
        push_cast
        ring
  have hd : ‖u-v‖ = t := by
    rw [hsub,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.le,hu,mul_one]
  have hm : ‖mid u v‖ = (2-t)/2 := by
    rw [norm_mid,hsum,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0 ≤ 2-t),hu,mul_one]
  exact ⟨u,v,hu.le,by linarith,hd.ge,by linarith⟩

lemma mod_pos_le [Nontrivial X] [UniformConvexSpace X] {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    0 < modulus X t ∧ modulus X t ≤ t/2 := by
  have hw := mod_witness (X:=X) ht ht'
  haveI : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ ℂ X
  obtain ⟨δ,hδ,h⟩ := exists_forall_closed_ball_dist_add_le_two_sub X ht
  have hl : δ/2 ≤ modulus X t := by
    refine le_csInf ⟨_,hw⟩ ?_
    rintro y ⟨u,v,hu,hv,hs,rfl⟩
    rw [norm_mid]
    linarith [h hu hv hs]
  exact ⟨(div_pos hδ zero_lt_two).trans_le hl, csInf_le (mod_bdd t) hw⟩

/-- The nonzero-space modulus is positive throughout its full domain. -/
lemma mod_pos_all [Nontrivial X] [UniformConvexSpace X] {t : ℝ} (ht : 0 < t) (ht' : t ≤ 2) :
    0 < modulus X t := by
  obtain ⟨e,he⟩ := exists_norm_ne_zero X
  have hn : 0 < ‖e‖ := lt_of_le_of_ne (norm_nonneg _) he.symm
  let u := (↑(‖e‖⁻¹):ℂ) • e
  have hu : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hn.le),inv_mul_cancel₀ hn.ne']
  have huv : ‖u-(-u)‖ = 2 := by
    rw [sub_neg_eq_add,← two_smul ℂ u,norm_smul,hu,mul_one]
    norm_num
  have hmid : mid u (-u) = 0 := by simp [mid]
  have hw : (modSet X t).Nonempty :=
    ⟨1,u,-u,hu.le,by rw [norm_neg,hu],by rw [huv]; exact ht',by simp [hmid]⟩
  letI : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ ℂ X
  obtain ⟨δ,hδ,h⟩ := exists_forall_closed_ball_dist_add_le_two_sub X ht
  have hl : δ/2 ≤ modulus X t := by
    refine le_csInf hw ?_
    rintro y ⟨u,v,hu,hv,hs,rfl⟩
    rw [norm_mid]
    linarith [h hu hv hs]
  exact (div_pos hδ zero_lt_two).trans_le hl

lemma mod_bound {t : ℝ} {u v : X} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (ht : t ≤ ‖u-v‖) : ‖mid u v‖ ≤ 1-modulus X t := by
  have hh : modulus X t ≤ 1-‖mid u v‖ :=
    csInf_le (mod_bdd t) ⟨u,v,hu,hv,ht,rfl⟩
  linarith
#print axioms mod_pos_all
#print axioms mod_pos_le
#print axioms mod_bound
end
end BK
