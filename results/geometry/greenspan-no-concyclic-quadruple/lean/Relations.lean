import Base
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

open scoped BigOperators
namespace Greenspan
def dependence {n : ℕ} (p : Fin n → Pt) (w : Fin n → ℝ) : Prop :=
  (∑ i, w i)=0 ∧ (∑ i, w i • p i)=0
def Concyclic {n : ℕ} (p : Fin n → Pt) : Prop :=
  Coplanar ℝ (Set.range p) ∧ ∃ c : Pt, ∃ r : ℝ, ∀ i, sqNorm (p i-c)=r^2
lemma not_indep_iff {n : ℕ} (p : Fin n → Pt) :
    ¬ AffineIndependent ℝ p ↔ ∃ w, dependence p w ∧ w ≠ 0 := by
  classical
  rw [affineIndependent_iff_of_fintype]
  constructor
  · intro hn
    by_contra hh
    apply hn
    intro w hw hv i
    have hr : dependence p w := ⟨hw, by rwa [Finset.weightedVSub_eq_linear_combination _ hw] at hv⟩
    have hz : w = 0 := by
      by_contra he
      exact hh ⟨w,hr,he⟩
    rw [hz]; rfl
  · rintro ⟨w,⟨hw,hv⟩,hne⟩ h
    apply hne
    funext i
    apply h w hw
    rwa [Finset.weightedVSub_eq_linear_combination _ hw]
lemma collinear_iff_dep (p : Fin 3 → Pt) :
    Collinear ℝ (Set.range p) ↔ ∃ w, dependence p w ∧ w ≠ 0 := by
  rw [collinear_iff_not_affineIndependent,not_indep_iff]
lemma coplanar_dep (p : Fin 4 → Pt) (h : Coplanar ℝ (Set.range p)) :
    ∃ w, dependence p w ∧ w ≠ 0 := by
  apply (not_indep_iff p).1
  apply (finrank_vectorSpan_le_iff_not_affineIndependent ℝ p (Fintype.card_fin 4)).1
  exact h.finrank_le_two
lemma dep_fst {n : ℕ} {p : Fin n → Pt} {w : Fin n → ℝ} (h : dependence p w) :
    (∑ i, w i • (p i).1) = 0 := by
  have hh := congrArg (LinearMap.fst ℝ ℂ ℝ) h.2
  simpa only [map_sum,map_smul,LinearMap.fst_apply,map_zero] using hh
lemma dep_snd {n : ℕ} {p : Fin n → Pt} {w : Fin n → ℝ} (h : dependence p w) :
    (∑ i, w i * (p i).2) = 0 := by
  have hh := congrArg (LinearMap.snd ℝ ℂ ℝ) h.2
  simpa only [map_sum,map_smul,LinearMap.snd_apply,map_zero,smul_eq_mul] using hh
lemma dep_re {n : ℕ} {p : Fin n → Pt} {w : Fin n → ℝ} (h : dependence p w) :
    (∑ i, w i * (p i).1.re) = 0 := by
  have hh := congrArg Complex.reCLM (dep_fst h)
  simpa only [map_sum,map_smul,Complex.reCLM_apply,map_zero,smul_eq_mul] using hh
lemma dep_im {n : ℕ} {p : Fin n → Pt} {w : Fin n → ℝ} (h : dependence p w) :
    (∑ i, w i * (p i).1.im) = 0 := by
  have hh := congrArg Complex.imCLM (dep_fst h)
  simpa only [map_sum,map_smul,Complex.imCLM_apply,map_zero,smul_eq_mul] using hh

lemma dist_expand (p c : Pt) :
    sqNorm (p-c) = sqNorm p+sqNorm c -
      2*(p.1.re*c.1.re+p.1.im*c.1.im+p.2*c.2) := by
  simp only [sqNorm,Prod.fst_sub,Prod.snd_sub,Complex.sq_norm,Complex.normSq_apply,
    Complex.sub_re,Complex.sub_im]
  ring
lemma sphere_moment {n : ℕ} {p : Fin n → Pt} {w : Fin n → ℝ}
    (h : dependence p w) (c : Pt) (r : ℝ) (hr : ∀ i, sqNorm (p i-c)=r^2) :
    (∑ i, w i * sqNorm (p i)) = 0 := by
  have hh : (∑ i, w i * (sqNorm (p i-c))) = 0 := by
    simp_rw [hr, ← Finset.sum_mul,h.1,zero_mul]
  have he : (∑ i, w i * (sqNorm (p i-c))) =
    (∑ i, w i * sqNorm (p i)) + (∑ i, w i)*sqNorm c -
       2*((∑ i, w i*(p i).1.re)*c.1.re+(∑ i, w i*(p i).1.im)*c.1.im+
       (∑ i, w i*(p i).2)*c.2) := by
    simp_rw [dist_expand]
    simp only [Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  simpa [he,h.1,dep_re h,dep_im h,dep_snd h] using hh
lemma of_concyclic (p : Fin 4 → Pt) (h : Concyclic p) :
    ∃ w, dependence p w ∧ w ≠ 0 ∧ (∑ i, w i * sqNorm (p i)) = 0 := by
  obtain ⟨w,hw,hn⟩ := coplanar_dep p h.1
  obtain ⟨c,r,hr⟩ := h.2
  exact ⟨w,hw,hn,sphere_moment hw c r hr⟩
end Greenspan
