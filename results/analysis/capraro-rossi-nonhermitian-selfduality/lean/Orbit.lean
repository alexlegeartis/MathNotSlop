import Core
namespace Radius269
open Set Complex
open scoped ComplexConjugate Topology
def Stable (A : Set V) : Prop :=
  (∀ c : ℂ, ‖c‖ ≤ 1 → ∀ x ∈ A, c • x ∈ A) ∧ MapsTo J A A ∧ MapsTo C A A
def PairBound (A : Set V) : Prop := ∀ x ∈ A, ∀ y ∈ A, ‖form x y‖ ≤ 1
def ocore (x : V) (i : Fin 4) : V :=
  if i.val=0 then x else if i.val=1 then J x else if i.val=2 then C x else J (C x)
def orbit (x : V) : Set V := {y | ∃ i : Fin 4, ∃ c : ℂ, ‖c‖ ≤ 1 ∧ y=c • ocore x i}
lemma orbit_mem (x : V) : x ∈ orbit x := ⟨0,1,by simp,by simp [ocore]⟩
lemma orb_J (x : V) : MapsTo J (orbit x) (orbit x) := by
  rintro a ⟨i,c,hc,rfl⟩
  rw [J_smul]
  fin_cases i
  · exact ⟨1,c,hc,by simp [ocore]⟩
  · exact ⟨0,-c,by simpa using hc,by simp [ocore,J_J,smul_neg,neg_smul]⟩
  · exact ⟨3,c,hc,by simp [ocore]⟩
  · exact ⟨2,-c,by simpa using hc,by simp [ocore,J_J,smul_neg,neg_smul]⟩
lemma orb_C (x : V) : MapsTo C (orbit x) (orbit x) := by
  rintro a ⟨i,c,hc,rfl⟩
  rw [C_smul]
  fin_cases i
  · exact ⟨2,conj c,by simpa using hc,by simp [ocore]⟩
  · exact ⟨3,conj c,by simpa using hc,by simp [ocore,C_J]⟩
  · exact ⟨0,conj c,by simpa using hc,by simp [ocore,C_C]⟩
  · exact ⟨1,conj c,by simpa using hc,by simp [ocore,C_J,C_C]⟩
lemma orb_stable (x : V) : Stable (orbit x) := by
  refine ⟨?_,orb_J x,orb_C x⟩
  intro c hc y hy
  obtain ⟨i,b,hb,rfl⟩ := hy
  refine ⟨i,c*b,?_,by rw [smul_smul]⟩
  rw [norm_mul]
  exact (mul_le_mul hc hb (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
lemma norm_smul1_form (c : ℂ) (x y : V) : ‖form (c • x) y‖ = ‖c‖*‖form x y‖ := by
  rw [form_smul1,norm_mul,Complex.norm_conj]
lemma norm_smul2_form (c : ℂ) (x y : V) : ‖form x (c • y)‖ = ‖c‖*‖form x y‖ := by rw [form_smul2,norm_mul]
lemma unit_mul_le {a r : ℝ} (ha : a ≤ 1) (hr : 0 ≤ r) : a*r ≤ r :=
  (mul_le_mul_of_nonneg_right ha hr).trans_eq (one_mul _)
lemma orbit_left {A : Set V} (ha : Stable A) (x : V) (q : ℝ)
    (hx : ∀ y ∈ A, ‖form x y‖ ≤ q) :
    ∀ a ∈ orbit x, ∀ y ∈ A, ‖form a y‖ ≤ q := by
  rintro a ⟨i,c,hc,rfl⟩ y hy
  rw [norm_smul1_form]
  apply (unit_mul_le hc (norm_nonneg _)).trans
  fin_cases i
  · simpa [ocore] using hx y hy
  · simp only [ocore]; norm_num
    rw [norm_J1]; exact hx _ (ha.2.1 hy)
  · simp only [ocore]; norm_num
    rw [norm_C1]; exact hx _ (ha.2.2 hy)
  · simp only [ocore]; norm_num
    rw [norm_J1,norm_C1]; exact hx _ (ha.2.2 (ha.2.1 hy))
lemma orbit_self (x : V) : ∀ a ∈ orbit x, ∀ y ∈ orbit x, ‖form a y‖ ≤ ‖form x x‖ := by
  apply orbit_left (orb_stable x)
  rintro y ⟨i,c,hc,rfl⟩
  rw [norm_smul2_form]
  apply (unit_mul_le hc (norm_nonneg _)).trans
  fin_cases i
  · simp [ocore]
  · simp [ocore,form_J_self]
  · exact (norm_form_C_self x).trans (sq_le_form x)
  · exact (norm_form_JC_self x).trans (sq_le_form x)
lemma orbit_cross {A : Set V} (ha : Stable A) {x : V}
    (hx : ∀ y ∈ A, ‖form x y‖ ≤ 1) :
    (∀ a ∈ orbit x, ∀ y ∈ A, ‖form a y‖ ≤ 1) ∧
    ∀ a ∈ orbit x, ∀ y ∈ A, ‖form y a‖ ≤ 1 := by
  have H := orbit_left ha x 1 hx
  refine ⟨H,?_⟩
  intro a ha' y hy
  rw [form_swap,norm_neg,Complex.norm_conj]
  exact H _ (orb_J _ ha') _ hy
lemma stable_union {A B : Set V} (ha : Stable A) (hb : Stable B) : Stable (A ∪ B) := by
  refine ⟨?_,?_,?_⟩
  · intro c hc x hx
    rcases hx with hx|hx
    · exact Or.inl (ha.1 c hc _ hx)
    · exact Or.inr (hb.1 c hc _ hx)
  · rintro x (hx|hx)
    · exact Or.inl (ha.2.1 hx)
    · exact Or.inr (hb.2.1 hx)
  · rintro x (hx|hx)
    · exact Or.inl (ha.2.2 hx)
    · exact Or.inr (hb.2.2 hx)
lemma stable_sUnion {A : Set (Set V)} (ha : ∀ B∈A, Stable B) : Stable (⋃₀ A) := by
  refine ⟨?_,?_,?_⟩
  · intro c hc x hx
    obtain ⟨B,hB,hx⟩ := mem_sUnion.mp hx
    exact mem_sUnion.mpr ⟨B,hB,(ha B hB).1 c hc x hx⟩
  · intro x hx
    obtain ⟨B,hB,hx⟩ := mem_sUnion.mp hx
    exact mem_sUnion.mpr ⟨B,hB,(ha B hB).2.1 hx⟩
  · intro x hx
    obtain ⟨B,hB,hx⟩ := mem_sUnion.mp hx
    exact mem_sUnion.mpr ⟨B,hB,(ha B hB).2.2 hx⟩
end Radius269
