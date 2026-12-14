import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

open scoped BigOperators
namespace OSP.Erdos827
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def bitWeight (p : ℝ) : Bool → ℝ
  | true => p
  | false => 1-p

def sample (ω : V → Bool) : Finset V := Finset.univ.filter (fun i => ω i = true)

def weight (p : ℝ) (ω : V → Bool) : ℝ := ∏ i, bitWeight p (ω i)

theorem weight_nonneg {p : ℝ} (h0 : 0≤p) (h1 : p≤1) (ω : V → Bool) :
    0≤weight p ω := by
  apply Finset.prod_nonneg
  intro i _
  cases H : ω i
  · simpa [bitWeight,H] using sub_nonneg.mpr h1
  · simpa [bitWeight,H] using h0

theorem exact_subset_expectation (p : ℝ) (S : Finset V) :
    (∑ ω : V → Bool, if S ⊆ sample ω then weight p ω else 0) = p^S.card := by
  classical
  let f (i : V) (b : Bool) := if i∈S ∧ b=false then (0:ℝ) else bitWeight p b
  have H (ω : V → Bool) : (if S ⊆ sample ω then weight p ω else 0) = ∏ i, f i (ω i) := by
    by_cases hg : S ⊆ sample ω
    · rw [if_pos hg]
      apply Finset.prod_congr rfl
      intro i _
      dsimp [f]
      split
      · rename_i hx
        have hi := (Finset.mem_filter.mp (hg hx.1)).2
        simp_all
      · rfl
    · rw [if_neg hg]
      obtain ⟨i,hi,hf⟩ := Finset.not_subset.mp hg
      have hfalse : ω i=false := by cases h : ω i <;> simp_all [sample]
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [f,hi,hfalse]
  have hf (i : V) : (∑ b : Bool, f i b) = if i∈S then p else 1 := by
    by_cases hi : i∈S <;> simp [Fintype.sum_bool,f,hi,bitWeight]
  simp_rw [H]
  rw [← Fintype.prod_sum]
  simp_rw [hf]
  rw [← Finset.prod_filter]
  simp

theorem total_weight (p : ℝ) : (∑ ω : V → Bool, weight p ω) = 1 := by
  simpa using (exact_subset_expectation p (∅ : Finset V))

variable {C : Type*} [DecidableEq C]

def present (U : Finset V) (F : Finset C) (verts : C → Finset V) : ℕ :=
  (F.filter (fun c => verts c ⊆ U)).card

theorem expected_present (p : ℝ) (F : Finset C) (verts : C → Finset V) :
    (∑ ω : V → Bool, weight p ω * (present (sample ω) F verts : ℝ)) =
      ∑ c ∈ F, p^(verts c).card := by
  classical
  have h (ω : V → Bool) :
      weight p ω * (present (sample ω) F verts : ℝ) =
        ∑ c ∈ F, if verts c ⊆ sample ω then weight p ω else 0 := by
    unfold present
    rw [← Finset.sum_filter]
    simp [mul_comm]
  simp_rw [h]
  rw [Finset.sum_comm]
  simp_rw [exact_subset_expectation]

theorem weighted_select (p : ℝ) (hp0 : 0≤p) (hp1 : p≤1)
    (f : (V → Bool) → ℝ) (L : ℝ)
    (h : L ≤ ∑ ω : V → Bool, weight p ω*f ω) :
    ∃ ω : V → Bool, L ≤ f ω := by
  classical
  let T := (Finset.univ : Finset (V → Bool)).image f
  have hT : T.Nonempty := ⟨f (fun _ => false), by simp [T]⟩
  let M := T.max' hT
  have HM : M ∈ T := Finset.max'_mem T hT
  obtain ⟨ω,_,ht⟩ := Finset.mem_image.mp HM
  refine ⟨ω,h.trans ?_⟩
  calc
    _ ≤ ∑ ω' : V → Bool, weight p ω' * f ω := by
      apply Finset.sum_le_sum
      intro ω' _
      rw [ht]
      exact mul_le_mul_of_nonneg_left (Finset.le_max' _ _ (by simp [T])) (weight_nonneg hp0 hp1 ω')
    _ = f ω := by rw [← Finset.sum_mul,total_weight,one_mul]

#print axioms expected_present
#print axioms weighted_select
end
end OSP.Erdos827
