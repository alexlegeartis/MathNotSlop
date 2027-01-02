import Model
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Group.Subgroup.Finite
namespace StringIP
open Matrix Finset
open scoped Classical
noncomputable section
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]
local instance (U : Subgroup G) : Fintype U := Fintype.ofFinite U
def L (g:G) : Matrix G G ℝ := fun i j=>if i=g*j then 1 else 0
def P (U:Subgroup G) : Matrix G G ℝ :=
  (Nat.card U:ℝ)⁻¹ • ∑ h:U,L (h:G)
lemma card_posR (U:Subgroup G) : 0<(Nat.card U:ℝ) := by
  exact_mod_cast Nat.card_pos (α:=U)
lemma mul_eq_iff (i j h:G) : i=h*j ↔ h=i*j⁻¹ := by
  constructor
  · intro E; rw [E,mul_assoc,mul_inv_cancel,mul_one]
  · intro E; rw [E,mul_assoc,inv_mul_cancel,mul_one]
lemma indicator_sub (U : Subgroup G) (g:G) :
    (∑ h:U, if (h:G)=g then (1:ℝ) else 0) = if g∈U then 1 else 0 := by
  classical
  by_cases hg:g∈U
  · rw [if_pos hg]
    rw [Finset.sum_eq_single (⟨g,hg⟩:U)]
    · simp
    · intro h _ hne; exact if_neg (fun E=>hne (Subtype.ext E))
    · simp
  · rw [if_neg hg]
    apply Finset.sum_eq_zero
    intro h _
    have E : (h:G)≠g := by intro e; exact hg (e ▸ h.2)
    exact if_neg E
lemma P_apply (U:Subgroup G) (i j:G) :
    P U i j = if i*j⁻¹∈U then (Nat.card U:ℝ)⁻¹ else 0 := by
  classical
  rw [P,Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul]
  have E (h:U) : L (h:G) i j = if (h:G)=i*j⁻¹ then 1 else 0 := by
    unfold L
    by_cases H : (h:G)=i*j⁻¹
    · have E := (mul_eq_iff i j (h:G)).mpr H
      rw [if_pos E,if_pos H]
    · have E : i≠(h:G)*j := mt (mul_eq_iff i j (h:G)).mp H
      rw [if_neg E,if_neg H]
  simp_rw [E,indicator_sub]
  split_ifs <;> simp
lemma inverse_mem_iff (U:Subgroup G) (i j:G) :
    (i*j⁻¹∈U) ↔ (j*i⁻¹∈U) := by
  have E : (i*j⁻¹)⁻¹=j*i⁻¹ := by simp
  rw [←E,U.inv_mem_iff]
lemma P_transpose (U:Subgroup G) : (P U)ᵀ=P U := by
  ext i j; rw [Matrix.transpose_apply,P_apply,P_apply,inverse_mem_iff U j i]
lemma row_card (U:Subgroup G) (i:G) :
    (∑ j:G, if i*j⁻¹∈U then (1:ℝ) else 0) = Nat.card U := by
  classical
  let e : G ≃ G := (Equiv.inv G).trans (Equiv.mulLeft i)
  have E := Equiv.sum_comp e (fun x : G => if x∈U then (1:ℝ) else 0)
  change (∑ j:G, if i*j⁻¹∈U then (1:ℝ) else 0) = ∑ x:G, if x∈U then (1:ℝ) else 0 at E
  rw [E,←Finset.sum_filter]
  rw [Finset.sum_const, nsmul_eq_mul,mul_one]
  congr 1
  rw [Nat.card_eq_fintype_card]
  exact (Fintype.card_of_subtype _ (fun x=>by simp)).symm
lemma L_mulVec (g:G) (v:G→ℝ) (i:G) :
    (L g).mulVec v i = v (g⁻¹*i) := by
  unfold Matrix.mulVec dotProduct L
  rw [Finset.sum_eq_single (g⁻¹*i)]
  · simp
  · intro j _ hj
    have H : i≠g*j := by
      intro E; apply hj; rw [E,←mul_assoc,inv_mul_cancel,one_mul]
    change (if i=g*j then (1:ℝ) else 0)*v j=0
    rw [if_neg H,zero_mul]
  · simp
lemma L_one : L (1:G)=1 := by ext i j; simp [L,Matrix.one_apply]
lemma L_transpose (g:G) : (L g)ᵀ=L g⁻¹ := by
  ext i j
  simp only [Matrix.transpose_apply,L]
  congr 1
  apply propext
  constructor
  · intro h; rw [h,←mul_assoc,inv_mul_cancel,one_mul]
  · intro h; rw [h,←mul_assoc,mul_inv_cancel,one_mul]
end
end StringIP
