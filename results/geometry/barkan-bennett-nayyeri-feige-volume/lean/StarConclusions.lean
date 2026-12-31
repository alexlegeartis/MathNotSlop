import StarVolumes
import Extension
namespace BBN
open Set Finset
open scoped BigOperators

theorem two_pow_gt (d : Nat) (hd : 2≤d) : d+1<2^d := by
  induction d,hd using Nat.le_induction with
  | base => decide
  | succ n hn ih => rw [pow_succ]; omega

theorem star_replacement_sum (d : Nat) (hd : 0<d) :
    (∑ i : Fin (d+1), IV d (replacement d i))=(d+1:ℝ)/(Nat.factorial d:ℝ) := by
  simp [star_replacement_IV d hd]
  ring

theorem star_ratio (d : Nat) (hd : 0<d) :
    IV d (leaf d)/(∑ i : Fin (d+1), IV d (replacement d i)) =
     Real.sqrt (2^d/(d+1:ℝ)) := by
  rw [star_leaf_IV d hd,star_replacement_sum d hd,leafValue]
  have hk : (0:ℝ)<(d+1:ℝ) := by positivity
  have hf : 0<(Nat.factorial d:ℝ) := factorial_pos d
  have he : Real.sqrt ((d+1:ℝ)*2^d)/(d+1:ℝ)=Real.sqrt (2^d/(d+1:ℝ)) := by
    apply (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    rw [div_pow,Real.sq_sqrt (by positivity : 0≤(d+1:ℝ)*2^d),Real.sq_sqrt (by positivity : 0≤2^d/(d+1:ℝ))]
    field_simp
  rw [←he]
  field_simp

theorem star_weak_failure (d : Nat) (hd : 2≤d) :
    (∑ i : Fin (d+1), IV d (replacement d i)) < IV d (leaf d) := by
  have hd' : 0<d := by omega
  have H := star_ratio d hd'
  have hsum : 0<∑ i : Fin (d+1), IV d (replacement d i) := by
    rw [star_replacement_sum d hd']; positivity
  apply (one_lt_div hsum).mp
  rw [H]
  have h : (d+1:ℝ)<2^d := by exact_mod_cast two_pow_gt d hd
  have h' : (1:ℝ)<2^d/(d+1:ℝ) := (lt_div_iff₀ (by positivity)).mpr (by simpa using h)
  have he := Real.sq_sqrt (by positivity : 0≤2^d/(d+1:ℝ))
  exact (sq_lt_sq₀ (by norm_num : (0:ℝ)≤1) (Real.sqrt_nonneg _)).mp (by rw [he]; norm_num; exact h')

theorem star_sharp_ratio (d : Nat) (hd : 0<d) :
    IV d (leaf d)=L d^d*AV d (leaf d) := by
  rw [star_leaf_IV d hd,star_global_AV d hd,leafValue,globalValue,←mul_div_assoc]
  congr 1
  have hd' : (0:ℝ)<d := by exact_mod_cast hd
  have hk : (0:ℝ)<(d+1:ℝ) := by positivity
  have hl : 0≤L d := Real.sqrt_nonneg _
  apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (pow_nonneg hl _) (Real.sqrt_nonneg _))).mp
  rw [Real.sq_sqrt (by positivity : 0≤(d+1:ℝ)*2^d),mul_pow,Real.sq_sqrt (by positivity :
      0≤(d+1:ℝ)*((d+1:ℝ)/(d:ℝ))^d),←pow_mul,Nat.mul_comm d 2,pow_mul,L_sq d hd]
  rw [show (2*(d:ℝ)/(d+1:ℝ))^d*((d+1:ℝ)*((d+1:ℝ)/(d:ℝ))^d) =
      (d+1:ℝ)*((2*(d:ℝ)/(d+1:ℝ)) * ((d+1:ℝ)/(d:ℝ)))^d by rw [mul_pow]; ring]
  congr 2
  field_simp

theorem star_global_pos (d : Nat) (hd : 0<d) : 0<AV d (leaf d) := by
  rw [star_global_AV d hd,globalValue]
  have hd' : (0:ℝ)<d := by exact_mod_cast hd
  positivity

-- The old ambient space is exactly the leaf set, with the inherited metric.
def leafRangeTuple (d : Nat) : Fin (d+1)→Set.range (leaf d) :=
  fun i=>⟨leaf d i,⟨i,rfl⟩⟩

theorem star_sharp_actual_extension (d : Nat) (hd : 0<d) :
    AV d (leafRangeTuple d)=L d^d*AV d (leaf d) ∧
    0<AV d (leaf d) ∧
    (none : Star d)∉Set.range (Subtype.val : Set.range (leaf d)→Star d) ∧
    (∀ x : Star d, x=none ∨ x∈Set.range (Subtype.val : Set.range (leaf d)→Star d)) := by
  have H := IV_eq_AV_range hd (leaf d)
  change IV d (leaf d)=AV d (leafRangeTuple d) at H
  refine ⟨H.symm.trans (star_sharp_ratio d hd),star_global_pos d hd,?_,?_⟩
  · rintro ⟨⟨x,⟨i,hi⟩⟩,hz⟩
    change x=none at hz
    rw [hz] at hi
    cases hi
  · intro x
    cases x with
    | none => exact Or.inl rfl
    | some i => exact Or.inr ⟨⟨some i,⟨i,rfl⟩⟩,rfl⟩

-- A factor smaller than L^d fails even on the base equal to the vertex set.
theorem star_constant_sharp (d : Nat) (hd : 0<d) (C : ℝ) (hC : C<L d^d) :
    C*AV d (leaf d)<AV d (leafRangeTuple d) := by
  rw [(star_sharp_actual_extension d hd).1]
  exact mul_lt_mul_of_pos_right hC (star_global_pos d hd)

#print axioms star_weak_failure
#print axioms star_sharp_actual_extension
#print axioms star_constant_sharp
end BBN
