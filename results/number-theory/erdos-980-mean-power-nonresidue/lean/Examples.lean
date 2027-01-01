import FinalMean

namespace Erd980
open Finset Filter
open scoped Topology BigOperators

lemma discr_dvd_four {m : ℕ} (hm : 0<m) (h : discr m ∣ 4) : m=1 := by
  have hle : m≤4 := Nat.le_of_dvd (by decide) ((divides_discr m).trans h)
  interval_cases m <;> first | rfl | norm_num [discr] at h

lemma squarefreeProduct_zero (q : Fin j → ℕ) : squarefreeProduct q 0=1 := by
  simp [squarefreeProduct,ZMod.val_zero]

lemma allowed_four_iff {q : Fin j → ℕ} (hq : ∀ i,(q i).Prime) (hinj : Function.Injective q) (b : Binary j) :
    AllowedBinary 4 q b ↔ b=0 := by
  constructor
  · intro hb
    have he := discr_dvd_four (squarefreeProduct_pos hq b) hb
    funext i
    apply ZMod.val_injective 2
    rw [← squarefreeProduct_factorization hq hinj b,he]
    simp
  · rintro rfl
    simp [AllowedBinary,squarefreeProduct_zero,discr]

lemma relation_count_four (d : ℕ) {q : Fin j → ℕ} (hq : ∀ i,(q i).Prime) (hinj : Function.Injective q) :
    relationCount 4 d q=1 := by
  classical
  unfold relationCount
  split
  · rfl
  · letI : Unique {b : Binary j // AllowedBinary 4 q b} :=
      { default := ⟨0,(allowed_four_iff hq hinj 0).mpr rfl⟩
        uniq := fun b => Subtype.ext ((allowed_four_iff hq hinj b.val).mp b.property) }
    exact Nat.card_unique

/-- The example M=4 has no nontrivial allowed quadratic squareclass. -/
lemma B_four (a d j : ℕ) : B 4 a d j = 1/(2*(d:ℝ)^j) := by
  unfold B tailDensity
  have hp : ∀ i : Fin j, (primeSeq i).Prime := fun i=>primeSeq_prime i
  have hi : Function.Injective (fun i : Fin j => primeSeq i) := fun _ _ h=>Fin.ext (primeSeq_strictMono.injective h)
  rw [if_pos (Or.inr (fun b hb => by
    rw [(allowed_four_iff hp hi b).mp hb,squarefreeProduct_zero]
    simp [quadChar,discr]))]
  rw [relation_count_four d hp hi]
  norm_num [show Nat.totient 4=2 by decide]

/-- The joint quadratic obstruction in the example with bases three and seven. -/
theorem joint_squareclass_21 (C : QuadraticConductorPrior) {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 42) :
    positiveRoot ((21:ℕ):ℚ) 2 ∈ cyclo ξ ∧
    positiveRoot ((3:ℕ):ℚ) 2 ∉ cyclo ξ ∧ positiveRoot ((7:ℕ):ℚ) 2 ∉ cyclo ξ := by
  have h3 : Squarefree (3:ℕ) := Prime.squarefree (Nat.prime_iff.mp (by decide))
  have h7 : Squarefree (7:ℕ) := Prime.squarefree (Nat.prime_iff.mp (by decide))
  have h21 : Squarefree (21:ℕ) := (Nat.squarefree_mul (by decide : Nat.Coprime 3 7)).mpr ⟨h3,h7⟩
  rw [C 42 (by decide) ξ hξ 21 (by decide) h21,C 42 (by decide) ξ hξ 3 (by decide) h3,
    C 42 (by decide) ξ hξ 7 (by decide) h7]
  decide

lemma explicit_four_series (a d : ℕ) (hd : d≠0) :
    explicitConstant 4 a d 1 = ((d:ℝ)-1)/2 * (∑' j, (primeSeq j:ℝ)/(d:ℝ)^(j+1)) := by
  have hd' : (d:ℝ)≠0 := by exact_mod_cast hd
  unfold explicitConstant
  rw [← tsum_mul_left]
  congr 1
  funext j
  rw [B_four,B_four,Real.rpow_one,pow_succ]
  field_simp [hd']
  <;> ring

/-- The extra contribution from the reduced class 3 modulo 4 is explicit. -/
theorem exact_C_four : exactTotalConstant 4 1 =
    1/2*(3*(∑' j, (primeSeq j:ℝ)/4^(j+1)) + (∑' j, (primeSeq j:ℝ)/2^(j+1))) := by
  have hclasses : reducedClasses 4 = {1,3} := by decide
  unfold exactTotalConstant
  rw [hclasses,Finset.sum_insert (by decide : 1 ∉ ({3}:Finset ℕ)),Finset.sum_singleton]
  have h1 : classDegree 4 1=4 := by decide
  have h3 : classDegree 4 3=2 := by decide
  unfold exactClassConstant
  rw [h1,h3,if_pos (by decide : 1<4),if_pos (by decide : 1<2),explicit_four_series 1 4 (by decide),explicit_four_series 3 2 (by decide)]
  push_cast
  ring

end Erd980
