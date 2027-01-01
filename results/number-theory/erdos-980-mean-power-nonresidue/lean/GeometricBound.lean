import ExplicitMean
import Mathlib.Data.Nat.PrimeFin

namespace Erd980

open Finset Filter
open scoped Topology BigOperators

variable {j : ℕ}

lemma allowed_support {M : ℕ} {q : Fin j → ℕ} {b : Binary j}
    (hb : AllowedBinary M q b) (i : Fin j) (hi : ¬q i ∣ M) : b i=0 := by
  rcases binary_eq_zero_or_one (b i) with h|h
  · exact h
  · exfalso
    have hdvd : q i ∣ squarefreeProduct q b := by
      unfold squarefreeProduct
      apply dvd_trans _ (Finset.dvd_prod_of_mem _ (mem_univ i))
      simp [h,ZMod.val_one]
    exact hi (hdvd.trans ((divides_discr _).trans hb))

/-- The selected nonzero binary coordinates can only lie among primes dividing M.
The injection records those coordinates as binary functions on the distinct prime factors. -/
lemma binary_count_bound {M : ℕ} (hM : M≠0) {q : Fin j → ℕ} (hq : ∀ i,(q i).Prime)
    (hinj : Function.Injective q) : Nat.card {b : Binary j // AllowedBinary M q b} ≤ 2^M.primeFactors.card := by
  classical
  let f : {b : Binary j // AllowedBinary M q b} → (M.primeFactors → ZMod 2) := fun b p =>
    if h : ∃ i, q i=p.val then b.val (Classical.choose h) else 0
  have hf : Function.Injective f := by
    intro b c h
    apply Subtype.ext
    funext i
    by_cases hi : q i ∣ M
    · let p : M.primeFactors := ⟨q i,Nat.mem_primeFactors.mpr ⟨hq i,hi,hM⟩⟩
      have he : ∃ l, q l=p.val := ⟨i,rfl⟩
      have heq : Classical.choose he = i := hinj (Classical.choose_spec he)
      have hh := congrFun h p
      change (if h : ∃ l,q l=p.val then b.val (Classical.choose h) else 0) =
        (if h : ∃ l,q l=p.val then c.val (Classical.choose h) else 0) at hh
      rw [dif_pos he,dif_pos he,heq] at hh
      exact hh
    · rw [allowed_support b.property i hi,allowed_support c.property i hi]
  calc
   _ ≤ Nat.card (M.primeFactors → ZMod 2) := Nat.card_le_card_of_injective f hf
   _ = 2^M.primeFactors.card := by rw [Nat.card_fun,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,ZMod.card,Fintype.card_coe]

lemma relation_count_bound {M d : ℕ} (hM : M≠0) {q : Fin j → ℕ} (hq : ∀ i,(q i).Prime)
    (hinj : Function.Injective q) : relationCount M d q ≤ 2^M.primeFactors.card := by
  unfold relationCount
  split
  · exact Nat.one_le_pow _ _ (by decide)
  · exact binary_count_bound hM hq hinj

/-- The exact geometric upper bound B_j ≤ 2^ω(M)/(φ(M)d^j). -/
theorem tail_geometric_bound {M a d : ℕ} (hM : M≠0) {q : Fin j → ℕ} (hq : ∀ i,(q i).Prime)
    (hinj : Function.Injective q) :
    0 ≤ tailDensity M a d q ∧ tailDensity M a d q ≤ (2:ℝ)^M.primeFactors.card /
      ((Nat.totient M:ℝ)*(d:ℝ)^j) := by
  unfold tailDensity
  split
  · exact ⟨by positivity,div_le_div_of_nonneg_right (by exact_mod_cast relation_count_bound (d:=d) hM hq hinj) (by positivity)⟩
  · exact ⟨le_rfl,by positivity⟩

lemma B_geometric {M a d : ℕ} (hM : M≠0) (j : ℕ) : 0 ≤ B M a d j ∧
    B M a d j ≤ (2:ℝ)^M.primeFactors.card / ((Nat.totient M:ℝ)*(d:ℝ)^j) :=
  tail_geometric_bound hM (fun i : Fin j => primeSeq_prime i) (fun _ _ h => Fin.ext (primeSeq_strictMono.injective h))

/-- The B_j go to zero geometrically, as required for telescoping normalization. -/
lemma B_tendsto_zero {M a d : ℕ} (hM : M≠0) (hd : 1<d) : Tendsto (B M a d) atTop (𝓝 0) := by
  have hφ : (Nat.totient M:ℝ)≠0 := by exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hM)).ne'
  have hd' : (1:ℝ)<d := by exact_mod_cast hd
  have hpow : Tendsto (fun j : ℕ => (d:ℝ)^j) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt hd'
  have hi := hpow.inv_tendsto_atTop.const_mul ((2:ℝ)^M.primeFactors.card / (Nat.totient M:ℝ))
  have hlim : Tendsto (fun j : ℕ => (2:ℝ)^M.primeFactors.card / ((Nat.totient M:ℝ)*(d:ℝ)^j)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hi.congr (fun j => by simp only [Pi.inv_apply,div_eq_mul_inv,mul_inv_rev]; ac_rfl)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun j => (B_geometric hM j).1) (fun j => (B_geometric hM j).2)

end Erd980
