import MomentEuler

open scoped BigOperators
namespace ErdosMultiplicity
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1500000

theorem conditional_cut_moment_euler (D L a j : ℕ) (hL : 0<L) (hLT : L∣D.factorial)
    (hj : j≤D.factorial) :
    let T := D.factorial
    let U := (Finset.range T).filter fun y => y ≡ a [MOD L]
    (L:ℝ) * (∑ y∈U, (divisorProfile D (y+T-j):ℝ)^2) ≤ (T:ℝ) *
      ∏ p : T.primeFactors, ∑ c : Fin (T.factorization p.1),
        eulerFactor L (a-j+(j-a)) p.1 (fromChoice c.1) := by
  classical
  let T := D.factorial
  let U := (Finset.range T).filter fun y => y ≡ a [MOD L]
  let u := a-j+(j-a)
  let A := (Finset.range (T+1)).filter (fun d => Powerful d ∧ d∣T)
  let B := A.filter (fun d => L.gcd d∣u)
  have he (d : ℕ) : (a ≡ j [MOD L.gcd d]) ↔ L.gcd d∣u := modEq_iff_dvd_gap _ _ _
  have hT : 0<T := Nat.factorial_pos D
  have H := conditional_cut_moment_finite D L a j hL hLT hj
  have H' : (∑ y∈U, (divisorProfile D (y+T-j):ℝ)^2) ≤
      ∑ d∈B, (momentWeight d d : ℝ) * ((T/(L.lcm d):ℕ):ℝ) := by
    have H0 : (∑ y∈U, (divisorProfile D (y+T-j):ℝ)^2) ≤
       ∑ d ∈ (Finset.range (T+1)).filter (fun d => Powerful d ∧ d∣T ∧ a ≡ j [MOD L.gcd d]), (momentWeight d d : ℝ) * ((T/(L.lcm d):ℕ):ℝ) := by
      exact_mod_cast H
    simpa only [B,A,Finset.filter_filter,he,and_assoc] using H0
  change _ ≤ (T:ℝ) * ∏ p : T.primeFactors, ∑ c : Fin (T.factorization p.1),
    eulerFactor L u p.1 (fromChoice c.1)
  apply (mul_le_mul_of_nonneg_left H' (by positivity)).trans
  rw [←weighted_powerful_euler T hT (fun p k => eulerFactor L u p k),Finset.mul_sum,Finset.mul_sum]
  change _ ≤ ∑ d : {j // j∈A}, (T:ℝ) * ∏ p : T.primeFactors, eulerFactor L u p.1 (d.1.factorization p.1)
  rw [←Finset.attach_eq_univ]
  have HS : (∑ d ∈ A.attach, (T:ℝ) * ∏ p : T.primeFactors, eulerFactor L u p.1 ((d:ℕ).factorization p.1)) =
      ∑ d ∈ A.attach, (T:ℝ) * (if L.gcd d.1∣u then (momentWeight d.1 d.1:ℝ)*(L:ℝ)/(L.lcm d.1:ℝ) else 0) := by
    apply Finset.sum_congr rfl
    intro d _
    obtain ⟨_,hp,hdt⟩ := Finset.mem_filter.mp d.2
    rw [divisor_euler_factor hT hL (powerful_pos hp) hLT hdt]
  rw [HS]
  rw [show (∑ d ∈ A.attach, (T:ℝ) * (if L.gcd d.1∣u then (momentWeight d.1 d.1:ℝ)*(L:ℝ)/(L.lcm d.1:ℝ) else 0)) =
      ∑ d ∈ A, (T:ℝ) * (if L.gcd d∣u then (momentWeight d d:ℝ)*(L:ℝ)/(L.lcm d:ℝ) else 0) from
        Finset.sum_attach A (fun d => (T:ℝ) * (if L.gcd d∣u then (momentWeight d d:ℝ)*(L:ℝ)/(L.lcm d:ℝ) else 0))]
  simp_rw [mul_ite,mul_zero]
  rw [←Finset.sum_filter]
  change (∑ d ∈ B, (L:ℝ) * ((momentWeight d d : ℝ) * ((T / L.lcm d : ℕ) : ℝ))) ≤
      ∑ d ∈ B, (T:ℝ) * ((momentWeight d d:ℝ)*(L:ℝ)/(L.lcm d:ℝ))
  apply Finset.sum_le_sum
  intro d hd
  obtain ⟨hdA,_⟩ := Finset.mem_filter.mp hd
  obtain ⟨_,hp,hdt⟩ := Finset.mem_filter.mp hdA
  have hpos : (0:ℝ)<L.lcm d := by exact_mod_cast Nat.lcm_pos hL (powerful_pos hp)
  have hDvd : L.lcm d∣T := Nat.lcm_dvd hLT hdt
  have hr : ((T/L.lcm d:ℕ):ℝ)*(L.lcm d:ℝ)=T := by exact_mod_cast Nat.div_mul_cancel hDvd
  apply le_of_eq
  rw [←mul_div_assoc]
  apply (eq_div_iff hpos.ne').mpr
  rw [←hr]
  ring

#print axioms conditional_cut_moment_euler
end ErdosMultiplicity
