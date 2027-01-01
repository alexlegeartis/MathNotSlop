import CRT

open Finset Nat
open scoped BigOperators
namespace ErdosShift

noncomputable def localMean (s p L r k B : ℕ) : ℝ :=
  ∑ a : Fin B, w s a * condProb p L r k a

theorem localMean_nonneg (s p L r k B : ℕ) : 0 ≤ localMean s p L r k B :=
  Finset.sum_nonneg fun a _ => mul_nonneg (w_nonneg _ _) (condProb_nonneg _ _ _ _ _)

theorem localMean_unassigned (s p r k B : ℕ) (hp : 2≤p) :
    localMean s p 0 r k B ≤ Real.exp (C s/(p:ℝ)^2) := by
  unfold localMean
  simp_rw [condProb_unassigned,mul_one_div]
  exact (local_weight_bound s B p hp).trans (by have := Real.add_one_le_exp (C s/(p:ℝ)^2); linarith)

noncomputable def J (s : ℕ) : ℝ := 1+C s
theorem J_ge_one (s : ℕ) : 1≤J s := by unfold J; have := C_nonneg s; linarith
theorem J_nonneg (s : ℕ) : 0≤J s := (by norm_num : (0:ℝ)≤1).trans (J_ge_one s)

theorem localMean_assigned (s p L r k B : ℕ) (hp : 2≤p) (hL : 0<L) :
    localMean s p L r k B ≤ J s*(L:ℝ)^s := by
  unfold localMean
  rw [Fin.sum_univ_eq_sum_range (fun a : ℕ => w s a*condProb p L r k a)]
  have hmajor : (∑ a ∈ range B,w s a*condProb p L r k a) ≤
      ∑ a ∈ range B,w s a/(p:ℝ)^(a-L) := by
    apply Finset.sum_le_sum
    intro a ha
    rw [← mul_one_div]
    exact mul_le_mul_of_nonneg_left (condProb_le _ _ _ _ _) (w_nonneg _ _)
  apply hmajor.trans
  by_cases hB : B≤L+1
  · have hsub : range B ⊆ range (L+1) := Finset.range_mono hB
    calc
      _ ≤ ∑ a ∈ range (L+1), w s a/(p:ℝ)^(a-L) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun a _ _ => div_nonneg (w_nonneg _ _) (by positivity))
      _ = ∑ a ∈ range (L+1), w s a := by
        apply Finset.sum_congr rfl
        intro a ha
        rw [show a-L=0 by have := Finset.mem_range.mp ha; omega,pow_zero,div_one]
      _ = (L:ℝ)^s := by rw [sum_w, f, max_eq_right (by omega)]
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_right (J_ge_one s) (show 0≤(L:ℝ)^s by positivity)
        simpa using h
  · let T := B-(L+1)
    have he : B=(L+1)+T := by dsimp [T]; omega
    conv_lhs => rw [he]
    rw [Finset.sum_range_add]
    have hfirst : ∑ a ∈ range (L+1), w s a/(p:ℝ)^(a-L) = (L:ℝ)^s := by
      calc
        _ = ∑ a ∈ range (L+1), w s a := by
          apply Finset.sum_congr rfl
          intro a ha
          rw [show a-L=0 by have := Finset.mem_range.mp ha; omega,pow_zero,div_one]
        _ = _ := by rw [sum_w,f,max_eq_right (by omega)]
    rw [hfirst]
    have htail : (∑ a ∈ range T, w s (L+1+a)/(p:ℝ)^((L+1+a)-L)) ≤ (L:ℝ)^s*C s := by
      calc
        _ ≤ ∑ a ∈ range T, (L:ℝ)^s*polyGeo s a := by
          apply Finset.sum_le_sum
          intro a ha
          rw [show L+1+a-L=a+1 by omega, pow_succ]
          have hmax : L+1+a≤L*(a+2) := by
            have ha' : 1≤L := by omega
            nlinarith
          have hw := (w_le_pow s (L+1+a) (by omega)).trans
            (pow_le_pow_left₀ (by positivity : 0≤((L+1+a:ℕ):ℝ)) (by exact_mod_cast hmax : (((L+1+a:ℕ):ℝ)) ≤ ((L*(a+2):ℕ):ℝ)) s)
          have hp0 : 0 < (p:ℝ) := by positivity
          have hinv : (p:ℝ)⁻¹ ≤ 1/2 := by
            rw [← one_div,div_le_iff₀ hp0]
            have h := (show (2:ℝ)≤p by exact_mod_cast hp)
            linarith
          have hh := pow_le_pow_left₀ (show 0≤(p:ℝ)⁻¹ by positivity) hinv a
          have hpp : (p:ℝ)^a ≤ (p:ℝ)^a*(p:ℝ) := by
            have hp1 : 1≤(p:ℝ) := by exact_mod_cast (show 1≤p by omega)
            simpa using mul_le_mul_of_nonneg_left hp1 (show 0≤(p:ℝ)^a by positivity)
          calc
            _ ≤ ((L*(a+2):ℕ):ℝ)^s / ((p:ℝ)^a*(p:ℝ)) := div_le_div_of_nonneg_right hw (by positivity)
            _ ≤ ((L*(a+2):ℕ):ℝ)^s / (p:ℝ)^a := div_le_div_of_nonneg_left (by positivity) (by positivity) hpp
            _ = (L:ℝ)^s * ((a+2:ℕ):ℝ)^s * ((p:ℝ)⁻¹)^a := by rw [Nat.cast_mul,mul_pow,inv_pow]; ring
            _ ≤ _ := by
              rw [polyGeo,← mul_assoc]
              exact mul_le_mul_of_nonneg_left hh (by positivity)
        _ = (L:ℝ)^s*(∑ a ∈ range T, polyGeo s a) := by rw [Finset.mul_sum]
        _ ≤ _ := mul_le_mul_of_nonneg_left ((polyGeo_summable s).sum_le_tsum _ (fun a _ => polyGeo_nonneg s a)) (by positivity)
    unfold J
    nlinarith

theorem condProb_fixed_zero {p L k : ℕ} (hp : p.Prime) (hk : k≠0)
    (hval : k.factorization p<L) (a : ℕ) :
    condProb p L 0 k a = if a≤k.factorization p then 1 else 0 := by
  unfold condProb
  have he : 0 ≡ k [MOD p^min L a] ↔ a≤k.factorization p := by
    have hh : (0 ≡ k [MOD p^min L a]) ↔ k ≡ 0 [MOD p^min L a] := ⟨Nat.ModEq.symm,Nat.ModEq.symm⟩
    rw [hh,Nat.modEq_zero_iff_dvd,hp.pow_dvd_iff_le_factorization hk]
    omega
  by_cases ha : a≤k.factorization p
  · rw [if_pos ha,if_pos (he.mpr ha),show a-L=0 by omega,pow_zero,div_one]
  · rw [if_neg ha,if_neg (fun h => ha (he.mp h))]

theorem localMean_fixed_zero (s p L k B : ℕ) (hp : p.Prime) (hk : k≠0)
    (hval : k.factorization p<L) :
    localMean s p L 0 k B ≤ (f (k.factorization p):ℝ)^s := by
  unfold localMean
  simp_rw [condProb_fixed_zero hp hk hval]
  rw [Fin.sum_univ_eq_sum_range (fun a : ℕ => w s a*(if a≤k.factorization p then 1 else 0))]
  simp_rw [mul_ite,mul_one,mul_zero]
  let V := k.factorization p
  by_cases hv : B≤V+1
  · calc
      _ ≤ ∑ a ∈ range (V+1), if a≤V then w s a else 0 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hv) (fun a _ _ => by split <;> first | exact w_nonneg _ _ | positivity)
      _ = ∑ a ∈ range (V+1), w s a := by
        apply Finset.sum_congr rfl
        intro a ha
        rw [if_pos (by have := Finset.mem_range.mp ha; omega)]
      _ = _ := sum_w _ _
  · have hs : range (V+1) ⊆ range B := Finset.range_mono (by omega)
    rw [← Finset.sum_subset hs (fun a ha hn => if_neg (by simpa using hn))]
    calc
      _ = ∑ a ∈ range (V+1), w s a := by
        apply Finset.sum_congr rfl
        intro a ha
        rw [if_pos (by have := Finset.mem_range.mp ha; omega)]
      _ ≤ _ := (sum_w s V).le

theorem localMean_zero_bound (s p L k B : ℕ) (hp : p.Prime) (hk : k≠0) (hL : 0<L) :
    localMean s p L 0 k B ≤ J s*(f (k.factorization p):ℝ)^s := by
  by_cases hval : k.factorization p<L
  · apply (localMean_fixed_zero s p L k B hp hk hval).trans
    have := mul_le_mul_of_nonneg_right (J_ge_one s) (show 0≤(f (k.factorization p):ℝ)^s by positivity)
    simpa using this
  · apply (localMean_assigned s p L 0 k B hp.two_le hL).trans
    apply mul_le_mul_of_nonneg_left _ (J_nonneg s)
    apply pow_le_pow_left₀ (by positivity)
    exact_mod_cast ((le_of_not_gt hval).trans (le_max_right 1 _))

#print axioms localMean_assigned
#print axioms localMean_fixed_zero
end ErdosShift
