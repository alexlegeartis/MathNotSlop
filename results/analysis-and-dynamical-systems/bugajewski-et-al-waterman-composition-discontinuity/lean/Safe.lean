import Digits
namespace Water
open Set Filter Finset
open scoped Topology
noncomputable section
open Classical
def safe (m : ℕ) : ℕ→ℕ→Prop
  | 0,_=>True
  | n+1,q=>safe m n (q/2) ∧ (K mark (n+1)<m ∨ 5*K mark (n+1)≤8*stat mark 0 (n+1) q)
theorem safe_good {m n q : ℕ} (hm : 0<m) (hs : safe m n q) :
    K mark n<m ∨ 5*K mark n≤8*stat mark 0 n q := by
  cases n
  · exact Or.inl hm
  · exact hs.2
theorem safe_parent {m n q : ℕ} (hs : safe m (n+1) q) : safe m n (q/2) := hs.1

theorem safe_extend {m n q : ℕ} (hm0 : 0<m) (hm : m≤K mark n) (hs : safe m n q) :
    safe m (n+1) (2*q) := by
  refine ⟨by simpa using hs,Or.inr ?_⟩
  have H := (safe_good hm0 hs).resolve_left (not_lt.mpr hm)
  rw [show 2*q=2*q+0 by omega,stat_child mark 0 n q 0 (by decide),K]
  cases h:mark n <;> simp [h] <;> omega
noncomputable def bad (m n q : ℕ) : ℝ := if safe m n q then 0 else 1
noncomputable def badNow (n q : ℕ) : ℝ := if 8*stat mark 0 n q<5*K mark n then 1 else 0
noncomputable def goodNow (n q : ℕ) : ℝ := if 5*K mark n≤8*stat mark 0 n q then 1 else 0
theorem badNow_bound (b : ℕ→Bool) (hb : ∀ i,mark i=true→b i=true) (n : ℕ) :
    avg b n (badNow n)≤cB^(K mark n) := by
  have hz:=WaterTail.constants.1
  have hz0 : 0<WaterTail.z := by linarith
  calc
    _ ≤ avg b n (fun q=>((WaterTail.z^3)^(K mark n))⁻¹*WaterTail.z^(8*stat mark 1 n q)) := by
      apply avg_mono
      intro q hq
      unfold badNow
      split_ifs with h
      · have he : 3*K mark n≤8*stat mark 1 n q := by
          have H:=stat_sum mark n q
          omega
        rw [←div_eq_inv_mul,←pow_mul,le_div_iff₀ (by positivity),one_mul]
        exact pow_le_pow_right₀ hz.le he
      · positivity
    _ = _ := by
      rw [avg_smul,biased_moment b hb]
      unfold cB
      rw [div_pow,div_eq_mul_inv,mul_comm]
theorem goodNow_bound (n : ℕ) : avg uniform n (goodNow n)≤cU^(K mark n) := by
  have hz:=WaterTail.constants.1
  have hz0 : 0<WaterTail.z := by linarith
  calc
    _ ≤ avg uniform n (fun q=>((WaterTail.z^5)^(K mark n))⁻¹*WaterTail.z^(8*stat mark 0 n q)) := by
      apply avg_mono
      intro q hq
      unfold goodNow
      split_ifs with h
      · rw [←div_eq_inv_mul,←pow_mul,le_div_iff₀ (by positivity),one_mul]
        exact pow_le_pow_right₀ hz.le h
      · positivity
    _ = _ := by
      rw [avg_smul,uniform_moment]
      unfold cU
      rw [div_pow,div_eq_mul_inv,mul_comm]
theorem bad_step_unmarked {m n q : ℕ} (hm : 0<m) (h : mark n=false) :
    bad m (n+1) q≤bad m n (q/2) := by
  classical
  by_cases hs : safe m n (q/2)
  · have hg:=safe_good hm hs
    have H : safe m (n+1) q := by
      refine ⟨hs,?_⟩
      rw [K,stat,h]
      simpa using hg
    simp [bad,hs,H]
  · unfold bad; simp [safe,hs]
theorem bad_step_all {m n q : ℕ} :
    bad m (n+1) q≤bad m n (q/2)+ if m≤K mark (n+1) then badNow (n+1) q else 0 := by
  classical
  unfold bad badNow
  by_cases h : safe m n (q/2)
  · by_cases hm : m≤K mark (n+1)
    · by_cases hh : 5*K mark (n+1)≤8*stat mark 0 (n+1) q
      · simp [safe,h,hm,hh,not_lt.mpr hm,not_lt.mpr hh]
      · simp [safe,h,hm,hh,not_lt.mpr hm,lt_of_not_ge hh]
    · simp [safe,h,hm,lt_of_not_ge hm]
  · simp [safe,h]
    split_ifs <;> norm_num
theorem bad_total (b : ℕ→Bool) (hb : ∀ i,mark i=true→b i=true) {m : ℕ} (hm : 0<m) (n : ℕ) :
    avg b n (bad m n)≤cB^m/(1-cB) := by
  apply WaterTail.tail cB cB_bounds.1 cB_bounds.2 m (K mark) (fun n=>avg b n (bad m n)) (by simp [avg,P,lo,node,bad,safe]) rfl _ n
  intro i
  cases h:mark i
  · left
    refine ⟨by simp [K,h],?_⟩
    calc
      _ ≤ avg b (i+1) (fun q=>bad m i (q/2)) := avg_mono b _ (fun _ _=>bad_step_unmarked hm h)
      _ = _ := avg_parent b i _
  · right
    refine ⟨by simp [K,h],?_⟩
    have H := avg_mono b (i+1) (f:=bad m (i+1)) (g:=fun q=>bad m i (q/2)+if m≤K mark (i+1) then badNow (i+1) q else 0) (fun _ _=>bad_step_all)
    rw [avg_add,avg_parent] at H
    simp [K,h] at H
    by_cases hh : m≤K mark i+1
    · simp only [hh,if_true] at H ⊢
      have hh' := badNow_bound b hb (i+1)
      simp [K,h] at hh'
      exact H.trans (add_le_add_right hh' _)
    · simpa [hh,avg_const] using H
theorem good_frac (b : ℕ→Bool) (hb : ∀ i,mark i=true→b i=true) {m : ℕ}
    (hm : 0<m) (hc : cB^m/(1-cB)<1/100) (n : ℕ) :
    99/100≤avg b n (fun q=>if safe m n q then (1:ℝ) else 0) := by
  classical
  have H := bad_total b hb hm n
  have E : avg b n (fun q=>if safe m n q then (1:ℝ) else 0)+avg b n (bad m n)=1 := by
    rw [←avg_add]
    have h : (fun q=>(if safe m n q then (1:ℝ) else 0)+bad m n q)=fun _=>1 := by
      funext q; unfold bad; split_ifs <;> norm_num
    rw [h,avg_const]
  linarith
end
end Water
