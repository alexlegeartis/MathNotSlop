import PathLimit
import Greedy
import LogWeights
namespace Water
open Set Filter
open scoped Topology
noncomputable def branch (α : ℝ) (n : ℕ) : Bool :=
  @decide (WaterGreedy.count (α/Real.log 2) (n+1)=WaterGreedy.count (α/Real.log 2) n+1) (Classical.propDecidable _)
theorem M_branch (α : ℝ) (n : ℕ) :
    M (branch α) n=if WaterGreedy.count (α/Real.log 2) (n+1)=WaterGreedy.count (α/Real.log 2) n+1 then 4 else 2 := by
  classical
  unfold M branch
  simp
theorem branch_forced (α : ℝ) (n : ℕ) (h : WaterGreedy.forced (n+1)) : branch α n=true := by
  unfold branch; simp [(WaterGreedy.steps (α/Real.log 2) n).2 h]
theorem count_le (c : ℝ) (n : ℕ) : WaterGreedy.count c n≤n := by
  induction n with
  | zero=>rfl
  | succ n ih=>rcases (WaterGreedy.steps c n).1 with e|e <;> omega
theorem P_branch (α : ℝ) (n : ℕ) :
    P (branch α) n=2^(n+WaterGreedy.count (α/Real.log 2) n) := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    rw [P,ih,M_branch]
    rcases (WaterGreedy.steps (α/Real.log 2) n).1 with h|h
    · have h' : WaterGreedy.count (α/Real.log 2) (n+1) ≠ WaterGreedy.count (α/Real.log 2) n+1 := by omega
      rw [if_neg h',h,show n+1+WaterGreedy.count (α/Real.log 2) n=(n+WaterGreedy.count (α/Real.log 2) n)+1 by omega,pow_succ]
    · rw [if_pos h,h,show n+1+(WaterGreedy.count (α/Real.log 2) n+1)=(n+WaterGreedy.count (α/Real.log 2) n)+2 by omega, pow_add _ _ 2, pow_add]
      norm_num
theorem P_r (α : ℝ) (n : ℕ) :
    (P (branch α) n:ℝ)*r n=(2:ℝ)^(WaterGreedy.count (α/Real.log 2) n) := by
  rw [P_branch,Nat.cast_pow,Nat.cast_ofNat,pow_add, mul_right_comm,mul_comm ((2:ℝ)^n),r_inv,one_mul]
theorem P_lower (α : ℝ) (n : ℕ) : (2:ℝ)^n≤P (branch α) n := by
  rw [P_branch,Nat.cast_pow,Nat.cast_ofNat]
  exact pow_le_pow_right₀ (by norm_num) (by omega)
theorem P_upper (α : ℝ) (n : ℕ) : (P (branch α) n:ℝ)≤(2:ℝ)^(2*n) := by
  rw [P_branch,Nat.cast_pow,Nat.cast_ofNat]
  exact pow_le_pow_right₀ (by norm_num) (by linarith [count_le (α/Real.log 2) n])
theorem exp_count {α : ℝ} (ha : 0<α) : ∃ A B : ℝ, 0<A ∧ 0<B ∧
    ∀ n : ℕ, A*((n:ℝ)+1)^α≤(P (branch α) n:ℝ)*r n ∧
      (P (branch α) n:ℝ)*r n≤B*((n:ℝ)+1)^α := by
  have hp : 0<Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨C,hC,H⟩:=WaterGreedy.bounded (show 0<α/Real.log 2 by positivity)
  refine ⟨Real.exp (-C*Real.log 2),Real.exp (C*Real.log 2),Real.exp_pos _,Real.exp_pos _,?_⟩
  intro n
  let k := WaterGreedy.count (α/Real.log 2) n
  have e := abs_le.mp (H n)
  unfold WaterGreedy.T at e
  have e1 := mul_le_mul_of_nonneg_right e.1 hp.le
  have e2 := mul_le_mul_of_nonneg_right e.2 hp.le
  have e3 : -C*Real.log 2+α*Real.log ((n:ℝ)+1)≤(k:ℝ)*Real.log 2 := by
    dsimp [k]; field_simp [hp.ne'] at e1
    nlinarith
  have e4 : (k:ℝ)*Real.log 2≤C*Real.log 2+α*Real.log ((n:ℝ)+1) := by
    dsimp [k]; field_simp [hp.ne'] at e2
    nlinarith
  rw [P_r]
  have E : Real.exp ((k:ℝ)*Real.log 2)=(2:ℝ)^k := by rw [Real.exp_nat_mul,Real.exp_log (by norm_num)]
  have F : Real.exp (α*Real.log ((n:ℝ)+1))=((n:ℝ)+1)^α := by
    rw [mul_comm,←Real.rpow_def_of_pos (by positivity)]
  have H1:=Real.exp_monotone e3
  have H2:=Real.exp_monotone e4
  rw [Real.exp_add,F,E] at H1 H2
  exact ⟨H1,H2⟩
theorem log_upper (α : ℝ) (n : ℕ) :
    Real.log ((P (branch α) n:ℝ)+2)≤(2*Real.log 2+Real.log 3)*((n:ℝ)+1) := by
  have hP : 1≤(P (branch α) n:ℝ) := by exact_mod_cast P_pos (branch α) n
  have h := Real.log_le_log (by positivity : 0<(P (branch α) n:ℝ)+2)
    (show (P (branch α) n:ℝ)+2≤3*P (branch α) n by linarith)
  rw [Real.log_mul (by norm_num) (by positivity)] at h
  have H := Real.log_le_log (show 0<(P (branch α) n:ℝ) by exact_mod_cast P_pos _ _) (P_upper α n)
  rw [Real.log_pow,Nat.cast_mul,Nat.cast_ofNat] at H
  nlinarith [Real.log_nonneg (by norm_num : (1:ℝ)≤2),Real.log_nonneg (by norm_num : (1:ℝ)≤3),
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (Real.log_nonneg (by norm_num : (1:ℝ)≤3))]
theorem crit_lower {α : ℝ} (ha : 0<α) :
    ∃ c>0, ∀ n, c≤(P (branch α) n:ℝ)*r n*wlog α (P (branch α) n) := by
  obtain ⟨A,B,hA,hB,H⟩:=exp_count ha
  let C:=2*Real.log 2+Real.log 3
  have hC : 0<C := by dsimp [C]; positivity
  refine ⟨A/C^α,by positivity,?_⟩
  intro n
  have hL : 0<Real.log ((P (branch α) n:ℝ)+2) := lp _
  have hp := Real.rpow_le_rpow hL.le (log_upper α n) ha.le
  rw [show (2*Real.log 2+Real.log 3)*((n:ℝ)+1)=C*((n:ℝ)+1) by rfl,Real.mul_rpow hC.le (by positivity)] at hp
  have hden : 0<(Real.log ((P (branch α) n:ℝ)+2))^α := Real.rpow_pos_of_pos hL _
  have hf : 0<((n:ℝ)+1)^α := by positivity
  unfold wlog
  rw [Real.rpow_neg hL.le,←div_eq_mul_inv]
  apply (div_le_div_iff₀ (by positivity) hden).mpr
  calc
    _ ≤ A*(C^α*((n:ℝ)+1)^α) := mul_le_mul_of_nonneg_left hp hA.le
    _ = (A*((n:ℝ)+1)^α)*C^α := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (H n).1 (by positivity)
theorem cross_level {α d : ℝ} (hd : 0<d) (hd1 : d≤1) :
    ∃ n : ℕ, 1/(P (branch α) (n+1):ℝ)<d ∧ d≤1/(P (branch α) n:ℝ) := by
  have Hr : ∀ᶠ n in atTop,r n<d := r_zero.eventually (gt_mem_nhds hd)
  obtain ⟨n,hn⟩:=Hr.exists
  have H : ∃ n : ℕ, 1/(P (branch α) n:ℝ)<d := by
    refine ⟨n,?_⟩
    have H := one_div_le_one_div_of_le (by positivity : 0<(2:ℝ)^n) (P_lower α n)
    have E : 1/(2:ℝ)^n=r n := by unfold r; rw [div_pow,one_pow]
    rw [E] at H
    exact H.trans_lt hn
  let m:=Nat.find H
  have he : 1/(P (branch α) m:ℝ)<d := Nat.find_spec H
  have hm : 0<m := by
    by_contra! h
    have e:m=0 := by omega
    rw [e,P,Nat.cast_one,div_one] at he
    linarith
  refine ⟨m-1,?_ ,?_⟩
  · rw [Nat.sub_add_cancel hm]; exact he
  · exact le_of_not_gt (Nat.find_min H (by omega : m-1<m))
noncomputable def phi (α d : ℝ) := d*(Real.log (Real.exp 1/d))^α
theorem modulus {α : ℝ} (ha : 0<α) : ∃ C>0, ∀ s t,
    s∈Icc (0:ℝ) 1 → t∈Icc (0:ℝ) 1 → s<t →
    |path (branch α) t-path (branch α) s|≤C*phi α (t-s) := by
  obtain ⟨A,B,hA,hB,H⟩:=exp_count ha
  let c:=Real.log 2
  have hc : 0<c := Real.log_pos (by norm_num)
  have hc1 : c≤1 := by dsimp [c]; linarith [Real.log_le_sub_one_of_pos (by norm_num : 0<(2:ℝ))]
  refine ⟨20*B/c^α,by positivity,?_⟩
  intro s t hs ht hst
  let d:=t-s
  have hd : 0<d := sub_pos.mpr hst
  have hd1 : d≤1 := by dsimp [d]; linarith [hs.1,ht.2]
  obtain ⟨n,hn,hn'⟩:=cross_level (α:=α) hd hd1
  have hp : 0<(P (branch α) n:ℝ) := by exact_mod_cast P_pos _ _
  have hp' : 0<(P (branch α) (n+1):ℝ) := by exact_mod_cast P_pos _ _
  have H1:=path_close (branch α) n hs ht hst.le hn'
  have H2 : 1/(P (branch α) n:ℝ)≤4*d := by
    have he := (div_lt_iff₀ hp').mp hn
    rw [P,Nat.cast_mul] at he
    have hm : (M (branch α) n:ℝ)≤4 := by rcases M_cases (branch α) n with h|h <;> norm_num [h]
    apply (div_le_iff₀ hp).mpr
    nlinarith [mul_le_mul_of_nonneg_right hm (mul_nonneg hd.le hp.le)]
  have hL : Real.log (Real.exp 1/d)≥c*((n:ℝ)+1) := by
    have H3 := Real.log_le_log (by positivity : 0<(2:ℝ)^n) (P_lower α n)
    rw [Real.log_pow] at H3
    have H4 := (le_div_iff₀ hp).mp hn'
    have h5 : (P (branch α) n:ℝ)≤1/d := (le_div_iff₀ hd).mpr (by nlinarith)
    have h6:=Real.log_le_log hp h5
    dsimp [c] at *
    rw [Real.log_div (by positivity) hd.ne',Real.log_exp] 
    rw [Real.log_div one_ne_zero hd.ne',Real.log_one,zero_sub] at h6
    linarith
  have hRpow := Real.rpow_le_rpow (mul_nonneg hc.le (by positivity)) hL ha.le
  rw [Real.mul_rpow hc.le (by positivity)] at hRpow
  have H3 : r n≤B*((n:ℝ)+1)^α/(P (branch α) n:ℝ) := (le_div_iff₀ hp).mpr (by simpa only [mul_comm] using (H n).2)
  change |path (branch α) t-path (branch α) s|≤_
  apply H1.trans
  have H4 : 5*r n≤5*(B*((n:ℝ)+1)^α)*(4*d) := by
    calc
      _ ≤ 5*(B*((n:ℝ)+1)^α/(P (branch α) n:ℝ)) := by gcongr
      _ ≤ _ := by
        rw [div_eq_mul_one_div, ←mul_assoc]
        exact mul_le_mul_of_nonneg_left H2 (by positivity)
  apply H4.trans
  unfold phi
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (show 0<c^α by positivity)).mpr
  nlinarith [mul_le_mul_of_nonneg_right hRpow (mul_nonneg hB.le hd.le)]
end Water
