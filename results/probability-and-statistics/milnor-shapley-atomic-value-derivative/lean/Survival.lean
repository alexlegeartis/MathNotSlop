import Kernel

namespace MS
open Set
noncomputable section

/-- Worst probability of remaining active after n moves when one player
uses its local policy. K chooses the other player's worst pure action at
every node; arbitrary mixed and history-dependent actions are dominated. -/
def S (P : Param) (s : Bool) : ℕ→ℝ→ℝ
  | 0 => active P
  | n+1 => K P s (S P s n)

theorem S_nonneg (P : Param) (s : Bool) (n : ℕ) (x : ℝ) : 0≤S P s n x := by
  induction n generalizing x with
  | zero => exact active_nonneg P x
  | succ n ih =>
    change 0≤K P s (S P s n) x
    rw [← K_const P s 0 x]
    exact K_mono ih x

theorem S_le_active (P : Param) (s : Bool) (n : ℕ) (x : ℝ) :
    S P s n x≤active P x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    exact (K_mono ih x).trans (K_active_le P s x)

theorem S_succ_le (P : Param) (s : Bool) (n : ℕ) (x : ℝ) :
    S P s (n+1) x≤S P s n x := by
  induction n generalizing x with
  | zero => exact K_active_le P s x
  | succ n ih => exact K_mono ih x

theorem S_anti (P : Param) (s : Bool) (x : ℝ) : Antitone (fun n=>S P s n x) :=
  antitone_nat_of_succ_le (fun n => S_succ_le P s n x)

/-- A telescoping bound on worst survival derived directly from the
conditional squared drift. The induction implements the uniform,
history-independent bound without needing a stationary opponent. -/
theorem potential_survival {P : Param} {γ : ℝ} (hγ : 0<γ) (hgap : GapWitness P γ)
    (s : Bool) (n : ℕ) (x : ℝ) :
    (n:ℝ)*γ^2*S P s n x ≤ U P s x := by
  induction n generalizing x with
  | zero => simpa using (U_bounds P s x).1
  | succ n ih =>
    have hK := K_mono (P:=P) (s:=s)
      (f:=fun y => (n:ℝ)*γ^2*S P s n y) (g:=U P s) ih x
    rw [K_smul _ _ (by positivity)] at hK
    change (n:ℝ)*γ^2*S P s (n+1) x ≤ K P s (U P s) x at hK
    have hh := hK.trans (K_drift hγ hgap s x)
    have hA := mul_le_mul_of_nonneg_left (S_le_active P s (n+1) x) (sq_nonneg γ)
    rw [Nat.cast_succ]
    nlinarith

theorem S_half_at {P : Param} {γ : ℝ} (hγ : 0<γ) (hgap : GapWitness P γ)
    (m : ℕ) (hm : 2≤(m:ℝ)*γ^2) (s : Bool) (x : ℝ) :
    S P s m x ≤ (1/2)*active P x := by
  by_cases hx : Interior P x
  · have hs := S_nonneg P s m x
    have h1 := mul_le_mul_of_nonneg_right hm hs
    have h2 := potential_survival hγ hgap s m x
    have h3 := (U_bounds P s x).2
    rw [active,if_pos hx]
    linarith
  · have h := S_le_active P s m x
    rw [active,if_neg hx] at h ⊢
    linarith

theorem S_add_half (P : Param) (s : Bool) (m : ℕ)
    (hm : ∀ x, S P s m x≤(1/2)*active P x) (n : ℕ) (x : ℝ) :
    S P s (m+n) x≤(1/2)*S P s n x := by
  induction n generalizing x with
  | zero => simpa [S] using hm x
  | succ n ih =>
    change K P s (S P s (m+n)) x≤(1/2)*K P s (S P s n) x
    have hh := K_mono (P:=P) (s:=s) ih x
    rw [K_smul _ _ (by norm_num)] at hh
    exact hh

theorem S_blocks (P : Param) (s : Bool) (m : ℕ)
    (hm : ∀ x, S P s m x≤(1/2)*active P x) (k : ℕ) (x : ℝ) :
    S P s (k*m) x≤(1/2:ℝ)^k*active P x := by
  induction k with
  | zero => simp [S]
  | succ k ih =>
    rw [Nat.succ_mul,Nat.add_comm]
    calc
      _ ≤ (1/2:ℝ)*S P s (k*m) x := S_add_half P s m hm (k*m) x
      _ ≤ (1/2:ℝ)*((1/2:ℝ)^k*active P x) := mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = _ := by rw [pow_succ]; ring

theorem S_geometric {P : Param} {γ : ℝ} (hγ : 0<γ) (hgap : GapWitness P γ)
    (m : ℕ) (hm : 2≤(m:ℝ)*γ^2) (s : Bool) (n : ℕ) (x : ℝ) :
    S P s n x≤(1/2:ℝ)^(n/m)*active P x :=
  (S_anti P s x (Nat.div_mul_le_self n m)).trans
    (S_blocks P s m (S_half_at hγ hgap m hm s) (n/m) x)

theorem geometric_survival (P : Param) :
    ∃ m : ℕ, 0<m ∧ ∀ s n x, S P s n x≤(1/2:ℝ)^(n/m)*active P x := by
  obtain ⟨γ,hγ,hgap⟩ := three_gaps P
  obtain ⟨m,hm⟩ := exists_nat_gt (2/γ^2)
  have hg : 0<γ^2 := by positivity
  have hm' : 2<(m:ℝ)*γ^2 := (div_lt_iff₀ hg).mp hm
  have hn : 0<m := by
    by_contra hn
    have he : m=0 := by omega
    rw [he,Nat.cast_zero,zero_mul] at hm'
    norm_num at hm'
  exact ⟨m,hn,fun s n x => S_geometric hγ hgap m hm'.le s n x⟩

/-- Exact error of finite zero-continuation values is dominated by the
worst survival probability under the maximizing local policy. -/
theorem error_le_S (P : Param) (n : ℕ) (x : ℝ) :
    w P x-v P n x≤S P true n x := by
  induction n generalizing x with
  | zero =>
    change w P x-base P x≤active P x
    by_cases hx : Interior P x
    · have hxr := not_le_of_gt hx.2
      rw [active,if_pos hx,base,if_neg hxr,sub_zero]
      exact (w_profile P).le_one x
    · by_cases hl : x≤0
      · have hR : ¬ P.R≤x := by linarith [P.R_pos]
        rw [(w_profile P).low x hl,base,if_neg hR,sub_zero,active,if_neg hx]
      · have hR : P.R≤x := le_of_not_gt (fun h => hx ⟨lt_of_not_ge hl,h⟩)
        rw [(w_profile P).high x hR,base,if_pos hR,sub_self,active,if_neg hx]
  | succ n ih =>
    by_cases hx : Interior P x
    · let q := colP (A (v P n) x) (B P (v P n) x) (F P (v P n) x)
      have hq := col_mem (B_le_A (P:=P) (v_profile P n).mono x)
        (F_le_A (P:=P) (v_profile P n).mono x)
      have hv : E P true q (v P n) x=v P (n+1) x := by
        change evalStep P (localP P true x) q (v P n) x=T P (v P n) x
        rw [evalStep,if_pos hx,T_inside _ _ hx]
        exact col_value (B_le_A (P:=P) (v_profile P n).mono x)
          (F_le_A (P:=P) (v_profile P n).mono x) _
      have hdiff : E P true q (fun y=>w P y-v P n y) x=w P x-v P (n+1) x := by
        rw [E_sub,E_w,hv]
      rw [← hdiff]
      exact (E_mono hq ih x).trans (E_le_K P true q hq _ x)
    · have h0 := S_nonneg P true (n+1) x
      by_cases hl : x≤0
      · rw [(w_profile P).low x hl,(v_profile P (n+1)).low x hl,sub_self]
        exact h0
      · have hr : P.R≤x := le_of_not_gt (fun h => hx ⟨lt_of_not_ge hl,h⟩)
        rw [(w_profile P).high x hr,(v_profile P (n+1)).high x hr,sub_self]
        exact h0

theorem uniform_geometric_error (P : Param) :
    ∃ m : ℕ, 0<m ∧
      (∀ s n x, S P s n x≤(1/2:ℝ)^(n/m)*active P x) ∧
      ∀ n x, 0≤w P x-v P n x ∧ w P x-v P n x≤(1/2:ℝ)^(n/m) := by
  obtain ⟨m,hm,hS⟩ := geometric_survival P
  refine ⟨m,hm,hS,?_⟩
  intro n x
  refine ⟨sub_nonneg.mpr (v_le_w P n x),?_⟩
  exact ((error_le_S P n x).trans (hS true n x)).trans
    (by simpa using (mul_le_mul_of_nonneg_left (active_le_one P x)
      (show 0≤(1/2:ℝ)^(n/m) by positivity)))

end
end MS
