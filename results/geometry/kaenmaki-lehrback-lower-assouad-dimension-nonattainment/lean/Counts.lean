import Tree
import Mathlib.Analysis.SpecialFunctions.Pow.Real
namespace LowerAssouad
open scoped BigOperators
noncomputable section

def component (n : ℕ) : State → Prop
  | .full => True
  | .low m r _ => m=n ∧ r≤n
  | .spine _ => False

def potential (rate : ℝ) : State → ℝ
  | .low _ r _ => min 1 ((3/rate)^r*(2/rate))
  | _ => 1

theorem pot_upper (rate : ℝ) (s : State) : potential rate s≤1 := by cases s <;> simp [potential]

theorem pot_lower {rate : ℝ} (hrate : 0<rate) (hrate3 : rate≤3) (s : State) :
    (2/3 : ℝ) ≤ potential rate s := by
  cases s with
  | spine => norm_num [potential]
  | full => norm_num [potential]
  | low n r c =>
    have H : 1≤3/rate := (le_div_iff₀ hrate).mpr (by linarith)
    have H2 : (2/3 : ℝ)≤2/rate := (div_le_div_iff₀ (by norm_num) hrate).mpr (by linarith)
    have Hp : 1≤(3/rate)^r := one_le_pow₀ H
    simp only [potential,le_min_iff]
    constructor
    · norm_num
    · exact H2.trans (le_mul_of_one_le_left (by positivity) Hp)

theorem pot_start {rate : ℝ} (hrate : 0<rate) {n : ℕ}
    (hn : rate^(n+1)≤2*(3:ℝ)^n) (c : Bool) :
    potential rate (.low n n c)=1 := by
  unfold potential
  apply min_eq_left
  rw [div_pow,div_mul_div_comm,← pow_succ]
  apply (le_div_iff₀ (by positivity : 0<rate^(n+1))).mpr
  linarith

theorem component_step (n : ℕ) (s : State) (hs : component n s) (a : Digit) :
    component n (step s a) := by
  cases s with
  | full => trivial
  | spine h => exact False.elim hs
  | low m r c =>
    obtain ⟨he,hr⟩ := hs
    subst m
    cases r with
    | zero => simp [step]; split <;> simp [component]
    | succ r => simp [step,component]; omega

theorem pot_step {rate : ℝ} (hrate : 0<rate) (hrate3 : rate≤3) {n : ℕ}
    (hn : rate^(n+1)≤2*(3:ℝ)^n) (s : State) (hs : component n s) :
    rate*potential rate s ≤ ∑ a∈children s,potential rate (step s a) := by
  cases s with
  | spine h => exact False.elim hs
  | full => simpa [potential,step,children] using hrate3
  | low m r c =>
    obtain ⟨he,hr⟩ := hs
    subst m
    cases r with
    | zero =>
      have h (a : Digit) : potential rate (step (.low n 0 c) a)=1 := by
        simp only [step]
        split
        · rfl
        · exact pot_start hrate hn _
      simp only [h,Finset.sum_const,children]
      have H : rate*min 1 (2/rate) ≤ 2 := by
        calc
          _ ≤ rate*(2/rate) := mul_le_mul_of_nonneg_left (min_le_right _ _) hrate.le
          _ = _ := by field_simp
      simpa [potential] using H
    | succ r =>
      have h (a : Digit) :
          potential rate (step (.low n (r+1) c) a)=min 1 ((3/rate)^r*(2/rate)) := rfl
      have hsum : (∑ a∈children (.low n (r+1) c),potential rate (step (.low n (r+1) c) a)) =
          3*min 1 ((3/rate)^r*(2/rate)) := by
        simp_rw [h]
        simp [children]
      rw [hsum]
      change rate*min 1 ((3/rate)^(r+1)*(2/rate)) ≤ 3*min 1 ((3/rate)^r*(2/rate))
      let x : ℝ := (3/rate)^r*(2/rate)
      have he : (3/rate)^(r+1)*(2/rate)=(3/rate)*x := by rw [pow_succ]; dsimp [x]; ring
      rw [he]
      by_cases hx : x≤1
      · rw [min_eq_right hx]
        calc
          _ ≤ rate*((3/rate)*x) := mul_le_mul_of_nonneg_left (min_le_right _ _) hrate.le
          _ = _ := by field_simp
      · rw [min_eq_left (le_of_not_ge hx)]
        calc
          _ ≤ rate*1 := mul_le_mul_of_nonneg_left (min_le_left _ _) hrate.le
          _ ≤ _ := by linarith

theorem N_component_bound {rate : ℝ} (hrate : 0<rate) (hrate3 : rate≤3) {n : ℕ}
    (hn : rate^(n+1)≤2*(3:ℝ)^n) (s : State) (hs : component n s) (L : ℕ) :
    potential rate s*rate^L≤(N s L : ℝ) := by
  induction L generalizing s with
  | zero => simpa using pot_upper rate s
  | succ L ih =>
    rw [N_succ,Nat.cast_sum,pow_succ]
    calc
      _ = (rate*potential rate s)*rate^L := by ring
      _ ≤ (∑ a∈children s,potential rate (step s a))*rate^L :=
        mul_le_mul_of_nonneg_right (pot_step hrate hrate3 hn s hs) (by positivity)
      _ = ∑ a∈children s,potential rate (step s a)*rate^L := Finset.sum_mul _ _ _
      _ ≤ _ := Finset.sum_le_sum fun a _ => ih _ (component_step n s hs a)

theorem N_component_lower {rate : ℝ} (hrate : 0<rate) (hrate3 : rate≤3) {n : ℕ}
    (hn : rate^(n+1)≤2*(3:ℝ)^n) (s : State) (hs : component n s) (L : ℕ) :
    (2/3 : ℝ)*rate^L≤(N s L : ℝ) :=
  (mul_le_mul_of_nonneg_right (pot_lower hrate hrate3 s) (by positivity)).trans
    (N_component_bound hrate hrate3 hn s hs L)

theorem large_threshold {rate : ℝ} (hrate : 0<rate) (hrate3 : rate<3) :
    ∃ n₀ : ℕ, ∀ n≥n₀, rate^(n+1)≤2*(3:ℝ)^n := by
  have hx : 0<rate/3 := by positivity
  have hx1 : rate/3<1 := (div_lt_one (by norm_num)).mpr hrate3
  obtain ⟨n₀,hn₀⟩ : ∃ n₀ : ℕ, (rate/3)^n₀ < 2/rate :=
    exists_pow_lt_of_lt_one (by positivity) hx1
  refine ⟨n₀,fun n hn => ?_⟩
  have hh : (rate/3)^n≤(rate/3)^n₀ := pow_le_pow_of_le_one hx.le hx1.le hn
  have hh' := hh.trans (le_of_lt hn₀)
  rw [div_pow,div_le_div_iff₀ (by positivity) hrate] at hh'
  simpa [pow_succ,mul_comm] using hh'

theorem N_after_full {rate : ℝ} (hrate1 : 1≤rate) (hrate3 : rate≤3) (s : State)
    {v : Word} (hv : valid s v) (hfull : walk s v=.full)
    {B : ℕ} (hB : v.length≤B) (L : ℕ) :
    rate^L/(3:ℝ)^B≤(N s L : ℝ) := by
  by_cases hL : v.length≤L
  · have he := N_extension hv (L-v.length)
    rw [hfull,N_full,Nat.add_sub_of_le hL] at he
    have he' : (3:ℝ)^(L-v.length)≤(N s L : ℝ) := by exact_mod_cast he
    apply le_trans ?_ he'
    apply (div_le_iff₀ (by positivity)).mpr
    calc
      rate^L = rate^(L-v.length)*rate^v.length := by rw [← pow_add,Nat.sub_add_cancel hL]
      _ ≤ (3:ℝ)^(L-v.length)*3^B := by
        apply mul_le_mul
        · exact pow_le_pow_left₀ (by linarith) hrate3 _
        · exact (pow_le_pow_left₀ (by linarith) hrate3 _).trans (pow_le_pow_right₀ (by norm_num) hB)
        · positivity
        · positivity
  · have hp : (1:ℝ)≤N s L := by exact_mod_cast (N_pos s L)
    apply le_trans ?_ hp
    apply (div_le_iff₀ (by positivity)).mpr
    simpa using (pow_le_pow_left₀ (by linarith) hrate3 L).trans
      (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤3) (by omega : L≤B))

theorem uniform_count {rate : ℝ} (hrate1 : 1≤rate) (hrate3 : rate<3) :
    ∃ c : ℝ, 0<c ∧ ∀ s : State, legal s → ∀ L : ℕ, c*rate^L≤(N s L : ℝ) := by
  have hrate : 0<rate := by linarith
  obtain ⟨n₀,H⟩ := large_threshold hrate hrate3
  let B := 2*(n₀+1)
  let c : ℝ := min (1/(3:ℝ)^B) ((2/3)/rate^(n₀+1))
  have hc : 0<c := lt_min (by positivity) (by positivity)
  have hc1 : c≤1/(3:ℝ)^B := min_le_left _ _
  have hc2 : c≤(2/3)/rate^(n₀+1) := min_le_right _ _
  have hc3 : c≤2/3 := hc2.trans (div_le_self (by positivity) (one_le_pow₀ hrate1))
  refine ⟨c,hc,?_⟩
  intro s hs L
  cases s with
  | full =>
    rw [N_full,Nat.cast_pow,Nat.cast_ofNat]
    calc
      _ ≤ 1*rate^L := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ _ := by simpa using pow_le_pow_left₀ (by linarith) hrate3.le L
  | low n r b =>
    have hr : r≤n := hs
    by_cases hn : n₀≤n
    · exact (mul_le_mul_of_nonneg_right hc3 (by positivity)).trans
        (N_component_lower hrate hrate3.le (H n hn) (.low n r b) ⟨rfl,hr⟩ L)
    · obtain ⟨v,hv,hlen,hfull⟩ := escape_exists n r b hr
      have hh := N_after_full hrate1 hrate3.le _ hv hfull (B:=B) (by dsimp [B]; omega) L
      calc
        _ ≤ (1/(3:ℝ)^B)*rate^L := mul_le_mul_of_nonneg_right hc1 (by positivity)
        _ = _ := by ring
        _ ≤ _ := hh
  | spine h =>
    let k := n₀-h
    let v : Word := List.replicate k 0 ++ [1]
    have he := enter_spine h k
    have hv : valid (.spine h) v := he.1
    have hw : walk (.spine h) v=.low (h+k) (h+k) true := he.2
    have hvlen : v.length=k+1 := by simp [v]
    have hk : k≤n₀ := by dsimp [k]; omega
    have hg : n₀≤h+k := by dsimp [k]; omega
    by_cases hL : v.length≤L
    · have hN := N_extension hv (L-v.length)
      rw [hw,Nat.add_sub_of_le hL] at hN
      have hN' : (N (.low (h+k) (h+k) true) (L-v.length) : ℝ)≤N (.spine h) L := by exact_mod_cast hN
      have hlower := N_component_lower hrate hrate3.le (H (h+k) hg)
        (.low (h+k) (h+k) true) ⟨rfl,le_rfl⟩ (L-v.length)
      apply le_trans ?_ (hlower.trans hN')
      have hpow : rate^v.length≤rate^(n₀+1) := pow_le_pow_right₀ hrate1 (by omega)
      have hmul : c*rate^v.length≤2/3 := by
        calc
          _ ≤ ((2/3)/rate^(n₀+1))*rate^v.length := mul_le_mul_of_nonneg_right hc2 (by positivity)
          _ ≤ ((2/3)/rate^(n₀+1))*rate^(n₀+1) := mul_le_mul_of_nonneg_left hpow (by positivity)
          _ = _ := by field_simp
      have heq : rate^L=rate^(L-v.length)*rate^v.length := by rw [← pow_add,Nat.sub_add_cancel hL]
      calc
        _ = (c*rate^v.length)*rate^(L-v.length) := by rw [heq]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hmul (by positivity)
    · have hpow : rate^L≤rate^(n₀+1) := pow_le_pow_right₀ hrate1 (by omega)
      have hp : (1:ℝ)≤N (.spine h) L := by exact_mod_cast N_pos (.spine h) L
      calc
        _ ≤ ((2/3)/rate^(n₀+1))*rate^L := mul_le_mul_of_nonneg_right hc2 (by positivity)
        _ ≤ ((2/3)/rate^(n₀+1))*rate^(n₀+1) := mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = (2/3 : ℝ) := by field_simp
        _ ≤ _ := by linarith

#print axioms N_component_lower
#print axioms uniform_count
end
end LowerAssouad
