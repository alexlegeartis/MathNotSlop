import Core

open Finset Nat Filter
open scoped BigOperators Topology
namespace ErdosShift

noncomputable def ind (P : Prop) : ℝ := by
  classical
  exact if P then 1 else 0

noncomputable def avg (X : ℕ) (a : ℕ → ℝ) : ℝ :=
  (∑ n ∈ range X, a (n+1))/(X:ℝ)

noncomputable def freq (X : ℕ) (P : ℕ → Prop) : ℝ := avg X fun n => ind (P n)

def HasDensity (P : ℕ → Prop) (b : ℝ) : Prop :=
  Tendsto (fun X => freq X P) atTop (𝓝 b)

theorem ind_nonneg (P : Prop) : 0 ≤ ind P := by unfold ind; split <;> norm_num
theorem ind_le_one (P : Prop) : ind P ≤ 1 := by unfold ind; split <;> norm_num
@[simp] theorem ind_true : ind True = 1 := by simp [ind]
@[simp] theorem ind_false : ind False = 0 := by simp [ind]
theorem ind_eq_one {P : Prop} (h : P) : ind P = 1 := by simp [ind,h]
theorem ind_eq_zero {P : Prop} (h : ¬P) : ind P = 0 := by simp [ind,h]

theorem avg_mono (X : ℕ) {a b : ℕ → ℝ} (h : ∀ n, 0 < n → n ≤ X → a n ≤ b n) :
    avg X a ≤ avg X b := by
  unfold avg
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact Finset.sum_le_sum fun n hn => h _ (by omega) (by simpa using hn)

theorem avg_nonneg (X : ℕ) {a : ℕ → ℝ} (h : ∀ n, 0 ≤ a n) : 0 ≤ avg X a := by
  unfold avg
  exact div_nonneg (Finset.sum_nonneg fun n _ => h _) (by positivity)

theorem avg_add (X : ℕ) (a b : ℕ → ℝ) :
    avg X (fun n => a n+b n) = avg X a + avg X b := by
  simp [avg, Finset.sum_add_distrib, add_div]

theorem avg_mul (X : ℕ) (c : ℝ) (a : ℕ → ℝ) :
    avg X (fun n => c*a n) = c*avg X a := by
  simp [avg, ← Finset.mul_sum, mul_div_assoc]

theorem avg_sum {ι : Type*} (X : ℕ) (S : Finset ι) (a : ι → ℕ → ℝ) :
    avg X (fun n => ∑ i ∈ S, a i n) = ∑ i ∈ S, avg X (a i) := by
  unfold avg
  rw [Finset.sum_comm, Finset.sum_div]

theorem freq_nonneg (X : ℕ) (P : ℕ → Prop) : 0 ≤ freq X P :=
  avg_nonneg _ (fun n => ind_nonneg _)

theorem avg_const (X : ℕ) (hX : X ≠ 0) (c : ℝ) : avg X (fun _ => c) = c := by
  simp [avg, nsmul_eq_mul, hX]

theorem freq_le_one (X : ℕ) (P : ℕ → Prop) : freq X P ≤ 1 := by
  by_cases hx : X=0
  · simp [hx,freq,avg]
  · calc
      _ ≤ avg X (fun _ => 1) := avg_mono _ (fun _ _ _ => ind_le_one _)
      _ = 1 := avg_const _ hx _

theorem freq_mono (X : ℕ) {P Q : ℕ → Prop} (h : ∀ n, 0 < n → n ≤ X → P n → Q n) :
    freq X P ≤ freq X Q := by
  apply avg_mono
  intro n hn hX
  by_cases hp : P n
  · rw [ind_eq_one hp,ind_eq_one (h n hn hX hp)]
  · rw [ind_eq_zero hp]
    exact ind_nonneg _

theorem freq_union (X : ℕ) (P Q : ℕ → Prop) :
    freq X (fun n => P n ∨ Q n) ≤ freq X P+freq X Q := by
  unfold freq
  rw [← avg_add]
  apply avg_mono
  intro n _ _
  by_cases h : P n <;> by_cases h' : Q n <;> simp [ind,h,h']

theorem freq_union_fin {ι : Type*} (X : ℕ) (S : Finset ι) (P : ι → ℕ → Prop) :
    freq X (fun n => ∃ i ∈ S, P i n) ≤ ∑ i ∈ S, freq X (P i) := by
  classical
  unfold freq
  rw [← avg_sum]
  apply avg_mono
  intro n _ _
  by_cases h : ∃ i ∈ S, P i n
  · obtain ⟨i,hi,hPi⟩ := h
    rw [ind_eq_one ⟨i,hi,hPi⟩]
    rw [← ind_eq_one hPi]
    exact Finset.single_le_sum (f := fun j => ind (P j n)) (fun j _ => ind_nonneg _) hi
  · rw [ind_eq_zero h]
    exact Finset.sum_nonneg fun _ _ => ind_nonneg _

theorem freq_close (X : ℕ) (P Q : ℕ → Prop) (b : ℝ)
    (h : freq X (fun n => ¬(P n ↔ Q n)) ≤ b) :
    |freq X P - freq X Q| ≤ b := by
  have h₁ : freq X P ≤ freq X Q + b := calc
    _ ≤ freq X (fun n => Q n ∨ ¬(P n ↔ Q n)) := freq_mono _ (by intro n _ _ hp; by_cases hq : Q n <;> simp [hp,hq])
    _ ≤ _ := (freq_union _ _ _).trans (by linarith)
  have h₂ : freq X Q ≤ freq X P + b := calc
    _ ≤ freq X (fun n => P n ∨ ¬(P n ↔ Q n)) := freq_mono _ (by intro n _ _ hq; by_cases hp : P n <;> simp [hp,hq])
    _ ≤ _ := (freq_union _ _ _).trans (by linarith)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem sum_period_mul (a : ℕ → ℝ) (L : ℕ) (h : Function.Periodic a L) (q : ℕ) :
    ∑ n ∈ range (q*L), a (n+1) = (q:ℝ)*(∑ n ∈ range L,a (n+1)) := by
  have hq (q n : ℕ) : a (n+q*L) = a n := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc, h, ih]
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih]
    have he : ∑ x ∈ range L, a (q*L+x+1) = ∑ x ∈ range L, a (x+1) := by
      apply Finset.sum_congr rfl
      intro n hn
      simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hq q (n+1)
    rw [he, Nat.cast_succ]
    ring

theorem avg_periodic_error (a : ℕ → ℝ) (L X : ℕ) (hL : 0 < L) (hX : 0 < X)
    (h : Function.Periodic a L) (h0 : ∀ n, 0 ≤ a n) (h1 : ∀ n, a n ≤ 1) :
    |avg X a-avg L a| ≤ (L:ℝ)/(X:ℝ) := by
  let q := X/L
  let r := X%L
  have he : X = q*L+r := by dsimp [q,r]; simpa [Nat.mul_comm] using (Nat.div_add_mod X L).symm
  have hr : r < L := Nat.mod_lt _ hL
  let S : ℝ := ∑ n ∈ range L,a (n+1)
  let T : ℝ := ∑ n ∈ range r,a (q*L+n+1)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => h0 _
  have hS1 : S ≤ (L:ℝ) := by
    simpa [S] using (Finset.sum_le_sum (s := range L) (fun n _ => h1 (n+1)))
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun _ _ => h0 _
  have hT1 : T ≤ (r:ℝ) := by
    simpa [T] using (Finset.sum_le_sum (s := range r) (fun n _ => h1 (q*L+n+1)))
  have hsum : (∑ n ∈ range X,a (n+1)) = (q:ℝ)*S+T := by
    conv_lhs => rw [he]
    rw [Finset.sum_range_add, sum_period_mul _ _ h]
  have hLX : (X:ℝ) = (q:ℝ)*L+r := by exact_mod_cast he
  have hL0 : 0 < (L:ℝ) := by positivity
  have hX0 : 0 < (X:ℝ) := by positivity
  have hr0 : 0 ≤ (r:ℝ) := by positivity
  have hLa : 0 ≤ S/(L:ℝ) := by positivity
  have hLb : S/(L:ℝ) ≤ 1 := (div_le_iff₀ hL0).mpr (by simpa)
  have hdiff : avg X a - avg L a = (T-(r:ℝ)*(S/(L:ℝ)))/(X:ℝ) := by
    unfold avg
    rw [hsum]
    change ((q:ℝ)*S+T)/(X:ℝ) - S/(L:ℝ) = _
    field_simp
    linear_combination -S*hLX
  rw [hdiff, abs_div, abs_of_pos hX0]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply abs_le.mpr
  have hrL : (r:ℝ) ≤ L := by exact_mod_cast hr.le
  have hR : (r:ℝ)*(S/(L:ℝ)) ≤ r := by simpa using mul_le_mul_of_nonneg_left hLb hr0
  constructor <;> nlinarith [mul_nonneg hr0 hLa]

theorem avg_periodic (a : ℕ → ℝ) (L : ℕ) (hL : 0 < L)
    (h : Function.Periodic a L) (h0 : ∀ n, 0 ≤ a n) (h1 : ∀ n, a n ≤ 1) :
    Tendsto (fun X => avg X a) atTop (𝓝 (avg L a)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N,hN⟩ := exists_nat_gt ((L:ℝ)/ε+1)
  refine ⟨N,fun X hX => ?_⟩
  have hNX : (N:ℝ) ≤ X := by exact_mod_cast hX
  have hx : (L:ℝ)/ε < X := by linarith
  have hX' : 0 < X := by
    have := div_nonneg (show 0 ≤ (L:ℝ) by positivity) hε.le
    exact_mod_cast (show 0 < (X:ℝ) by linarith)
  rw [Real.dist_eq]
  apply (avg_periodic_error a L X hL hX' h h0 h1).trans_lt
  exact (div_lt_iff₀ (by positivity : 0 < (X:ℝ))).mpr (by
    have := (div_lt_iff₀ hε).mp hx
    nlinarith)

theorem freq_periodic (P : ℕ → Prop) (L : ℕ) (hL : 0 < L)
    (h : ∀ n, P (n+L) ↔ P n) : HasDensity P (freq L P) := by
  unfold HasDensity freq
  apply avg_periodic _ L hL _ (fun _ => ind_nonneg _) (fun _ => ind_le_one _)
  intro n
  unfold ind
  by_cases hp : P n
  · simp [hp,(h n).mpr hp]
  · simp [hp,show ¬ P (n+L) from fun hh => hp ((h n).mp hh)]

theorem density_nonneg {P : ℕ → Prop} {b : ℝ} (h : HasDensity P b) : 0 ≤ b :=
  ge_of_tendsto h (Eventually.of_forall fun X => freq_nonneg X _)

theorem density_le_one {P : ℕ → Prop} {b : ℝ} (h : HasDensity P b) : b ≤ 1 :=
  le_of_tendsto h (Eventually.of_forall fun X => freq_le_one X _)

theorem density_from_approximations (P : ℕ → Prop)
    (h : ∀ ε > (0:ℝ), ∃ (Q : ℕ → Prop), ∃ b : ℝ, HasDensity Q b ∧
        (∀ᶠ X in atTop, |freq X P - freq X Q| ≤ ε)) :
    ∃ b, HasDensity P b := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨Q,b,hQ,he⟩ := h (ε/4) (by positivity)
  have hq : ∀ᶠ X in atTop, |freq X Q - b| < ε/4 := by
    simpa [Real.dist_eq] using (Metric.tendsto_nhds.mp hQ (ε/4) (by positivity))
  obtain ⟨N,hN⟩ := eventually_atTop.mp (he.and hq)
  refine ⟨N,fun m hm n hn => ?_⟩
  rw [Real.dist_eq]
  have h₁ := (hN m hm).1
  have h₂ := (hN m hm).2
  have h₃ := (hN n hn).1
  have h₄ := (hN n hn).2
  have hbound : |freq m P-freq n P| ≤
      |freq m P-freq m Q|+|freq m Q-b|+|freq n Q-b|+|freq n P-freq n Q| := by
    calc
      _ = |(freq m P-freq m Q)+(freq m Q-b)-(freq n Q-b)-(freq n P-freq n Q)| := by congr 1; ring
      _ ≤ _ := by
        calc
          _ ≤ |(freq m P-freq m Q)+(freq m Q-b)-(freq n Q-b)| + |freq n P-freq n Q| := abs_sub _ _
          _ ≤ _ := by
            gcongr
            calc
              _ ≤ |(freq m P-freq m Q)+(freq m Q-b)|+|freq n Q-b| := abs_sub _ _
              _ ≤ _ := by gcongr; exact abs_add_le _ _
  linarith

end ErdosShift
