import ABT.Exchange

/-! Pointwise and conditional savings. The constants in this file are rational. -/
noncomputable section
open MeasureTheory Set Filter Finset
open scoped Topology
namespace ABT

open scoped Classical

def via (e d t : ℝ) := |e - d| + |d - t|
def cost (b : Bool) (m : ℕ) (e : ℝ) (p : Box) :=
  via e ((k₀ m p : ℝ) + err m e p.1 - mid b m e p) (finish m e p)
def saving (m : ℕ) (e : ℝ) (p : Box) := cost false m e p - cost true m e p

@[fun_prop] lemma meas_cost (b : Bool) {α : Type*} [MeasurableSpace α]
    {m : α → ℕ} {e : α → ℝ} {p : α → Box}
    (hm : Measurable m) (he : Measurable e) (hp : Measurable p) :
    Measurable (fun x ↦ cost b (m x) (e x) (p x)) := by
  unfold cost via; fun_prop

lemma natural (m : ℕ) (e : ℝ) (p : Box) :
    cost false m e p = via e (err m e p.1) (finish m e p) := by simp [cost]

lemma window {m k : ℕ} (hm : 4900 ≤ m) (hk : 49*m ≤ 100*k + 49) (hk' : 2*k ≤ m)
    (u : U) (h : k ≤ step m u ∧ step m u ≤ k+1) : (u : ℝ) ∈ Set.Icc 0.48 0.52 := by
  have m₀ : (4900:ℝ) ≤ m := by exact_mod_cast hm
  have m₁ : (0:ℝ) < m := by linarith
  have h₁ : 49*(m:ℝ) ≤ 100*(step m u:ℝ) + 49 := by exact_mod_cast (show 49*m ≤ 100*step m u + 49 by omega)
  have h₂ : 2*(step m u:ℝ) ≤ m + 2 := by exact_mod_cast (show 2*step m u ≤ m + 2 by omega)
  have h₃ := q_lo m u
  have h₄ := q_hi m u
  unfold q at h₃ h₄
  constructor
  · apply le_of_mul_le_mul_left _ m₁; linarith
  · apply le_of_mul_le_mul_left _ m₁; linarith

lemma cell_window {m : ℕ} (hm : 10000 ≤ m) {i : Ix} (hi : i ∈ cells m)
    {p : Box} (h : p ∈ A m i ∨ p ∈ B m i) :
    (p.1 : ℝ) ∈ Set.Icc 0.48 0.52 ∧ (p.2 : ℝ) ∈ Set.Icc 0.48 0.52 := by
  obtain ⟨j,l⟩ := mem_sigma.mp hi
  obtain ⟨hk,-,hk₁,hk₂⟩ := indexK hm j
  obtain ⟨-,hl₁,hl₂⟩ := indexL hk l
  constructor
  · apply window (m := m) (k := 2*i.1) (by omega) (by omega) hk₂
    change 2*i.1 ≤ k₀ m p ∧ k₀ m p ≤ 2*i.1+1
    rcases h with ha|hb
    · rw [(labelA ha).1]; omega
    · rw [(labelB hb).1]; omega
  · have aux : 2*i.1 ≤ k₀ m p ∧ k₀ m p ≤ 2*i.1+1 ∧ last m p = i.2 := by
      rcases h with ha|hb
      · rw [(labelA ha).1,(labelA ha).2]; omega
      · rw [(labelB hb).1,(labelB hb).2]; omega
    have h₁ : 49*(k₀ m p) ≤ 100*i.2 + 49 := by omega
    have h₂ : 2*i.2 ≤ k₀ m p := by omega
    apply window (m := k₀ m p) (k := i.2) (by omega) h₁ h₂
    change i.2 ≤ last m p ∧ last m p ≤ i.2+1
    omega

lemma interval_mul {x u a b : ℝ} (hx : x ∈ Set.Icc a b) (ha : 0 ≤ a)
    (hu : u ∈ Set.Icc 0.48 0.52) : a * 0.48 ≤ x*u ∧ x*u ≤ b * 0.52 :=
  ⟨mul_le_mul hx.1 hu.1 (by norm_num) (ha.trans hx.1),
    mul_le_mul hx.2 hu.2 (by linarith [hu.1]) (ha.trans (hx.1.trans hx.2))⟩

lemma gain_A {e d t u v a b : ℝ}
    (he : e ∈ Set.Icc 0.99 1.01) (hu : u ∈ Set.Icc 0.48 0.52)
    (hv : v ∈ Set.Icc 0.48 0.52) (ha : a ∈ Set.Ico 0.98 0.99)
    (hb : b ∈ Set.Ico 0 0.01) (hd : d = e*u+a) (ht : t = d*v+b) :
    0.20 < via e d t - via e (d-1) t := by
  have h₁ := interval_mul he (by norm_num) hu
  have h₂ : d ∈ Set.Icc 1.4552 1.5152 := by constructor <;> linarith [ha.1,ha.2]
  have h₃ := interval_mul h₂ (by norm_num) hv
  have h₄ : 0.698496 ≤ t ∧ t ≤ 0.797904 := by constructor <;> linarith [hb.1,hb.2]
  obtain ⟨h,h'⟩ := h₂
  obtain ⟨j,j'⟩ := he
  unfold via
  rw [abs_of_neg (show e-d < 0 by linarith), abs_of_pos (show 0 < d-t by linarith),
    abs_of_pos (show 0 < e-(d-1) by linarith), abs_of_neg (show d-1-t < 0 by linarith)]
  linarith

lemma gain_B {e d t u v a b : ℝ}
    (he : e ∈ Set.Icc 0.99 1.01) (hu : u ∈ Set.Icc 0.48 0.52)
    (hv : v ∈ Set.Icc 0.48 0.52) (ha : a ∈ Set.Ico 0 0.01)
    (hb : b ∈ Set.Ico 0.98 0.99) (hd : d = e*u+a) (ht : t = d*v+b) :
    0.25 < via e d t - via e (d+1) t := by
  have h₁ := interval_mul he (by norm_num) hu
  have h₂ : d ∈ Set.Icc 0.4752 0.5352 := by constructor <;> linarith [ha.1,ha.2]
  have h₃ := interval_mul h₂ (by norm_num) hv
  have h₄ : 1.208096 ≤ t ∧ t ≤ 1.268304 := by constructor <;> linarith [hb.1,hb.2]
  obtain ⟨h,h'⟩ := h₂
  obtain ⟨j,j'⟩ := he
  unfold via
  rw [abs_of_pos (show 0 < e-d by linarith), abs_of_neg (show d-t < 0 by linarith),
    abs_of_neg (show e-(d+1) < 0 by linarith), abs_of_pos (show 0 < d+1-t by linarith)]
  linarith

lemma saved_A {m : ℕ} {e : ℝ} (hg : Good m e) {p : Box} (ha : p ∈ hit A m) :
    0.20 < saving m e p := by
  rw [saving, natural, cost, mid_A hg ha, Nat.cast_succ,
    show (k₀ m p : ℝ) + err m e p.1 - ((k₀ m p : ℝ)+1) = err m e p.1 - 1 by ring]
  obtain ⟨i,hi,h⟩ := hit_iff.mp ha
  obtain ⟨hu,hv⟩ := cell_window hg.1 hi (Or.inl h)
  have hb : q (k₀ m p) p.2 ∈ Set.Ico 0 0.01 := by
    rw [(labelA h).1]
    exact ⟨h.2.2.1, h.2.2.2.trans_le (edge_bounds _).2⟩
  exact gain_A hg.2 hu hv h.1.2 hb rfl rfl

lemma saved_B {m : ℕ} {e : ℝ} (hg : Good m e) {p : Box} (hb : p ∈ hit B m) :
    0.25 < saving m e p := by
  rw [saving, natural, cost, mid_B hg hb]
  obtain ⟨i,hi,h⟩ := hit_iff.mp hb
  obtain ⟨hu,hv⟩ := cell_window hg.1 hi (Or.inr h)
  have ha : q (k₀ m p) p.2 ∈ Set.Ico 0.98 0.99 := by rw [(labelB h).1]; exact h.2.2
  have hk : 1 ≤ k₀ m p := by rw [(labelB h).1]; omega
  rw [Nat.cast_sub hk, Nat.cast_one,
    show (k₀ m p : ℝ) + err m e p.1 - ((k₀ m p : ℝ)-1) = err m e p.1 + 1 by ring]
  exact gain_B hg.2 hu hv h.1.2 ha rfl rfl

theorem saving_nn (m : ℕ) (e : ℝ) (p : Box) : 0 ≤ saving m e p := by
  by_cases hg : Good m e
  · by_cases ha : p ∈ hit A m
    · linarith [saved_A hg ha]
    by_cases hb : p ∈ hit B m
    · linarith [saved_B hg hb]
    simp [saving,cost,mid,hg,ha,hb]
  · simp [saving,cost,mid,hg]

def γ : ℝ := 1 / 10^10
def η : ℝ := 1 / 10^9

lemma mean_saving (m : ℕ) (e : ℝ) (h : Integrable (saving m e)) :
    γ * mark m e ≤ ∫ p, saving m e p := by
  by_cases hg : Good m e
  · have ht := (hit_meas m).1
    have hl : (∫ p, (hit A m).indicator (fun _ ↦ (0.20:ℝ)) p) ≤ ∫ p, saving m e p := by
      apply integral_mono ((integrable_const _).indicator ht) h
      intro p
      by_cases ha : p ∈ hit A m
      · rw [indicator_of_mem ha]; exact (saved_A hg ha).le
      · rw [indicator_of_notMem ha]; exact saving_nn m e p
    rw [integral_indicator ht, setIntegral_const, smul_eq_mul] at hl
    rw [mark, if_pos hg, γ]
    linarith [mass_A hg.1]
  · rw [mark, if_neg hg, mul_zero]
    exact integral_nonneg (saving_nn m e)

def budget (m : ℕ) (e : ℝ) := 2*(m:ℝ) + e

lemma cost_nn (b : Bool) (m : ℕ) (e : ℝ) (p : Box) : 0 ≤ cost b m e p :=
  add_nonneg (abs_nonneg _) (abs_nonneg _)

lemma cost_bound (b : Bool) (m : ℕ) {e : ℝ} (he : 0 ≤ e) (p : Box) :
    cost b m e p + budget (last m p) (finish m e p) ≤ budget m e := by
  have h := (saving_nn m e p)
  have cmp : cost b m e p ≤ cost false m e p := by
    cases b
    · exact le_rfl
    · exact sub_nonneg.mp h
  apply le_trans (add_le_add_left cmp _)
  rw [natural]
  have a : (k₀ m p : ℝ) + err m e p.1 ≤ m + e :=
    (resid m e p.1).trans_le (mul_le_of_le_one_right (by positivity) (top _))
  have c : (last m p : ℝ) + finish m e p ≤ (k₀ m p : ℝ) + err m e p.1 :=
    (resid (k₀ m p) (err m e p.1) p.2).trans_le
      (mul_le_of_le_one_right (add_nonneg (by positivity) (elo he _)) (top _))
  have x : (k₀ m p : ℝ) ≤ m := by exact_mod_cast step_le m p.1
  have y : (last m p : ℝ) ≤ k₀ m p := by exact_mod_cast last_le m p
  unfold budget via
  rcases le_total e (err m e p.1) with h₁|h₁ <;>
    rcases le_total (err m e p.1) (finish m e p) with h₂|h₂ <;>
    simp only [abs_of_nonneg (sub_nonneg.mpr h₁), abs_of_nonpos (sub_nonpos.mpr h₁),
      abs_of_nonneg (sub_nonneg.mpr h₂), abs_of_nonpos (sub_nonpos.mpr h₂)] <;> linarith

lemma budget_nn (m : ℕ) {e : ℝ} (he : 0 ≤ e) : 0 ≤ budget m e :=
  add_nonneg (by positivity) he

lemma int_cost (b : Bool) (m : ℕ) {e : ℝ} (he : 0 ≤ e) : Integrable (cost b m e) := by
  refine bounded (by fun_prop) (budget m e) fun p ↦ ?_
  rw [abs_of_nonneg (cost_nn ..)]
  exact (le_add_of_nonneg_right (budget_nn _ (finish_nn m he p))).trans (cost_bound b m he p)

end ABT
