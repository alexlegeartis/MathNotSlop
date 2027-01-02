import Binary
import Alt
noncomputable section
open Filter Set Topology
namespace CSS

def AltTail (x : ℝ) : Prop := ∃ t, ∀ n≥t, digit x (n+1) ≠ digit x n

theorem alt_to_exceptional {x : ℝ} (hx : 0 ≤ x) (h : AltTail x) : Exceptional x := by
  obtain ⟨t,ht⟩ := h
  have hr := alt_fraction (rem x) (digit x) (rem_bounds hx) (rem_step hx) ht
  cases hD : digit x t
  · refine ⟨t,3*k x t+1,by omega,?_⟩
    simp only [hD,Bool.false_eq_true,if_false,rem] at hr
    push_cast
    apply (eq_div_iff (by positivity : (3:ℝ)*(2:ℝ)^t ≠ 0)).mpr
    calc
      x*(3*(2:ℝ)^t) = 3*((2:ℝ)^t*x) := by ring
      _ = _ := by linarith only [hr]
  · refine ⟨t,3*k x t+2,by omega,?_⟩
    simp only [hD,if_true,rem] at hr
    push_cast
    apply (eq_div_iff (by positivity : (3:ℝ)*(2:ℝ)^t ≠ 0)).mpr
    calc
      x*(3*(2:ℝ)^t) = 3*((2:ℝ)^t*x) := by ring
      _ = _ := by linarith only [hr]

theorem exceptional_rem {x : ℝ} (hx : 0 ≤ x) {t a : ℕ}
    (ha : a%3 ≠ 0) (he : x=(a:ℝ)/(3*(2:ℝ)^t)) :
    rem x t = 1/3 ∨ rem x t = 2/3 := by
  have E : (2:ℝ)^t*x = (a:ℝ)/3 := by rw [he]; field_simp
  have hNat : a = 3*(a/3)+a%3 := by omega
  have hCast : (a:ℝ) = 3*((a/3:ℕ):ℝ)+(a%3:ℕ) := by exact_mod_cast hNat
  have hn : a%3 = 1 ∨ a%3=2 := by omega
  have hk : k x t = a/3 := by
    unfold k
    apply (Nat.floor_eq_iff (mul_nonneg (pow_nonneg (by norm_num : (0:ℝ)≤2) t) hx)).mpr
    rw [E]
    rcases hn with h|h <;> rw [h] at hCast <;> norm_num at hCast <;> constructor <;> linarith
  rw [rem,E,hk]
  rcases hn with h|h
  · left
    rw [h] at hCast
    norm_num at hCast
    linarith
  · right
    rw [h] at hCast
    norm_num at hCast
    linarith

theorem exceptional_to_alt {x : ℝ} (hx : 0 ≤ x) (h : Exceptional x) : AltTail x := by
  obtain ⟨t,a,ha,he⟩ := h
  exact ⟨t,alt_from_fraction (rem x) (digit x) (rem_bounds hx) (rem_step hx) (exceptional_rem hx ha he)⟩

theorem exceptional_iff_alt {x : ℝ} (hx : 0 ≤ x) : Exceptional x ↔ AltTail x :=
  ⟨exceptional_to_alt hx,alt_to_exceptional hx⟩

theorem dyadic_not_alt {x : ℝ} (hx : 0 ≤ x) (h : Dyadic x) : ¬AltTail x := by
  obtain ⟨r,a,he⟩ := h
  have h0 := dyadic_rem he
  have hz (n : ℕ) (hn : r ≤ n) : rem x n = 0 := by
    induction n,hn using Nat.le_induction with
    | base => exact h0
    | succ n hn ih => exact (rem_zero_step hx ih).1
  rintro ⟨t,ht⟩
  let n := max r t
  have hh := ht n (le_max_right r t)
  rw [(rem_zero_step hx (hz n (le_max_left r t))).2,
    (rem_zero_step hx (hz (n+1) (by exact (le_max_left r t).trans (Nat.le_succ n)))).2] at hh
  exact hh rfl

theorem dyadic_not_exceptional {x : ℝ} (hx : 0 ≤ x) (h : Dyadic x) : ¬Exceptional x := by
  intro hE
  exact dyadic_not_alt hx h (exceptional_to_alt hx hE)

theorem exceptional_not_one : ¬ Exceptional 1 := by
  exact dyadic_not_exceptional (by norm_num) ⟨0,1,by norm_num⟩


/-- The non-dyadic portion of the literal rational set in Conjecture 1.53. -/
theorem exceptional_iff_form {x : ℝ} (hx : 0 ≤ x) :
    Exceptional x ↔ (∃ (t a : ℕ), 1 ≤ a ∧ x = (a:ℝ)/(3*(2:ℝ)^t)) ∧ ¬ Dyadic x := by
  constructor
  · intro h
    obtain ⟨t,a,ha,he⟩ := h
    exact ⟨⟨t,a,by omega,he⟩,fun hd => dyadic_not_exceptional hx hd ⟨t,a,ha,he⟩⟩
  · rintro ⟨⟨t,a,ha,he⟩,hd⟩
    refine ⟨t,a,?_,he⟩
    intro hz
    apply hd
    refine ⟨t,a/3,?_⟩
    have H : a = 3*(a/3) := by omega
    have H' : (a:ℝ) = 3*((a/3:ℕ):ℝ) := by exact_mod_cast H
    rw [he,H']
    field_simp


end CSS
