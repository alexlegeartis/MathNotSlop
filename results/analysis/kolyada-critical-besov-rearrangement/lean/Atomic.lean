import Norm
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators
namespace Kolyada
noncomputable section

def weight (β h r : ℝ) := min (r/h) ((h/r)^β)

theorem weight_nonneg {β h r : ℝ} (hh : 0 < h) (hr : 0 < r) : 0 ≤ weight β h r :=
  le_min (div_nonneg hr.le hh.le) (Real.rpow_nonneg (by positivity) _)

theorem weight_le_one {β h r : ℝ} (hb : 0 < β) (hh : 0 < h) (hr : 0 < r) :
    weight β h r ≤ 1 := by
  by_cases hh' : h ≤ r
  · have hh1 : h/r ≤ 1 := (div_le_iff₀ hr).2 (by simpa using hh')
    have hbnd : (h/r)^β ≤ 1 := by simpa using Real.rpow_le_rpow (by positivity : 0 ≤ h/r) hh1 hb.le
    exact (min_le_right _ _).trans hbnd
  · exact (min_le_left _ _).trans ((div_le_iff₀ hh).2 (by linarith))

theorem weight_large {β h r : ℝ} (hb : 0 < β) (hh : 0 < h) (hr : 0 < r) (hle : h ≤ r) :
    weight β h r = (h/r)^β := by
  apply min_eq_right
  have hh1 : h/r ≤ 1 := (div_le_iff₀ hr).2 (by simpa using hle)
  have hr1 : 1 ≤ r/h := (le_div_iff₀ hh).2 (by simpa using hle)
  exact (by simpa using Real.rpow_le_rpow (by positivity : 0 ≤ h/r) hh1 hb.le : (h/r)^β ≤ 1).trans hr1

theorem weight_small {β h r : ℝ} (hb : 0 < β) (hh : 0 < h) (hr : 0 < r) (hle : r ≤ h) :
    weight β h r = r/h := by
  apply min_eq_left
  have hr1 : r/h ≤ 1 := (div_le_iff₀ hh).2 (by simpa using hle)
  have hh1 : 1 ≤ h/r := (le_div_iff₀ hr).2 (by simpa using hle)
  exact hr1.trans (by simpa using Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 1) hh1 hb.le)

theorem atom_raw {p : ℝ} (hp : 0 < p) {k : ℕ} (hk : k=2 ∨ k=3)
    {a r h : ℝ} (ha : 0 ≤ a) (hr : 0 < r) (hh : 0 < h) (c : ℝ) :
    L p volume (dif k (atom a r c) h) ≤ ENNReal.ofReal
      ((100*a*r*(if h ≤ r then (h/r)^k else 1))*(9*max r h)^(1/p)) := by
  have hm : 0 < max r h := hr.trans_le (le_max_left _ _)
  have hk3 : (k:ℝ) ≤ 3 := by rcases hk with rfl|rfl <;> norm_num
  have hks : (k:ℝ)*h ≤ 3*max r h :=
    (mul_le_mul_of_nonneg_right hk3 hh.le).trans (by gcongr; exact le_max_right _ _)
  have hrr : r ≤ max r h := le_max_left _ _
  have hb : ∀ x, |dif k (atom a r c) h x| ≤ 100*a*r*(if h ≤ r then (h/r)^k else 1) :=
    atom_point hk ha hr hh c
  have hv : 0 ≤ 100*a*r*(if h ≤ r then (h/r)^k else 1) := by
    split <;> positivity
  calc
    _ ≤ ENNReal.ofReal ((100*a*r*(if h ≤ r then (h/r)^k else 1))*
      ((c+3*max r h)-(c-6*max r h))^(1/p)) :=
      L_bound hp hv (by linarith) _ hb (by
        intro x hx
        have hxo : x < c-6*max r h ∨ c+3*max r h < x := by
          simp only [mem_Icc,not_and_or,not_le] at hx
          exact hx
        apply atom_vanish hk hr hh
        rcases hxo with hl|hu
        · left; linarith
        · right; linarith)
    _ = _ := by congr 2; ring

theorem atom_norm {p : ℝ} (hp : 1 ≤ p) {k : ℕ} (hk : k=2 ∨ k=3)
    (hb : 0 < (k:ℝ)-1-1/p)
    {a r h : ℝ} (ha : 0 ≤ a) (hr : 0 < r) (hh : 0 < h) (c : ℝ) :
    L p volume (dif k (atom a r c) h) ≤
      ENNReal.ofReal (900*a*h^(1+1/p)*weight ((k:ℝ)-1-1/p) h r) := by
  have hp0 : 0 < p := by linarith
  have hq : 0 < 1/p := by positivity
  have hq1 : 1/p ≤ 1 := (div_le_iff₀ hp0).2 (by linarith)
  have h9 : (9:ℝ)^(1/p) ≤ 9 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 9) hq1
  refine (atom_raw hp0 hk ha hr hh c).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 9) (by positivity : 0 ≤ max r h)]
  by_cases hle : h ≤ r
  · rw [if_pos hle,max_eq_left hle,weight_large hb hh hr hle]
    have hpow : r * (h/r)^k * r^(1/p) =
        h^(1+1/p) * (h/r)^((k:ℝ)-1-1/p) := by
      rw [show (k:ℝ)-1-1/p=(k:ℝ)-(1+1/p) by ring,Real.rpow_sub (div_pos hh hr),
        Real.rpow_natCast, Real.div_rpow hh.le hr.le,
        show r^(1+1/p)=r*r^(1/p) by rw [Real.rpow_add hr,Real.rpow_one]]
      field_simp [Real.rpow_ne_zero _ hh.ne', Real.rpow_ne_zero _ hr.ne']
    calc
      100*a*r*(h/r)^k*(9^(1/p)*r^(1/p)) ≤
          100*a*r*(h/r)^k*(9*r^(1/p)) := by gcongr
      _ = 900*a*(r*(h/r)^k*r^(1/p)) := by ring
      _ = _ := by rw [hpow]; ring
  · have hle' : r ≤ h := by linarith
    rw [if_neg hle,max_eq_right hle',weight_small hb hh hr hle']
    calc
      100*a*r*1*(9^(1/p)*h^(1/p)) ≤ 100*a*r*1*(9*h^(1/p)) := by gcongr
      _ = 900*a*h^(1+1/p)*(r/h) := by
        rw [Real.rpow_add hh,Real.rpow_one]
        field_simp
        <;> ring
end
end Kolyada
