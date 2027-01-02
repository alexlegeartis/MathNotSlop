import Odd

noncomputable section
open scoped Classical ENNReal
namespace PS

def oddPotential {r : ℕ} (x : State (oddRad r)) : ℝ :=
  let l := (label x.val:ℝ)
  ((oddRad r:ℝ)-l)*((oddRad r:ℝ)+l+1)

def oddBound (r : ℕ) : ℝ := (oddRad r:ℝ)*((oddRad r:ℝ)+1)

theorem odd_pot_nonneg (r : ℕ) (x : State (oddRad r)) : 0 ≤ oddPotential x := by
  have H := label_bounds x
  have hl : 0 ≤ (label x.val:ℝ) := by exact_mod_cast H.1
  have hu : (label x.val:ℝ) ≤ (oddRad r:ℝ) := by exact_mod_cast H.2
  unfold oddPotential
  exact mul_nonneg (sub_nonneg.mpr hu) (by positivity)

theorem odd_pot_bound (r : ℕ) (x : State (oddRad r)) : oddPotential x ≤ oddBound r := by
  have hl : 0 ≤ (label x.val:ℝ) := by exact_mod_cast (label_bounds x).1
  unfold oddPotential oddBound
  nlinarith [sq_nonneg (label x.val:ℝ)]

theorem odd_pot_zero (r : ℕ) (x : State (oddRad r)) (hx : oddInvariant x) (hb : boundary x) : oddPotential x=0 := by
  unfold oddPotential
  rw [odd_boundary_label r x hx hb]
  push_cast
  ring

theorem odd_bellman (r : ℕ) (x : State (oddRad r)) (hx : oddInvariant x) (hi : ¬boundary x) :
    oddPotential x=1+next (step (oddPerm r)) oddPotential x := by
  unfold next oddPotential
  rcases odd_label_pairs r x hx hi with ⟨h,h0,h1⟩|⟨h0,h1⟩|⟨h0,h1⟩
  · rw [h,h0,h1]; push_cast; ring
  · rw [h0,h1]; push_cast; ring
  · rw [h0,h1]; push_cast; ring



-- The exact seven-state witness independently published earlier by Zixuan He,
-- WRS-P006078 v1 (2026-12-10), Theorem 1 and Table 1 at pp. 2--3.
def raw3 (x : ℤ) : ℤ :=
  if x = -3 then -1 else if x = -2 then -3 else if x = -1 then 2 else
  if x = 0 then 1 else if x = 1 then 0 else if x = 2 then 3 else -2

def inv3 (x : ℤ) : ℤ :=
  if x = -3 then -2 else if x = -2 then 3 else if x = -1 then -3 else
  if x = 0 then 1 else if x = 1 then 0 else if x = 2 then -1 else 2

theorem raw3_bounds (x : ℤ) (hx : -3 ≤ x ∧ x ≤ 3) : -3 ≤ raw3 x ∧ raw3 x ≤ 3 := by
  obtain ⟨hl,hu⟩ := hx
  interval_cases x <;> norm_num [raw3]

theorem inv3_bounds (x : ℤ) (hx : -3 ≤ x ∧ x ≤ 3) : -3 ≤ inv3 x ∧ inv3 x ≤ 3 := by
  obtain ⟨hl,hu⟩ := hx
  interval_cases x <;> norm_num [inv3]

theorem inv3_left (x : ℤ) (hx : -3 ≤ x ∧ x ≤ 3) : inv3 (raw3 x)=x := by
  obtain ⟨hl,hu⟩ := hx
  interval_cases x <;> norm_num [raw3,inv3]

theorem inv3_right (x : ℤ) (hx : -3 ≤ x ∧ x ≤ 3) : raw3 (inv3 x)=x := by
  obtain ⟨hl,hu⟩ := hx
  interval_cases x <;> norm_num [raw3,inv3]

def perm3 : State 3 ≃ State 3 where
  toFun x := ⟨raw3 x.val,raw3_bounds x.val x.property⟩
  invFun x := ⟨inv3 x.val,inv3_bounds x.val x.property⟩
  left_inv x := Subtype.ext (inv3_left x.val x.property)
  right_inv x := Subtype.ext (inv3_right x.val x.property)

def pot3 (x : State 3) : ℝ :=
  if x.val = -2 then 8 else if x.val = -1 then 2 else if x.val = 0 then 14 else
  if x.val = 1 then 2 else if x.val = 2 then 12 else 0

theorem pot3_bounds (x : State 3) : 0 ≤ pot3 x ∧ pot3 x ≤ 14 := by
  obtain ⟨z,hl,hu⟩ := x
  change (-3:ℤ) ≤ z at hl
  change z ≤ (3:ℤ) at hu
  interval_cases z <;> norm_num [pot3]

theorem pot3_zero (x : State 3) (hx : boundary x) : pot3 x=0 := by
  unfold boundary at hx
  rcases hx with hx|hx <;> norm_num [pot3,hx]

theorem pot3_bellman (x : State 3) (hi : ¬boundary x) : pot3 x=1+next (step perm3) pot3 x := by
  obtain ⟨z,hl,hu⟩ := x
  change (-3:ℤ) ≤ z at hl
  change z ≤ (3:ℤ) at hu
  interval_cases z <;> norm_num [boundary] at hi
  all_goals norm_num [next,step,rawStep,propose,clip,perm3,raw3,pot3,boundary]



end PS
