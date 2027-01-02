import Geometry

noncomputable section
open scoped Classical ENNReal
namespace PS

def oddRad (r : ℕ) : ℕ := 2*r+1

theorem oddRad_pos (r : ℕ) : 0<oddRad r := by unfold oddRad; omega
theorem oddRad_mod (r : ℕ) : (oddRad r:ℤ)%2=1 := by unfold oddRad; push_cast; omega

def oddRaw (r : ℕ) (z : ℤ) : ℤ :=
  if z=(oddRad r:ℤ) then z else if z%2=0 then z-1 else -z-1

def oddInvRaw (r : ℕ) (z : ℤ) : ℤ :=
  if z=(oddRad r:ℤ) then z else if z%2=0 then -z-1 else z+1

theorem oddRaw_bounds (r : ℕ) (z : ℤ) (hz : -(oddRad r:ℤ) ≤ z ∧ z ≤ (oddRad r:ℤ)) :
    -(oddRad r:ℤ) ≤ oddRaw r z ∧ oddRaw r z ≤ (oddRad r:ℤ) := by
  have hm := oddRad_mod r
  unfold oddRaw
  split
  · exact hz
  · split <;> omega

theorem oddInv_bounds (r : ℕ) (z : ℤ) (hz : -(oddRad r:ℤ) ≤ z ∧ z ≤ (oddRad r:ℤ)) :
    -(oddRad r:ℤ) ≤ oddInvRaw r z ∧ oddInvRaw r z ≤ (oddRad r:ℤ) := by
  have hm := oddRad_mod r
  unfold oddInvRaw
  split
  · exact hz
  · split <;> omega

theorem oddInv_left (r : ℕ) (z : ℤ) (hz : -(oddRad r:ℤ) ≤ z ∧ z ≤ (oddRad r:ℤ)) :
    oddInvRaw r (oddRaw r z)=z := by
  have hm := oddRad_mod r
  by_cases ht : z=(oddRad r:ℤ)
  · simp [oddRaw,oddInvRaw,ht]
  by_cases he : z%2=0
  · have ht' : z-1≠(oddRad r:ℤ) := by omega
    have ho' : (z-1)%2≠0 := by omega
    simp [oddRaw,oddInvRaw,ht,he,ht',ho']
  · have ht' : -z-1≠(oddRad r:ℤ) := by omega
    have he' : (-z-1)%2=0 := by omega
    simp [oddRaw,oddInvRaw,ht,he,ht',he']
    <;> ring

theorem oddInv_right (r : ℕ) (z : ℤ) (hz : -(oddRad r:ℤ) ≤ z ∧ z ≤ (oddRad r:ℤ)) :
    oddRaw r (oddInvRaw r z)=z := by
  have hm := oddRad_mod r
  by_cases ht : z=(oddRad r:ℤ)
  · simp [oddRaw,oddInvRaw,ht]
  by_cases he : z%2=0
  · have ht' : -z-1≠(oddRad r:ℤ) := by omega
    have ho' : (-z-1)%2≠0 := by omega
    simp [oddRaw,oddInvRaw,ht,he,ht',ho']
    <;> ring
  · have ht' : z+1≠(oddRad r:ℤ) := by omega
    have he' : (z+1)%2=0 := by omega
    simp [oddRaw,oddInvRaw,ht,he,ht',he']

-- A genuine permutation of the whole signed interval (including both endpoints).
def oddPerm (r : ℕ) : State (oddRad r) ≃ State (oddRad r) where
  toFun x := ⟨oddRaw r x.val,oddRaw_bounds r x.val x.property⟩
  invFun x := ⟨oddInvRaw r x.val,oddInv_bounds r x.val x.property⟩
  left_inv x := Subtype.ext (oddInv_left r x.val x.property)
  right_inv x := Subtype.ext (oddInv_right r x.val x.property)

theorem oddPerm_val (r : ℕ) (x : State (oddRad r)) : (oddPerm r x).val=oddRaw r x.val := rfl

def oddInvariant {r : ℕ} (x : State (oddRad r)) : Prop := x.val%2=0 ∨ x.val=(oddRad r:ℤ)

def label (z : ℤ) : ℤ := if z<0 then -z-1 else z

theorem odd_start_inv (r : ℕ) : oddInvariant (start (oddRad r))  := Or.inl (by change (0:ℤ)%2=0; norm_num)

theorem odd_interior_even (r : ℕ) (x : State (oddRad r)) (hx : oddInvariant x) (hi : ¬boundary x) : x.val%2=0 := by
  rcases hx with he|ht
  · exact he
  · exact (hi (Or.inr ht)).elim

theorem odd_step_value (r : ℕ) (x : State (oddRad r)) (hi : ¬boundary x) (b : Bool) :
    (step (oddPerm r) x b).val=oddRaw r (x.val+if b then 1 else -1) := by
  rw [step_interior _ _ hi]
  unfold rawStep
  rw [oddPerm_val,propose_interior x hi b]

theorem odd_step_left (r : ℕ) (x : State (oddRad r)) (hx : oddInvariant x) (hi : ¬boundary x) :
    (step (oddPerm r) x false).val= -x.val := by
  have he := odd_interior_even r x hx hi
  have hm := oddRad_mod r
  have hu := x.property.2
  rw [odd_step_value r x hi false]
  have he' : (x.val-1)%2≠0 := by omega
  have ht' : x.val-1≠(oddRad r:ℤ) := by omega
  simp only [Bool.false_eq_true,if_false]
  change oddRaw r (x.val-1)=_
  simp [oddRaw,he',ht']
  <;> ring

theorem odd_step_right (r : ℕ) (x : State (oddRad r)) (hx : oddInvariant x) (hi : ¬boundary x) :
    (step (oddPerm r) x true).val=if x.val+1=(oddRad r:ℤ) then (oddRad r:ℤ) else -x.val-2 := by
  have he := odd_interior_even r x hx hi
  rw [odd_step_value r x hi true]
  simp only [if_true]
  have he' : (x.val+1)%2≠0 := by omega
  by_cases ht : x.val+1=(oddRad r:ℤ)
  · simp [oddRaw,ht]
  · simp [oddRaw,ht,he']
    <;> ring

theorem odd_invariant (r : ℕ) (x : State (oddRad r)) (hx : oddInvariant x) (b : Bool) :
    oddInvariant (step (oddPerm r) x b) := by
  by_cases hi : boundary x
  · rw [step_absorbs _ _ hi]; exact hx
  have he := odd_interior_even r x hx hi
  cases b
  · unfold oddInvariant
    rw [odd_step_left r x hx hi]
    exact Or.inl (by omega)
  · unfold oddInvariant
    rw [odd_step_right r x hx hi]
    split
    · exact Or.inr rfl
    · exact Or.inl (by omega)

theorem label_bounds {n : ℕ} (x : State n) : 0 ≤ label x.val ∧ label x.val ≤ (n:ℤ) := by
  obtain ⟨hl,hu⟩ := x.property
  unfold label
  split <;> omega

theorem odd_boundary_label (r : ℕ) (x : State (oddRad r)) (hx : oddInvariant x) (hb : boundary x) :
    label x.val=(oddRad r:ℤ) := by
  have hm := oddRad_mod r
  have hp := oddRad_pos r
  have ht : x.val=(oddRad r:ℤ) := by unfold oddInvariant at hx; unfold boundary at hb; omega
  simp [label,ht,show ¬(oddRad r:ℤ)<0 by omega]

-- In the relabeled coordinate, zero has one holding successor, and every other surviving
-- label has its two adjacent labels (in either order).
theorem odd_label_pairs (r : ℕ) (x : State (oddRad r)) (hx : oddInvariant x) (hi : ¬boundary x) :
    (label x.val=0 ∧ label (step (oddPerm r) x false).val=0 ∧ label (step (oddPerm r) x true).val=1) ∨
    (label (step (oddPerm r) x false).val=label x.val+1 ∧ label (step (oddPerm r) x true).val=label x.val-1) ∨
    (label (step (oddPerm r) x false).val=label x.val-1 ∧ label (step (oddPerm r) x true).val=label x.val+1) := by
  have he := odd_interior_even r x hx hi
  have hp := oddRad_pos r
  have hl := x.property.1
  have hu := x.property.2
  rw [odd_step_left r x hx hi,odd_step_right r x hx hi]
  unfold label
  split_ifs <;> omega

-- The relabeling really is a bijection from evens plus the right endpoint to 0,...,n.
theorem odd_label_inj (r : ℕ) {x y : State (oddRad r)} (hx : oddInvariant x) (hy : oddInvariant y)
    (h : label x.val=label y.val) : x=y := by
  have hm := oddRad_mod r
  have hp := oddRad_pos r
  have xl := x.property.1
  have xu := x.property.2
  have yl := y.property.1
  have yu := y.property.2
  unfold oddInvariant at hx hy
  unfold label at h
  apply Subtype.ext
  split at h <;> split at h <;> omega

theorem odd_label_surj (r : ℕ) (j : ℤ) (hj : 0 ≤ j ∧ j ≤ (oddRad r:ℤ)) :
    ∃ x : State (oddRad r),oddInvariant x ∧ label x.val=j := by
  have hm := oddRad_mod r
  by_cases ht : j=(oddRad r:ℤ)
  · refine ⟨⟨j,by omega⟩,Or.inr ht,?_⟩
    change label j=j
    simp [label,show ¬j<0 by omega]
  by_cases he : j%2=0
  · refine ⟨⟨j,by omega⟩,Or.inl he,?_⟩
    change label j=j
    simp [label,show ¬j<0 by omega]
  · have hjpar : (-j-1)%2=0 := by omega
    refine ⟨⟨-j-1,by omega⟩,Or.inl hjpar,?_⟩
    change label (-j-1)=j
    simp [label,show -j-1<0 by omega]
    <;> ring

theorem stopped_run_parity (r : ℕ) (ω : ℕ→Bool) (t : ℕ) :
    oddInvariant (run (step (oddPerm r)) (start (oddRad r)) ω t) := by
  induction t with
  | zero => exact odd_start_inv r
  | succ t ih => rw [run_succ]; exact odd_invariant r _ ih _

theorem odd_boundary_right (r : ℕ) (x : State (oddRad r)) (hx : oddInvariant x) (hb : boundary x) :
    x.val=(oddRad r:ℤ) := by
  have hm := oddRad_mod r
  have hp := oddRad_pos r
  unfold oddInvariant at hx; unfold boundary at hb; omega

theorem odd_first_hit_right (r : ℕ) (ω : ℕ→Bool) (t : ℕ)
    (ht : ∀ a<t,¬boundary (run (rawStep (oddPerm r)) (start (oddRad r)) ω a))
    (hb : boundary (run (rawStep (oddPerm r)) (start (oddRad r)) ω t)) :
    (run (rawStep (oddPerm r)) (start (oddRad r)) ω t).val=(oddRad r:ℤ) := by
  have he := run_agree_before (rawStep (oddPerm r)) (step (oddPerm r)) boundary
    (fun x hx b=>(step_interior _ x hx b).symm) (start (oddRad r)) ω t ht
  rw [he] at hb ⊢
  exact odd_boundary_right r _ (stopped_run_parity r ω t) hb

end PS
