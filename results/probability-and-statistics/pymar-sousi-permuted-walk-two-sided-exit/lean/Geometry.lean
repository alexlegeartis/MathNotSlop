import Finite

noncomputable section
open scoped Classical ENNReal
namespace PS

abbrev State (n : ℕ) := {x : ℤ // -(n:ℤ) ≤ x ∧ x ≤ (n:ℤ)}

def start (n : ℕ) : State n := ⟨0,by omega⟩
def boundary {n : ℕ} (x : State n) : Prop := x.val=-(n:ℤ) ∨ x.val=(n:ℤ)

def clip (n : ℕ) (z : ℤ) : ℤ := max (-(n:ℤ)) (min (n:ℤ) z)

theorem clip_mem (n : ℕ) (z : ℤ) : -(n:ℤ) ≤ clip n z ∧ clip n z ≤ (n:ℤ) := by
  unfold clip
  exact ⟨le_max_left _ _,max_le (by omega) (min_le_left _ _)⟩

theorem clip_eq {n : ℕ} {z : ℤ} (hz : -(n:ℤ) ≤ z ∧ z ≤ (n:ℤ)) : clip n z=z := by
  unfold clip; rw [min_eq_right hz.2,max_eq_right hz.1]

def propose {n : ℕ} (x : State n) (b : Bool) : State n :=
  ⟨clip n (x.val + if b then 1 else -1),clip_mem _ _⟩

-- The literal reflected walk from Pymar--Sousi (after the proposal, apply sigma).
def rawStep {n : ℕ} (σ : State n ≃ State n) (x : State n) (b : Bool) : State n := σ (propose x b)

-- Stop the chain at the first *actual* boundary arrival, not at a proposed boundary.
def step {n : ℕ} (σ : State n ≃ State n) (x : State n) (b : Bool) : State n :=
  if boundary x then x else rawStep σ x b

theorem step_absorbs {n : ℕ} (σ : State n ≃ State n) (x : State n) (h : boundary x) (b : Bool) :
    step σ x b=x := by simp [step,h]

theorem step_interior {n : ℕ} (σ : State n ≃ State n) (x : State n) (h : ¬boundary x) (b : Bool) :
    step σ x b=rawStep σ x b := by simp [step,h]

theorem propose_interior {n : ℕ} (x : State n) (h : ¬boundary x) (b : Bool) :
    (propose x b).val=x.val+if b then 1 else -1 := by
  change clip n (x.val+if b then 1 else -1)=_
  apply clip_eq
  obtain ⟨hl,hu⟩ := x.property
  unfold boundary at h
  cases b <;> simp <;> omega

theorem propose_left_false {n : ℕ} (x : State n) (hx : x.val=-(n:ℤ)) : (propose x false).val=-(n:ℤ) := by
  change clip n (x.val + -1)=_
  unfold clip; rw [hx]; omega

theorem propose_left_true {n : ℕ} (hn : 0<n) (x : State n) (hx : x.val=-(n:ℤ)) : (propose x true).val=-(n:ℤ)+1 := by
  change clip n (x.val+1)=_
  rw [hx]; exact clip_eq (by omega)

theorem propose_right_false {n : ℕ} (hn : 0<n) (x : State n) (hx : x.val=(n:ℤ)) : (propose x false).val=(n:ℤ)-1 := by
  change clip n (x.val + -1)=_
  rw [hx,clip_eq (by omega)]; ring

theorem propose_right_true {n : ℕ} (x : State n) (hx : x.val=(n:ℤ)) : (propose x true).val=(n:ℤ) := by
  change clip n (x.val+1)=_
  unfold clip; rw [hx]; omega

-- A general pathwise lemma: altering successors only at the hitting set cannot affect first hit.
theorem run_agree_before {S : Type*} (p q : S→Bool→S) (hit : S→Prop)
    (h : ∀ s,¬hit s→∀ b,p s b=q s b) (s : S) (ω : ℕ→Bool) (n : ℕ)
    (hn : ∀ t<n,¬hit (run p s ω t)) : run p s ω n=run q s ω n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have he := ih (fun t ht=>hn t (by omega))
    rw [run_succ,run_succ,h _ (hn n (by omega)),he]



def idPotential {n : ℕ} (x : State n) : ℝ := (n:ℝ)^2-(x.val:ℝ)^2

theorem id_nonneg {n : ℕ} (x : State n) : 0 ≤ idPotential x := by
  have hl : -(n:ℝ) ≤ (x.val:ℝ) := by exact_mod_cast x.property.1
  have hu : (x.val:ℝ) ≤ (n:ℝ) := by exact_mod_cast x.property.2
  unfold idPotential
  nlinarith [mul_nonneg (sub_nonneg.mpr hu) (by linarith : 0 ≤ (n:ℝ)+(x.val:ℝ))]

theorem id_bound {n : ℕ} (x : State n) : idPotential x ≤ (n:ℝ)^2 := by unfold idPotential; nlinarith

theorem id_zero {n : ℕ} (x : State n) (hx : boundary x) : idPotential x=0 := by
  unfold idPotential boundary at *
  rcases hx with hx|hx <;> rw [hx] <;> push_cast <;> ring

theorem id_bellman {n : ℕ} (x : State n) (hx : ¬boundary x) :
    idPotential x=1+next (step (Equiv.refl (State n))) idPotential x := by
  unfold next
  rw [step_interior _ _ hx,step_interior _ _ hx]
  unfold rawStep idPotential
  simp only [Equiv.refl_apply,propose_interior x hx,Bool.false_eq_true,if_false,if_true]
  push_cast
  ring



end PS
