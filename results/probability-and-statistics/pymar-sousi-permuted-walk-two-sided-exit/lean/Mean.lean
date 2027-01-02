import Hitting
import Potential

noncomputable section
open MeasureTheory
open scoped Classical ENNReal
namespace PS

theorem tau_agree {S : Type*} (p q : S→Bool→S) (hit : S→Prop)
    (h : ∀ s,¬hit s→∀ b,p s b=q s b) (s : S) (ω : ℕ→Bool) :
    tau p hit s ω=tau q hit s ω := by
  have h' : ∀ s,¬hit s→∀ b,q s b=p s b := fun x hx b=>(h x hx b).symm
  unfold tau
  by_cases hp : ∃ t,hit (run p s ω t)
  · have eq := run_agree_before p q hit h s ω (Nat.find hp) (fun t ht=>Nat.find_min hp ht)
    have hq : ∃ t,hit (run q s ω t) := ⟨Nat.find hp,eq ▸ Nat.find_spec hp⟩
    have eq' := run_agree_before q p hit h' s ω (Nat.find hq) (fun t ht=>Nat.find_min hq ht)
    have hle : Nat.find hq ≤ Nat.find hp := Nat.find_min' hq (eq ▸ Nat.find_spec hp)
    have hge : Nat.find hp ≤ Nat.find hq := Nat.find_min' hp (eq' ▸ Nat.find_spec hq)
    rw [dif_pos hp,dif_pos hq,le_antisymm hge hle]
  · have hq : ¬∃ t,hit (run q s ω t) := by
      rintro ⟨t,ht⟩
      have eq := run_agree_before p q hit h s ω t (fun k _ hk=>hp ⟨k,hk⟩)
      exact hp ⟨t,eq.symm ▸ ht⟩
    rw [dif_neg hp,dif_neg hq]

-- The expected first hitting time in the literal reflected chain equals the one computed
-- using the absorbed transition rule.
def mean {n : ℕ} (σ : State n ≃ State n) (s : State n) : ℝ≥0∞ := exitMean (rawStep σ) boundary s

theorem mean_eq_stopped {n : ℕ} (σ : State n ≃ State n) (s : State n) :
    mean σ s=exitMean (step σ) boundary s := by
  unfold mean exitMean
  apply lintegral_congr
  intro ω
  exact tau_agree (rawStep σ) (step σ) boundary (fun x hx b=>(step_interior σ x hx b).symm) s ω

-- The raw hitting time is measurable by pathwise equality with the stopped one.
theorem raw_tau_meas {n : ℕ} (σ : State n ≃ State n) (s : State n) :
    Measurable (tau (rawStep σ) boundary s) := by
  have he : tau (rawStep σ) boundary s=tau (step σ) boundary s :=
    funext (tau_agree (rawStep σ) (step σ) boundary (fun x hx b=>(step_interior σ x hx b).symm) s)
  rw [he]
  exact tau_meas (step σ) boundary (step_absorbs σ) s

theorem raw_hit_ae {n : ℕ} (σ : State n ≃ State n) (s : State n)
    (h : mean σ s ≠ ∞) : ∀ᵐ ω ∂coinStream, ∃ t, boundary (run (rawStep σ) s ω t) := by
  have H := ae_lt_top (μ:=coinStream) (raw_tau_meas σ s) h
  filter_upwards [H] with ω hw
  by_contra hn
  have e : tau (rawStep σ) boundary s ω = ∞ := by simp [tau,hn]
  exact hw.ne e

theorem identity_vector (n : ℕ) (x : State n) : mean (Equiv.refl (State n)) x=ENNReal.ofReal (idPotential x) := by
  rw [mean_eq_stopped,exitMean_bellman (step (Equiv.refl (State n))) boundary (fun _=>True)
    (fun _ _ _=>trivial) (step_absorbs _) idPotential ((n:ℝ)^2)
    (fun x _=>id_nonneg x) (fun x _=>id_bound x) (fun x _ hx=>id_zero x hx)
    (fun x _ hx=>id_bellman x hx) _ trivial]

theorem identity_mean (n : ℕ) : mean (Equiv.refl (State n)) (start n)=((n:ℝ≥0∞)^2) := by
  rw [identity_vector]
  unfold idPotential start
  simp [ENNReal.ofReal_pow (by positivity : 0 ≤ (n:ℝ))]

theorem odd_vector (r : ℕ) (x : State (oddRad r)) (hx : oddInvariant x) :
    mean (oddPerm r) x=ENNReal.ofReal (oddPotential x) := by
  rw [mean_eq_stopped,exitMean_bellman (step (oddPerm r)) boundary oddInvariant
    (odd_invariant r) (step_absorbs _) oddPotential (oddBound r)
    (fun x _=>odd_pot_nonneg r x) (fun x _=>odd_pot_bound r x) (odd_pot_zero r) (odd_bellman r)
    _ hx]

theorem odd_mean (r : ℕ) : mean (oddPerm r) (start (oddRad r))=(oddRad r:ℝ≥0∞)*(oddRad r+1:ℝ≥0∞) := by
  rw [odd_vector r _ (odd_start_inv r)]
  unfold oddPotential start label
  simp [ENNReal.ofReal_mul (by positivity : 0 ≤ (oddRad r:ℝ)),ENNReal.ofReal_add (by positivity : 0 ≤ (oddRad r:ℝ)) zero_le_one]

theorem witness3_vector (x : State 3) : mean perm3 x=ENNReal.ofReal (pot3 x) := by
  rw [mean_eq_stopped,exitMean_bellman (step perm3) boundary (fun _=>True)
    (fun _ _ _=>trivial) (step_absorbs _) pot3 14
    (fun x _=>(pot3_bounds x).1) (fun x _=>(pot3_bounds x).2)
    (fun x _ hx=>pot3_zero x hx) (fun x _ hx=>pot3_bellman x hx) _ trivial]

theorem witness3_mean : mean perm3 (start 3)=14 := by
  rw [witness3_vector]
  norm_num [pot3,start]

end PS
