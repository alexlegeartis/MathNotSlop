import Filters
import Mathlib.SetTheory.Cardinal.Continuum
namespace Mir
open Cardinal
theorem selected_size : #P = 𝔠 := by
  have h : Function.Injective (fun p : P => (rep p).seq) := by
    intro p q e
    apply rep_inj
    change (rep p).seq = (rep q).seq at e
    generalize rep p = a at *
    generalize rep q = b at *
    cases a; cases b
    simp_all
  apply le_antisymm
  · calc
      #P ≤ #(ℕ → D) := mk_le_of_injective h
      _ = #D ^ ℵ₀ := by rw [← power_def,mk_nat]
      _ ≤ ℵ₀ ^ ℵ₀ := power_le_power_right (mk_le_aleph0_iff.mpr countable_D)
      _ = 𝔠 := aleph0_power_aleph0
  · have h' := mk_le_of_injective selected_branch_inj
    rwa [← power_def,mk_bool,mk_nat,two_power_aleph0] at h'

theorem binary_size : #(ℕ→Bool)=𝔠 := by
  rw [←power_def,mk_bool,mk_nat,two_power_aleph0]

noncomputable def codeEquiv : P ≃ (ℕ→Bool) :=
  Nonempty.some (Cardinal.eq.mp (selected_size.trans binary_size.symm))
noncomputable def code (p : P) : ℕ→Bool := codeEquiv p
theorem code_inj : Function.Injective code := codeEquiv.injective

abbrev X := D ⊕ P
theorem domain_size : #X=𝔠 := by
  rw [mk_sum]
  simp only [lift_id,selected_size]
  exact add_eq_right aleph0_le_continuum
    ((mk_le_aleph0_iff.mpr countable_D).trans aleph0_le_continuum)
end Mir
