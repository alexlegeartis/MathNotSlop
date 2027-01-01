import FinalFacts
open Filter Topology Set NormedSpace TopologicalSpace MeasureTheory
namespace Helson
noncomputable section
structure Counterexample where
  X : Type
  [normed : NormedAddCommGroup X]
  [module : NormedSpace ℂ X]
  [complete : CompleteSpace X]
  [separable : SeparableSpace X]
  reflexive : Reflexive X
  infinite : ¬FiniteDimensional ℂ X
  nonzero : ∃ x : X, x≠0
  A : ℤ → X →L[ℂ] X
  zero : ∀ x, A 0 x=x
  add : ∀ n m x, A n (A m x)=A (n+m) x
  strict : ∀ x : X, x≠0 → ‖A 1 x‖<‖x‖
  adjstrict : ∀ f : StrongDual ℂ X, f≠0 → ‖dual (A 1) f‖<‖f‖
  boundedBelow : ∃ c : ℝ, 0<c ∧ (∀ n x, c*‖x‖≤‖A n x‖) ∧ (∀ n f, c*‖f‖≤‖dual (A n) f‖)
  weak : ∀ x (F : StrongDual ℂ X), Tendsto (fun n : ℤ=> F (A n x)) cofinite (𝓝 0)
  adjweak : ∀ f (F : StrongDual ℂ (StrongDual ℂ X)), Tendsto (fun n : ℤ=>F (dual (A n) f)) cofinite (𝓝 0)
  helson : isHelson (spectrum ℂ (A 1))
  null : circleNull (spectrum ℂ (A 1))
attribute [instance] Counterexample.normed Counterexample.module Counterexample.complete Counterexample.separable
lemma A_pow (H : Counterexample) (n : ℕ) (x : H.X) : H.A (n:ℤ) x=((H.A 1)^n) x := by
  induction n with
  | zero => exact H.zero x
  | succ n ih =>
    rw [pow_succ',Nat.cast_succ,← add_comm 1 (n:ℤ),← H.add,ih]
    rfl
lemma adjpow (H : Counterexample) (n : ℕ) (f : StrongDual ℂ H.X) : dual (H.A (n:ℤ)) f=((dual (H.A 1))^n) f := by
  apply ContinuousLinearMap.ext
  intro x
  induction n generalizing f with
  | zero => exact congrArg f (H.zero x)
  | succ n ih =>
    rw [pow_succ (dual (H.A 1)),Nat.cast_succ]
    change f (H.A ((n:ℤ)+1) x)=(((dual (H.A 1))^n) (dual (H.A 1) f)) x
    rw [← ih,dual_apply,dual_apply,H.add 1 n,add_comm 1 (n:ℤ)]
lemma invertible (H : Counterexample) : IsUnit (H.A 1) := by
  refine ⟨⟨H.A 1,H.A (-1),?_,?_⟩,rfl⟩
  · apply ContinuousLinearMap.ext; intro x
    change H.A 1 (H.A (-1) x)=x
    rw [H.add,show (1:ℤ)+(-1)=0 by decide,H.zero]
  · apply ContinuousLinearMap.ext; intro x
    change H.A (-1) (H.A 1 x)=x
    rw [H.add,show (-1:ℤ)+1=0 by decide,H.zero]
lemma contraction (H : Counterexample) (x : H.X) : ‖H.A 1 x‖≤‖x‖ := by
  by_cases hx : x=0
  · simp [hx]
  · exact (H.strict x hx).le
lemma contraction_opNorm (H : Counterexample) : ‖H.A 1‖≤1 := (H.A 1).opNorm_le_bound zero_le_one fun x=>by simpa only [one_mul] using contraction H x
lemma cni_adjoint (H : Counterexample) (P : Submodule ℂ (StrongDual ℂ H.X))
    (hiso : ∀ x∈P, ‖dual (H.A 1) x‖=‖x‖) : P=⊥ := by
  apply le_antisymm _ bot_le
  intro x hx
  change x=0
  by_contra hn
  exact (H.adjstrict x hn).ne (hiso x hx)
lemma nondecay (H : Counterexample) (x : H.X) (hx : x≠0) : ¬Tendsto (fun n : ℕ=>((H.A 1)^n) x) atTop (𝓝 0) := by
  obtain ⟨c,hc,hl,_⟩:=H.boundedBelow
  intro h
  have hn := (continuous_norm.tendsto (0:H.X)).comp h
  simp only [Function.comp_def,norm_zero] at hn
  have H' : c*‖x‖≤0 := le_of_tendsto_of_tendsto' tendsto_const_nhds hn (fun n=>by rw [← A_pow H n x]; exact hl n x)
  exact (mul_pos hc (norm_pos_iff.mpr hx)).not_ge H'
lemma nondecay_adjoint (H : Counterexample) (f : StrongDual ℂ H.X) (hf : f≠0) : ¬Tendsto (fun n : ℕ=>((dual (H.A 1))^n) f) atTop (𝓝 0) := by
  obtain ⟨c,hc,_,hl⟩:=H.boundedBelow
  intro h
  have hn := (continuous_norm.tendsto (0:StrongDual ℂ H.X)).comp h
  simp only [Function.comp_def,norm_zero] at hn
  have H' : c*‖f‖≤0 := le_of_tendsto_of_tendsto' tendsto_const_nhds hn (fun n=>by rw [← adjpow H n f]; exact hl n f)
  exact (mul_pos hc (norm_pos_iff.mpr hf)).not_ge H'
lemma not_strongly_stable (H : Counterexample) : ¬ ∀ x : H.X, Tendsto (fun n : ℕ=>((H.A 1)^n) x) atTop (𝓝 0) := by
  obtain ⟨x,hx⟩:=H.nonzero
  exact fun h=>nondecay H x hx (h x)
lemma boundary_full (H : Counterexample) : spectrum ℂ (H.A 1) ∩ unitCircle = spectrum ℂ (H.A 1) := inter_eq_left.mpr H.helson.2.1
lemma boundary_helson (H : Counterexample) : isHelson (spectrum ℂ (H.A 1) ∩ unitCircle) := by rw [boundary_full]; exact H.helson
lemma boundary_null (H : Counterexample) : circleNull (spectrum ℂ (H.A 1) ∩ unitCircle) := by rw [boundary_full]; exact H.null
end
end Helson
