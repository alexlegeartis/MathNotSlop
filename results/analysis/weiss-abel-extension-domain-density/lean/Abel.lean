import Abel.Averages
import Abel.Domain

/-!
# George Weiss's conjecture on p. 43 of *Regular linear systems with feedback* (1994)

The graph is defined by the right derivative, the ray by ordinary bounded
inverses, and the domain by existence of the strong limit (5.8). The metric
in `weiss` is precisely (5.9), as recorded by `C0.Ray.dist_eq`.
-/

noncomputable section
open Filter Topology

namespace Abel

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {a : ℝ}

/-- The density statement in epsilon form, for any choice of the resolvents. -/
theorem weiss_eps {S : C0 X} (P : S.Ray a) (C : S.graph →L[ℝ] Y)
    {x : X} (hx : x ∈ P.domain C) {ε : ℝ} (hε : 0 < ε) :
    ∃ z ∈ Set.range S.j, z - x ∈ P.domain C ∧
      ‖z - x‖ + sSup ((fun s => ‖P.F C s (z - x)‖) '' Set.Ici a) < ε := by
  obtain ⟨m, hm⟩ := ((P.convergence C hx).eventually (gt_mem_nhds hε)).exists
  have hz := Set.mem_range_self (f := S.j) (P.mean x m (upper m))
  exact ⟨_, hz, (P.domain C).sub_mem (P.inclusion C hz) hx, hm⟩

/-- The inclusion of the generator domain has dense range in the strong Abel domain.
The cutoff may be any real number whose upper ray is in the resolvent set. -/
theorem weiss (S : C0 X) (C : S.graph →L[ℝ] Y) (hρ : ∀ s, a ≤ s → S.InResolvent s) :
    DenseRange ((S.ofResolvent hρ).embed C) := by
  let P := S.ofResolvent hρ
  apply Metric.denseRange_iff.mpr
  intro x ε hε
  obtain ⟨_, ⟨z, rfl⟩, _, hz⟩ := weiss_eps P C (P.vector_mem C x) hε
  refine ⟨z, ?_⟩
  rw [dist_comm, C0.Ray.dist_eq]
  exact hz

section Complex

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The same right derivative graph as a complex vector space. -/
def complexGraph (T : ℝ → E →L[ℂ] E) : Submodule ℂ (E × E) where
  carrier := {p | HasDerivWithinAt (fun t => T t p.1) p.2 (Set.Ici 0) 0}
  zero_mem' := by simpa using hasDerivWithinAt_const (0 : ℝ) (Set.Ici 0) (0 : E)
  add_mem' := by
    intro p q hp hq
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, map_add] at *
    exact hp.add hq
  smul_mem' := by
    intro r p hp
    simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, map_smul] at *
    exact hp.const_smul r

/-- Complex data, including complex Hilbert spaces, by restriction of scalars.
Real time, the real resolvent ray and all norms are unchanged. -/
theorem weiss_complex [CompleteSpace E] (T : ℝ → E →L[ℂ] E)
    (h0 : ∀ x, T 0 x = x)
    (hadd : ∀ t u, 0 ≤ t → 0 ≤ u → ∀ x, T (t + u) x = T t (T u x))
    (hcont : ∀ x, ContinuousOn (fun t => T t x) (Set.Ici 0))
    (C : complexGraph T →L[ℂ] F)
    (hρ : ∀ s, a ≤ s → ∃ B : E →L[ℂ] E,
      (∀ x, HasDerivWithinAt (fun t => T t (B x)) (s • B x - x) (Set.Ici 0) 0) ∧
      ∀ x y, HasDerivWithinAt (fun t => T t x) y (Set.Ici 0) 0 → B (s • x - y) = x) :
    let S : C0 E := ⟨fun t => (T t).restrictScalars ℝ, h0, hadd, hcont⟩
    let P := S.ofResolvent (a := a) (fun s hs =>
      ⟨(hρ s hs).choose.restrictScalars ℝ, (hρ s hs).choose_spec⟩)
    let C' : S.graph →L[ℝ] F := C.restrictScalars ℝ
    DenseRange (P.embed C') := by
  let S : C0 E := ⟨fun t => (T t).restrictScalars ℝ, h0, hadd, hcont⟩
  let C' : S.graph →L[ℝ] F := C.restrictScalars ℝ
  exact weiss S C' (a := a) (fun s hs =>
    ⟨(hρ s hs).choose.restrictScalars ℝ, (hρ s hs).choose_spec⟩)

end Complex

#print axioms C0.Ray.convergence
#print axioms C0.Ray.dist_eq
#print axioms weiss_eps
#print axioms weiss
#print axioms weiss_complex
end Abel
