import AlternateModel
noncomputable section
open MeasureTheory Set Finset
namespace PairSampling
variable {P : SamplingLaw} {p : Dist}
lemma sliceMass [IsProbabilityMeasure P] (E : Set Omega) (he : MeasurableSet E)
    (B : Set ℕ) (i : ℕ) (g : ℕ → ℝ) (hb : ∀ w ∈ E, w i ∈ B)
    (hg : ∀ x ∈ B, P.real (E ∩ {w | w i = x}) = g x) :
    P.real E = mass g B := by
  let F := fun x : ℕ => E ∩ {w : Omega | w i = x}
  have hm (x : ℕ) : MeasurableSet (F x) :=
    he.inter ((coordinate_meas i) (measurableSet_singleton x))
  have hd : Pairwise (fun x y => Disjoint (F x) (F y)) := by
    intro x y h
    exact Set.disjoint_left.mpr fun w u v => h (Eq.trans (Eq.symm u.2) v.2)
  have heq : E = ⋃ x, F x := by ext w; simp [F]
  calc
    P.real E = P.real (⋃ x, F x) := congrArg P.real heq
    _ = ∑' x, P.real (F x) := by
      simp only [measureReal_def]
      rw [measure_iUnion hd hm, ← ENNReal.tsum_toReal_eq (fun _ => measure_ne_top _ _)]
    _ = mass g B := by
      apply tsum_congr; intro x
      by_cases hx : x ∈ B
      · simpa [mask,hx,F] using hg x hx
      · have : F x = ∅ := Set.eq_empty_of_forall_notMem fun w h =>
          hx ((show w i = x from h.2) ▸ hb w h.1)
        simp [this,mask,hx]

lemma edgeMass [IsProbabilityMeasure P] (h : IID p P) (B : Set ℕ) (i j : ℕ) :
    P.real (edgeEvent B i j) = mass (fun x => p.p x ^ 2) B := by
  apply sliceMass _ (edge_meas B i j) B (2*i) _ (fun _ hw => hw.2)
  intro x hx
  have he : edgeEvent B i j ∩ {w : Omega | w (2*i) = x} =
      atoms {2*i,2*j+1} (fun _ => x) := by
    ext w; simp [edgeEvent, atoms] <;> aesop
  rw [he, h.2]
  simp [show 2*i ≠ 2*j+1 by omega, sq]
