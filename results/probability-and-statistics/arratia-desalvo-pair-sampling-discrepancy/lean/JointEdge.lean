import AtomsEdge
noncomputable section
open MeasureTheory Set Finset
namespace PairSampling
variable {P : SamplingLaw} {p : Dist} [IsProbabilityMeasure P]
lemma jointEdge (h : IID p P) (B : Set ℕ) (i j k l : ℕ) :
    P.real (edgeEvent B i j ∩ edgeEvent B k l) =
    if i = k then (if j = l then mass (fun x => p.p x ^ 2) B else mass (fun x => p.p x ^ 3) B)
    else (if j = l then mass (fun x => p.p x ^ 3) B else (mass (fun x => p.p x ^ 2) B)^2) := by
  have hm := (edge_meas B i j).inter (edge_meas B k l)
  have parity (u v : ℕ) : 2*u ≠ 2*v+1 := by omega
  by_cases hik : i = k
  · subst k
    by_cases hjl : j = l
    · subst l; simp [edgeMass h]
    simp only [if_pos rfl,if_neg hjl]
    apply sliceMass _ hm B (2*i) _ (fun _ hw => hw.1.2)
    intro x hx
    have e : (edgeEvent B i j ∩ edgeEvent B i l) ∩ {w : Omega | w (2*i) = x} =
        atoms {2*i,2*j+1,2*l+1} (fun _ => x) := by
      ext w; simp [edgeEvent,atoms] <;> aesop
    rw [e,h.2]
    simp [parity,show 2*j+1 ≠ 2*l+1 by omega,hjl] <;> ring
  simp only [if_neg hik]
  by_cases hjl : j = l
  · subst l
    rw [if_pos rfl]
    apply sliceMass _ hm B (2*i) _ (fun _ hw => hw.1.2)
    intro x hx
    have e : (edgeEvent B i j ∩ edgeEvent B k j) ∩ {w : Omega | w (2*i) = x} =
        atoms {2*i,2*k,2*j+1} (fun _ => x) := by
      ext w; simp [edgeEvent,atoms] <;> aesop
    rw [e,h.2]
    simp [parity,show 2*i ≠ 2*k by omega,hik] <;> ring
  rw [if_neg hjl]
  let g := fun x => p.p x ^ 2
  have m : (mass g B)^2 = mass (fun x => g x * mass g B) B := by
    rw [sq]; unfold mass mask
    rw [← tsum_mul_right]
    apply tsum_congr; intro x; by_cases hx : x ∈ B <;> simp [hx]
  rw [m]
  apply sliceMass _ hm B (2*i) _ (fun _ hw => hw.1.2)
  intro x hx
  have mm : g x * mass g B = mass (fun y => g x * g y) B := by
    unfold mass mask
    rw [← tsum_mul_left]
    apply tsum_congr; intro y; by_cases hy : y ∈ B <;> simp [hy]
  rw [mm]
  apply sliceMass _ (hm.inter ((coordinate_meas (2*i)) (measurableSet_singleton x))) B (2*k) _
    (fun _ hw => hw.1.2.2)
  intro y hy
  let f := fun t : ℕ => if t = 2*i ∨ t = 2*j+1 then x else y
  have hki : 2*k ≠ 2*i := by omega
  have hlj : 2*l+1 ≠ 2*j+1 := by omega
  have e : ((edgeEvent B i j ∩ edgeEvent B k l) ∩ {w : Omega | w (2*i) = x}) ∩
      {w : Omega | w (2*k) = y} = atoms {2*i,2*j+1,2*k,2*l+1} f := by
    ext w
    simp [edgeEvent,atoms,f,hki,hlj,parity,(parity i l).symm,(Ne.symm hik),(Ne.symm hjl)] <;> aesop
  change P.real (((edgeEvent B i j ∩ edgeEvent B k l) ∩ {w : Omega | w (2*i) = x}) ∩ {w : Omega | w (2*k) = y})=_
  rw [e,h.2]
  simp [f,g,parity,(parity k j).symm,(parity i l).symm,hki,hki.symm,hlj,hlj.symm,
    hik,(Ne.symm hik),hjl,(Ne.symm hjl)] <;> ring
end PairSampling
