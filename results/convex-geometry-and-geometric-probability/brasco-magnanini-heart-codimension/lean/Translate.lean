import FoldMeasure
import Mathlib.MeasureTheory.Group.Measure
namespace BM
open Set MeasureTheory
open scoped RealInnerProductSpace
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem plane_shift (M u x : V) (a : ℝ) (hu : ‖u‖ = 1) :
    planeReflect u (a - ⟪u,M⟫) (x-M) = planeReflect u a x - M := by
  rw [planeReflect_formula _ _ _ hu, planeReflect_formula _ _ _ hu,inner_sub_right,
    sub_sub_sub_cancel_right]
  abel

theorem fold_shift (K : Set V) (M u : V) (a : ℝ) (hu : ‖u‖ = 1) :
    folds ((fun x => x-M) '' K) u (a - ⟪u,M⟫) ↔ folds K u a := by
  constructor
  · intro h y hy
    obtain ⟨x,⟨hx,hax⟩,rfl⟩ := hy
    have hc : x-M ∈ cap ((fun x => x-M) '' K) u (a - ⟪u,M⟫) :=
      ⟨⟨x,hx,rfl⟩, by rw [inner_sub_right]; exact sub_le_sub_right hax _⟩
    have ht := h (Set.mem_image_of_mem (planeReflect u (a - ⟪u,M⟫)) hc)
    rw [plane_shift M u x a hu] at ht
    obtain ⟨z,hz,he⟩ := ht
    have hz' : z = planeReflect u a x := by simpa using congrArg (fun v : V => v + M) he
    exact hz' ▸ hz
  · intro h y hy
    obtain ⟨_,⟨⟨x,hx,rfl⟩,hax⟩,rfl⟩ := hy
    rw [plane_shift M u x a hu]
    rw [inner_sub_right] at hax
    exact ⟨planeReflect u a x,h ⟨x,⟨hx,by linarith⟩,rfl⟩,rfl⟩

theorem threshold_shift (K : Set V) (hK : IsCompact K) (hne : K.Nonempty)
    (M u : V) (hu : ‖u‖ = 1) :
    threshold K u = threshold ((fun x => x-M) '' K) u + ⟪u,M⟫ := by
  let L := (fun x : V => x-M) '' K
  have hc : IsCompact L := hK.image (continuous_id.sub continuous_const)
  have hn : L.Nonempty := hne.image _
  have h₁ := threshold_le L hc hn u hu _ ((fold_shift K M u _ hu).mpr
    (threshold_allowed K hK hne u hu))
  have h₂ := threshold_le K hK hne u hu (threshold L u + ⟪u,M⟫)
    ((fold_shift K M u _ hu).mp (by rw [add_sub_cancel_right]; exact threshold_allowed L hc hn u hu))
  exact le_antisymm h₂ (by change threshold L u + _ ≤ _; linarith)

variable [MeasurableSpace V] [BorelSpace V]
theorem center_integral (K : Set V) (hc : IsCompact K) (M : V)
    (hm : (∫ x in K, x ∂volume) = volume.real K • M) :
    (∫ x in (fun x => x-M) '' K, x ∂volume) = 0 := by
  simp only [sub_eq_add_neg]
  have emb : MeasurableEmbedding (fun x : V => x + -M) :=
    (Homeomorph.addRight (-M)).measurableEmbedding
  rw [(measurePreserving_add_right volume (-M)).setIntegral_image_emb emb (fun x : V => x) K]
  haveI : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hc.measure_lt_top (μ := volume)⟩
  have hi:IntegrableOn (fun x:V=>x) K volume := continuous_id.continuousOn.integrableOn_compact hc
  have hj:Integrable (fun _:V=>-M) (volume.restrict K):=integrable_const _
  rw [integral_add hi hj,hm,setIntegral_const,smul_neg,add_neg_cancel]
end BM
