import CZero
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.LocallyConvex.WeakSpace
open Filter Topology Set NormedSpace
namespace Helson
noncomputable section
abbrev Reflexive (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℂ Y] : Prop := Function.Surjective (inclusionInDoubleDual ℂ Y)
-- Classical identification c0(ℤ)' = ℓ¹(ℤ), bilinear complex dual convention.
def C0Dual : Prop := ∀ f : C0 →L[ℂ] ℂ, ∃ a : ℤ → ℂ, Summable (fun n => ‖a n‖) ∧ ∀ g : C0, f g=∑' n : ℤ, a n*g n
lemma shift_weak (D : C0Dual) (g : C0) (f : C0 →L[ℂ] ℂ) : Tendsto (fun n : ℤ => f (shift n g)) cofinite (𝓝 0) := by
  obtain ⟨a,hs,ha⟩ := D f
  simp only [ha,shift_apply]
  have H := tendsto_tsum_of_dominated_convergence (f:=fun n k : ℤ => a k*g (k+n)) (g:=fun _ => (0:ℂ))
    (bound:=fun k=>‖a k‖*‖g‖) (hs.mul_right ‖g‖) (fun k => by simpa only [mul_zero,shift_apply] using (tendsto_const_nhds (x:=a k)).mul (shift_coord_tendsto g k))
    (Eventually.of_forall fun n k => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (coord_le g _) (norm_nonneg _))
  simpa only [tsum_zero] using H
lemma weak_eval {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] (f : Y →L[ℂ] ℂ) :
    Continuous (fun x : WeakSpace ℂ Y => f ((toWeakSpace ℂ Y).symm x)) := by
  exact WeakBilin.eval_continuous (topDualPairing ℂ Y).flip f
lemma weak_null {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {ι : Type*} {l : Filter ι} {f : ι→Y}
    (h : ∀ F : Y →L[ℂ] ℂ, Tendsto (fun n => F (f n)) l (𝓝 0)) :
    Tendsto (fun n => toWeakSpace ℂ Y (f n)) l (𝓝 0) := by
  apply (WeakBilin.tendsto_iff_forall_eval_tendsto (B:=(topDualPairing ℂ Y).flip) ?_).mpr
  · intro F
    change Tendsto (fun n=>F (f n)) l (𝓝 (F 0))
    rw [map_zero]; exact h F
  · intro x y he
    by_contra hn
    obtain ⟨F,hF⟩ := SeparatingDual.exists_separating_of_ne (R:=ℂ) hn
    exact hF (DFunLike.congr_fun he F)
lemma reflex_compact {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] (hr : Reflexive Y) (A : Set Y)
    (hA : Bornology.IsBounded A) : IsCompact (closure (toWeakSpace ℂ Y '' A)) := by
  apply NormedSpace.isCompact_closure_of_isBounded ℂ Y
  · simpa only [Set.preimage_image_eq _ (toWeakSpace ℂ Y).injective] using hA
  · have H : Set.range (inclusionInDoubleDualWeak ℂ Y) = Set.univ := by
      rw [Set.range_eq_univ]
      intro F
      obtain ⟨y,hy⟩ := hr ((StrongDual.toWeakDual (𝕜:=ℂ) (E:=StrongDual ℂ Y)).symm F)
      exact ⟨toWeakSpace ℂ Y y,by change StrongDual.toWeakDual (inclusionInDoubleDual ℂ Y y) = F; rw [hy]; simp⟩
    rw [H]; exact Set.subset_univ _
lemma weak_from_coords {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] (hr : Reflexive Y)
    (J : Y →L[ℂ] C0) (hinj : Function.Injective J) (y : ℤ→Y) (hb : ∃ C : ℝ, ∀ n, ‖y n‖≤C)
    (hc : ∀ k : ℤ, Tendsto (fun n=>J (y n) k) cofinite (𝓝 0)) (F : Y →L[ℂ] ℂ) :
    Tendsto (fun n=>F (y n)) cofinite (𝓝 0) := by
  have Hb : Bornology.IsBounded (Set.range y) := isBounded_iff_forall_norm_le.mpr (by obtain ⟨C,hC⟩:=hb; exact ⟨C,by rintro x ⟨n,rfl⟩; exact hC n⟩)
  let A := closure (toWeakSpace ℂ Y '' Set.range y)
  have hA : IsCompact A := reflex_compact hr _ Hb
  have H : Tendsto (fun n=>toWeakSpace ℂ Y (y n)) cofinite (𝓝 0) := by
    apply hA.tendsto_nhds_of_unique_mapClusterPt (Eventually.of_forall fun n=>subset_closure ⟨y n,⟨n,rfl⟩,rfl⟩)
    intro x hx hcl
    change (toWeakSpace ℂ Y).symm x=0
    apply hinj
    ext k
    let L := (coord k).comp J
    have Hk := hcl.tendsto_comp (weak_eval L).continuousAt
    have Hk' : MapClusterPt (J ((toWeakSpace ℂ Y).symm x) k) cofinite (fun n=>J (y n) k) := Hk
    change (𝓝 (J ((toWeakSpace ℂ Y).symm x) k) ⊓ Filter.map (fun n=>J (y n) k) cofinite).NeBot at Hk'
    letI := Hk'
    have h₁ : Tendsto id (𝓝 (J ((toWeakSpace ℂ Y).symm x) k) ⊓ Filter.map (fun n=>J (y n) k) cofinite) (𝓝 (J ((toWeakSpace ℂ Y).symm x) k)) := tendsto_id.mono_left inf_le_left
    have h₂ : Tendsto id (𝓝 (J ((toWeakSpace ℂ Y).symm x) k) ⊓ Filter.map (fun n=>J (y n) k) cofinite) (𝓝 0) := (show Tendsto id (Filter.map (fun n=>J (y n) k) cofinite) (𝓝 0) from by change Filter.map (fun n=>J (y n) k) cofinite ≤ 𝓝 0; exact hc k).mono_left inf_le_right
    rw [map_zero]; exact tendsto_nhds_unique h₁ h₂
  have H2 := ((weak_eval F).tendsto 0).comp H
  change Tendsto (fun n=>F (y n)) cofinite (𝓝 (F 0)) at H2
  simpa only [map_zero] using H2
end
end Helson
