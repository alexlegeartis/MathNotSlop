import Rank
import Common
import Curve
import Internal
import Mathlib.Analysis.Normed.Module.FiniteDimension
open Filter Set Topology
namespace Honey
noncomputable section
theorem localFamily {t : ℝ} (R : RankWitness t) {ρ : ℝ} (hρ : 0<ρ) :
    ∃ (mark : Fin 19 → Fin 6) (U : Set ℝ) (γ : ℝ → Move),
      U.Infinite ∧
      (∀ x ∈ U, constraint t (γ x)=constraint t 0 ∧ ‖γ x‖<ρ) ∧
      (∀ i, InjOn (fun x => edgeLen t (γ x) i (mark i)) U) ∧
      (∀ x ∈ U, ∀ i j : Fin 19, i≠j → ∀ σ : Fin 6 ≃ Fin 6, dihedral σ →
        ∃ k, edgeLen t (γ x) i k ≠ edgeLen t (γ x) j (σ k)) := by
  classical
  obtain ⟨v,hv,hL⟩ := Fair.common R.M R.L R.probesNonzero
  obtain ⟨r,hr⟩ := R.M.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr R.surjective)
  let r' := r.toContinuousLinearMap
  have hr' : ∀ y, R.M (r' y) = y := by
    intro y
    exact LinearMap.congr_fun hr y
  obtain ⟨γ,hγ,γd,hγf⟩ := Fair.curve (constraint t) R.M r' R.derivative hr' v hv
  have H (j : Probe) : HasStrictDerivAt (fun x => selectedProbe t R.mark R.pick j (γ x)) (R.L j v) 0 :=
    (R.probesDerivative j).comp_hasStrictDerivAt_of_eq 0 γd hγ.symm
  have hinj (j : Probe) : ∃ U ∈ 𝓝 (0:ℝ), InjOn (fun x => selectedProbe t R.mark R.pick j (γ x)) U :=
    Fair.inj_near (H j) (hL j)
  choose V hV hVi using hinj
  let S : Set ℝ := {x | constraint t (γ x)=constraint t 0 ∧ ‖γ x‖<ρ ∧ ∀ j, x ∈ V j}
  have E : Iio ρ ∈ 𝓝 ‖γ 0‖ := by rw [hγ,norm_zero]; exact Iio_mem_nhds hρ
  have hs₀ : ∀ᶠ x in 𝓝 (0:ℝ), ‖γ x‖<ρ :=
    γd.hasDerivAt.continuousAt.norm.tendsto.eventually E
  have hs : S ∈ 𝓝 (0:ℝ) := hγf.and (hs₀.and (eventually_all.mpr hV))
  have hsInf := infinite_of_mem_nhds (0:ℝ) hs
  have hsi (j : Probe) : InjOn (fun x => selectedProbe t R.mark R.pick j (γ x)) S :=
    (hVi j).mono (fun x hx => hx.2.2 j)
  let U : Set ℝ := {x ∈ S | ∀ q : PairTest, selectedProbe t R.mark R.pick (.inr q) (γ x)≠0}
  have hU : U.Infinite := Fair.avoid_internal hsInf _ (fun j : PairTest => hsi (.inr j))
  refine ⟨R.mark,U,γ,hU,?_,?_,?_⟩
  · intro x hx; exact ⟨hx.1.1,hx.1.2.1⟩
  · intro i
    exact (hsi (.inl i)).mono (fun _ hx => hx.1)
  · intro x hx i j hij σ hσ
    let q : PairTest := ⟨(i,j,σ),hij,hσ⟩
    exact ⟨R.pick q, sub_ne_zero.mp (hx.2 q)⟩
end
end Honey
