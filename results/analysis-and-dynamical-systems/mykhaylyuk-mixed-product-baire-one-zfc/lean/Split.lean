import Core
import Mathlib.LinearAlgebra.Finsupp.SumProd
namespace Mykh
noncomputable section
variable {ι κ : Type*}
lemma all_linear (T : (ι →₀ ℝ) →ₗ[ℝ] ℝ) : Continuous (fun a : E ι => T (raw a)) := by
  let c := fun i => T (Finsupp.single i 1)
  have h : T = (B ι).flip c := by
    ext i
    change T (Finsupp.single i 1) = L c (weak (Finsupp.single i 1))
    rw [L_single,one_mul]
  rw [h]
  exact L_cont c
lemma weak_map (T : (ι →₀ ℝ) →ₗ[ℝ] (κ →₀ ℝ)) :
    Continuous (fun a : E ι => weak (T (raw a))) := by
  apply WeakBilin.continuous_of_continuous_eval (B κ)
  intro c
  exact all_linear (((B κ).flip c).comp T)
def splitHomeo (ι κ : Type*) : E (ι ⊕ κ) ≃ₜ E ι × E κ := by
  let e : (ι ⊕ κ →₀ ℝ) ≃ₗ[ℝ] (ι →₀ ℝ) × (κ →₀ ℝ) := Finsupp.sumFinsuppLEquivProdFinsupp ℝ
  refine { toEquiv := e.toEquiv, continuous_toFun := ?_, continuous_invFun := ?_ }
  · change Continuous (fun a : E (ι ⊕ κ) => (weak (e (raw a)).1,weak (e (raw a)).2))
    exact (weak_map ((LinearMap.fst ℝ _ _).comp e.toLinearMap)).prodMk
      (weak_map ((LinearMap.snd ℝ _ _).comp e.toLinearMap))
  · let T := e.symm.toLinearMap
    let A := T.comp (LinearMap.inl ℝ _ _)
    let D := T.comp (LinearMap.inr ℝ _ _)
    have eq : (fun z : E ι × E κ => weak (e.symm (raw z.1,raw z.2))) =
        fun z => weak (A (raw z.1)) + weak (D (raw z.2)) := by
      funext z
      change T (raw z.1,raw z.2) = T (raw z.1,0)+T (0,raw z.2)
      rw [← map_add]; simp
    change Continuous (fun z : E ι × E κ => weak (e.symm (raw z.1,raw z.2)))
    rw [eq]
    exact ((weak_map A).comp continuous_fst).add ((weak_map D).comp continuous_snd)
end
end Mykh
