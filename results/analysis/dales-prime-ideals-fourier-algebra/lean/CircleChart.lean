import Dual
open MeasureTheory
namespace Dales
noncomputable section
def intChar (z : Circle) : Dual ℤ :=
  ⟨fun n => z^n, zpow_zero z, fun a b => zpow_add z a b⟩
def intEquiv : Dual ℤ ≃* Circle where
  toFun ψ := ψ 1
  invFun := intChar
  left_inv ψ := by
    apply DFunLike.ext
    intro n
    change (ψ 1)^n = ψ n
    simpa using (AddChar.map_zsmul_eq_zpow ψ n 1).symm
  right_inv z := by change z^(1:ℤ)=z; simp
  map_mul' _ _ := rfl
def intChart : Dual ℤ ≃ₜ Circle where
  toEquiv := intEquiv.toEquiv
  continuous_toFun := eval_continuous ℤ 1
  continuous_invFun := by
    apply continuous_induced_rng.2
    exact continuous_pi fun n => continuous_zpow n
lemma kernel_int (n : ℤ) (ψ : Dual ℤ) :
    char ℤ n ψ = (intChart ψ : ℂ)^(-n) := by
  rw [char_apply, ← Circle.coe_zpow]
  exact congrArg (fun z : Circle => (z:ℂ))
    (show ψ (-n) = (ψ 1)^(-n) by simpa using AddChar.map_zsmul_eq_zpow ψ (-n) 1)

section
variable [MeasurableSpace Circle] [BorelSpace Circle]
lemma int_fourier (ν : Measure Circle) (hν : MeasurePreserving intChart (haar ℤ) ν)
    (a : ℤ → ℂ) :
    a ∈ actualA ℤ ↔ ∃ g : Circle → ℂ, Integrable g ν ∧
      ∀ n : ℤ, a n = ∫ z, g z * (z:ℂ)^(-n) ∂ν := by
  have he : MeasurableEmbedding intChart := intChart.toMeasurableEquiv.measurableEmbedding
  have eq (g : Circle → ℂ) (n : ℤ) :
      l1coeff ℤ (g ∘ intChart) n = ∫ z, g z * (z:ℂ)^(-n) ∂ν := by
    unfold l1coeff
    simp_rw [kernel_int]
    exact hν.integral_comp he (fun z : Circle => g z * (z:ℂ)^(-n))
  constructor
  · rintro ⟨f,hf,rfl⟩
    let g := f ∘ intChart.symm
    have hg : g ∘ intChart = f := by funext ψ; simp [g]
    refine ⟨g,(hν.integrable_comp_emb he).mp (by rwa [hg]),?_⟩
    intro n
    simpa only [hg] using eq g n
  · rintro ⟨g,hg,h⟩
    exact ⟨g ∘ intChart,(hν.integrable_comp_emb he).mpr hg,
      funext fun n => (h n).trans (eq g n).symm⟩
end
end
end Dales
