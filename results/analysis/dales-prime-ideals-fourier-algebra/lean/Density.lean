import Realization
import CircleHaar
open Set Filter Topology MeasureTheory
namespace Dales
noncomputable section
universe u
variable {Γ : Type u} [AddCommGroup Γ]
theorem integrable_char_mul (f : Dual Γ→ℂ) (hf : Integrable f (haar Γ)) (γ : Γ) :
    Integrable (fun ψ => f ψ*char Γ γ ψ) (haar Γ) :=
    hf.mul_bdd (char Γ γ).continuous.aestronglyMeasurable
      (Eventually.of_forall fun ψ => (char_norm_apply Γ γ ψ).le)
theorem l1_sub (f g : Dual Γ→ℂ) (hf : Integrable f (haar Γ)) (hg : Integrable g (haar Γ)) :
    l1coeff Γ (f-g) = l1coeff Γ f-l1coeff Γ g := by
  funext γ
  unfold l1coeff
  simp only [Pi.sub_apply,sub_mul]
  exact integral_sub (integrable_char_mul f hf γ) (integrable_char_mul g hg γ)
def L1Dense (Γ : Type u) [AddCommGroup Γ] (P : Set (Γ→ℂ)) : Prop :=
  ∀ f : Dual Γ→ℂ, Integrable f (haar Γ) → ∀ ε : ℝ, 0<ε →
    ∃ g : Dual Γ→ℂ, Integrable g (haar Γ) ∧ l1coeff Γ g∈P ∧
      (∫ ψ, ‖f ψ-g ψ‖ ∂haar Γ)<ε
theorem actual_l1_dense (K : FourierKit Γ) (I : Ideal K.B)
    (hd : (K.D.A:Set K.B)⊆closure ((K.D.A:Set K.B)∩(I:Set K.B))) :
    L1Dense Γ (coeffIdeal K.D I) := by
  intro f hf ε hε
  have H : l1coeff Γ f∈actualA Γ := ⟨f,hf,rfl⟩
  rw [← K.R.A_rep] at H
  obtain ⟨x,hx,hxe⟩ := H
  obtain ⟨y,⟨hy,hyI⟩,hxy⟩ := Metric.mem_closure_iff.1 (hd hx) ε hε
  have Hy : K.D.ev y∈actualA Γ := K.R.A_rep ▸ ⟨y,hy,rfl⟩
  obtain ⟨g,hg,hye⟩ := Hy
  have he : K.D.ev (x-y)=l1coeff Γ (f-g) := by rw [map_sub,hxe,hye,l1_sub f g hf hg]
  have hn := K.R.A_norm (x-y) (f-g) (hf.sub hg) he
  refine ⟨g,hg,?_,?_⟩
  · rw [← hye]; exact (coeffIdeal_mem K.D I y).2 ⟨hy,hyI⟩
  · rw [dist_eq_norm,hn] at hxy
    exact hxy
local instance : MeasurableSpace Circle := borel Circle
local instance : BorelSpace Circle := ⟨rfl⟩
def circleCoeff (f : Circle→ℂ) : ℤ→ℂ := fun n => ∫ z, f z*(z:ℂ)^(-n) ∂circleHaar
def CircleL1Dense (P : Set (ℤ→ℂ)) : Prop :=
  ∀ f : Circle→ℂ, Integrable f circleHaar → ∀ ε : ℝ, 0<ε →
    ∃ g : Circle→ℂ, Integrable g circleHaar ∧ circleCoeff g∈P ∧
      (∫ z, ‖f z-g z‖ ∂circleHaar)<ε
theorem circle_coeff_transfer (f : Circle→ℂ) : l1coeff ℤ (f ∘ intChart)=circleCoeff f := by
  funext n
  unfold l1coeff circleCoeff
  simp_rw [kernel_int]
  exact chart_preserves.integral_comp intChart.toMeasurableEquiv.measurableEmbedding (fun z : Circle => f z*(z:ℂ)^(-n))
theorem circle_dense_transfer {P : Set (ℤ→ℂ)} (hd : L1Dense ℤ P) : CircleL1Dense P := by
  intro f hf ε hε
  have he : MeasurableEmbedding intChart := intChart.toMeasurableEquiv.measurableEmbedding
  have hfc := (chart_preserves.integrable_comp_emb he).2 hf
  obtain ⟨g,hg,hgP,hn⟩ := hd (f ∘ intChart) hfc ε hε
  let G := g ∘ intChart.symm
  have hG : G ∘ intChart = g := by funext z; simp [G]
  refine ⟨G,(chart_preserves.integrable_comp_emb he).1 (by rwa [hG]),?_,?_⟩
  · rw [← circle_coeff_transfer,hG]
    exact hgP
  · have H := chart_preserves.integral_comp he (fun z : Circle => ‖f z-G z‖)
    rw [← H]
    change (∫ ψ, ‖f (intChart ψ)-G (intChart ψ)‖ ∂haar ℤ)<ε
    simp_rw [show ∀ ψ, G (intChart ψ)=g ψ from congrFun hG]
    exact hn
end
end Dales
