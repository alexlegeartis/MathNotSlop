import Realization
import Flatten
import Nondivision
open Set Filter Topology
namespace Dales
noncomputable section
universe u
variable {Γ : Type u} [AddCommGroup Γ] [Countable Γ] [Infinite Γ]
theorem countable_pair (K : FourierKit Γ) (hWP : WPInput K) (hF : FolnerInput Γ) {η : ℝ} (hη : 0<η) :
    ∃ a b : K.B, a∈K.D.A ∧ b∈K.D.A ∧ ClosePair K.D η a b ∧
      ∀ k : ℕ, ∀ h : K.B, b^(k+1)≠a*h := by
  obtain ⟨μ,hμ,c,hc,hμc⟩ := hWP inferInstance
  obtain ⟨v,hv,hv'⟩ := flatten K.D hc hη hμ hμc
  obtain ⟨W⟩ := realized_windows K inferInstance hF
  exact construct_pair K.D W hη hv hv' (realization_closed K.R)

def PointwiseClose (η : ℝ) (a b : Γ→ℂ) : Prop :=
  ∀ γ, ∃ x y : ℝ, 0<x ∧ x≤y ∧ y≤(1+η)*x ∧ b γ=(x:ℂ) ∧ a γ=(y:ℂ)
theorem pointwise_nonzero {η : ℝ} {a b : Γ→ℂ} (h : PointwiseClose η a b) :
    ∀ γ, a γ≠0 := by
  intro γ
  obtain ⟨x,y,hx,hxy,_,_,hy⟩ := h γ
  rw [hy]
  exact_mod_cast (show y≠0 by linarith)
theorem pointwise_dominated {η : ℝ} {a b : Γ→ℂ} (h : PointwiseClose η a b) :
    ∀ γ, ‖b γ‖≤‖a γ‖ := by
  intro γ
  obtain ⟨x,y,hx,hxy,_,he1,he2⟩ := h γ
  rw [he1,he2,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hx,abs_of_pos (hx.trans_le hxy)]
  exact hxy
theorem countable_result (K : FourierKit Γ) (hWP : WPInput K) (hF : FolnerInput Γ) {η : ℝ} (hη : 0<η) :
    ∃ a b : K.B, ∃ P : Ideal K.B,
      a∈K.D.A ∧ b∈K.D.A ∧ ClosePair K.D η a b ∧ P.IsPrime ∧ a∈P ∧ b∉P ∧
      (K.D.A:Set K.B) ⊆ closure ((K.D.A:Set K.B) ∩ (P:Set K.B)) := by
  obtain ⟨a,b,ha,hb,hclose,hnd⟩ := countable_pair K hWP hF hη
  obtain ⟨P,hP,haP,hbP⟩ := prime_separate hnd
  exact ⟨a,b,P,ha,hb,hclose,hP,haP,hbP,dense_prime K.D ha haP (pointwise_nonzero hclose)⟩
theorem countable_actual (K : FourierKit Γ) (hWP : WPInput K) (hF : FolnerInput Γ) {η : ℝ} (hη : 0<η) :
    ∃ a b : Γ→ℂ, ∃ P : Set (Γ→ℂ),
      a∈actualA Γ ∧ b∈actualA Γ ∧ PointwiseClose η a b ∧
      PrimeOn (actualA Γ) P ∧ a∈P ∧ b∉P ∧ ¬AbsolutelyConvex (actualA Γ) P ∧
      ∃ I : Ideal K.B, P=coeffIdeal K.D I ∧
        (K.D.A:Set K.B) ⊆ closure ((K.D.A:Set K.B) ∩ (I:Set K.B)) := by
  obtain ⟨a,b,I,ha,hb,hc,hI,haI,hbI,hd⟩ := countable_result K hWP hF hη
  let P := coeffIdeal K.D I
  have haA : K.D.ev a∈actualA Γ := K.R.A_rep ▸ ⟨a,ha,rfl⟩
  have hbA : K.D.ev b∈actualA Γ := K.R.A_rep ▸ ⟨b,hb,rfl⟩
  have haP : K.D.ev a∈P := (coeffIdeal_mem K.D I a).2 ⟨ha,haI⟩
  have hbP : K.D.ev b∉P := fun h => hbI ((coeffIdeal_mem K.D I b).1 h).2
  refine ⟨K.D.ev a,K.D.ev b,P,haA,hbA,hc,K.R.A_rep ▸ coeff_prime K.D hI hb hbI,haP,hbP,?_,I,rfl,hd⟩
  intro H
  exact hbP (H _ _ haP hbA (pointwise_dominated hc))
end
end Dales
