import MeasureModel
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Basis.VectorSpace
open scoped BigOperators RealInnerProductSpace ENNReal
open MeasureTheory Set
namespace MS
noncomputable section

variable {n : ℕ} (μ : Measure (U n)) [IsFiniteMeasure μ]
lemma span_support (hi : IsoMeasure μ) : Submodule.span ℝ ((fun u : U n=>(u:E n)) '' μ.support)=⊤ := by
  let P := Submodule.span ℝ ((fun u : U n=>(u:E n)) '' μ.support)
  change P=⊤
  apply Submodule.orthogonal_eq_bot_iff.mp
  rw [Submodule.eq_bot_iff]
  intro x hx
  have H := hi x
  have hzero : (∫ u : U n,(inner ℝ x (u:E n))^2 ∂μ)=0 := by
    have he : (fun u : U n=>(inner ℝ x (u:E n))^2)=ᵐ[μ] (fun _=>0) := by
      filter_upwards [μ.support_mem_ae] with u hu
      have hm : (u:E n)∈P := Submodule.subset_span ⟨u,hu,rfl⟩
      simp [Submodule.inner_left_of_mem_orthogonal hm hx]
    rw [integral_congr_ae he]; simp
  rw [hzero] at H
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg x])

def NoBadPair : Prop := ∀ u∈μ.support,∀ v∈μ.support, |inner ℝ (u:E n) (v:E n)|=0 ∨ |inner ℝ (u:E n) (v:E n)|=1

lemma unit_parallel_or_orth {x y : E n} (hx : ‖x‖=1) (hy : ‖y‖=1)
    (h : |inner ℝ x y|=0 ∨ |inner ℝ x y|=1) : inner ℝ x y=0 ∨ x=y ∨ x= -y := by
  rcases h with hz|ho
  · exact Or.inl (abs_eq_zero.mp hz)
  · rcases abs_eq (show (0:ℝ)≤1 by norm_num) |>.mp ho with h|h
    · exact Or.inr (Or.inl ((inner_eq_one_iff_of_norm_eq_one hx hy).mp h))
    · exact Or.inr (Or.inr ((inner_eq_neg_one_iff_of_norm_eq_one hx hy).mp h))

theorem no_bad_cross (hi : IsoMeasure μ) (h : NoBadPair μ) : IsCross μ := by
  classical
  let T : Set (E n) := (fun u : U n=>(u:E n)) '' μ.support
  have hs : ⊤ ≤ Submodule.span ℝ T := by rw [span_support μ hi]
  let b₀ := Module.Basis.ofSpan hs
  letI := FiniteDimensional.fintypeBasisIndex b₀
  have hc := (Module.finrank_eq_card_basis b₀).symm.trans (finrank_euclideanSpace_fin (𝕜:=ℝ))
  let b := b₀.reindex (Fintype.equivFinOfCardEq hc)
  have hbs (i : Fin n) : b i∈T := by
    apply Module.Basis.ofSpan_subset hs
    refine ⟨(Fintype.equivFinOfCardEq hc).symm i,?_⟩
    simp [b,Module.Basis.reindex_apply,b₀]
  have hnorm (i : Fin n) : ‖b i‖=1 := by
    obtain ⟨u,hu,he⟩ := hbs i
    rw [←he]; exact unit_norm u
  have hpair (i j : Fin n) : inner ℝ (b i) (b j)=0 ∨ b i=b j ∨ b i= -b j := by
    obtain ⟨u,hu,heu⟩ := hbs i
    obtain ⟨v,hv,hev⟩ := hbs j
    rw [←heu,←hev]
    exact unit_parallel_or_orth (unit_norm u) (unit_norm v) (h u hu v hv)
  have hon : Orthonormal ℝ b := by
    refine ⟨hnorm,?_⟩
    intro i j hij
    rcases hpair i j with h|h|h
    · exact h
    · exact False.elim (hij (b.injective h))
    · have he := congrArg (fun x=>b.repr x i) h
      simp [hij,hij.symm] at he
  let ob := b.toOrthonormalBasis hon
  have he (i : Fin n) : ob i=b i := by simp [ob,Module.Basis.coe_toOrthonormalBasis]
  refine ⟨ob,?_⟩
  intro u hu
  by_contra! hbad
  have hz (i : Fin n) : inner ℝ (ob i) (u:E n)=0 := by
    obtain ⟨v,hv,hv'⟩ := hbs i
    change (v:E n)=b i at hv'
    have hh := unit_parallel_or_orth (unit_norm v) (unit_norm u) (h v hv u hu)
    rw [he i,←hv']
    rcases hh with hh|hh|hh
    · exact hh
    · have H : u=axisUnit ob i := by apply Subtype.ext; rw [show (axisUnit ob i:E n)=ob i from rfl,he i,←hv',hh]
      exact False.elim ((hbad i).1 H)
    · have H : u=negUnit (axisUnit ob i) := by
        apply Subtype.ext
        change (u:E n)= -ob i
        rw [he i,←hv',hh,neg_neg]
      exact False.elim ((hbad i).2 H)
  have H := ob.sum_sq_inner_right (u:E n)
  simp [hz,unit_norm] at H

/-- Cross-support characterization gives exactly the mixed even powers of the
    standard cross law; isotropy sets the total mass on each line to one. -/
theorem cross_power (hi : IsoMeasure μ) {b : OrthonormalBasis (Fin n) ℝ (E n)}
    (hc : ∀ u∈μ.support,∃ i : Fin n,u=axisUnit b i ∨ u=negUnit (axisUnit b i)) (j : ℕ) (x : E n) :
    aPower μ j x=basisPower b j x := by
  have heq : (fun u : U n => (inner ℝ x (u:E n))^(2*j)) =ᵐ[μ]
      (fun u => ∑ i,(inner ℝ x (b i))^(2*j)*(inner ℝ (b i) (u:E n))^2) := by
    filter_upwards [μ.support_mem_ae] with u hu
    obtain ⟨k,hk⟩ := hc u hu
    have hb (i : Fin n) : inner ℝ (b i) (b k) = if i=k then 1 else 0 := (orthonormal_iff_ite.mp b.orthonormal) i k
    rcases hk with rfl|rfl
    · change (inner ℝ x (b k))^(2*j)=∑ i,(inner ℝ x (b i))^(2*j)*(inner ℝ (b i) (b k))^2
      simp [hb,apply_ite]
    · change (inner ℝ x (-(b k)))^(2*j)=∑ i,(inner ℝ x (b i))^(2*j)*(inner ℝ (b i) (-(b k)))^2
      simp [inner_neg_right,neg_pow,pow_mul,hb,apply_ite]
  unfold aPower basisPower
  rw [integral_congr_ae heq,integral_finsetSum]
  · unfold IsoMeasure at hi
    simp_rw [integral_const_mul,hi,b.norm_eq_one,one_pow,mul_one]
  · intro i hi; exact (pow_inner_integrable μ (b i) 2).const_mul _

end
end MS
