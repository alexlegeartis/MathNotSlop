import Core
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
namespace CubeFacet
open Filter Topology
open scoped Classical
variable {m : ℕ} {A : Fin m → V} {b : Fin m → ℝ} {x : V}
lemma vertex_dir (hx : Vertex A b x) (d : V)
    (hd : ∀ i, Eval (A i) x = b i → Eval (A i) d = 0) : d = 0 := by
  have E (i : Fin m) (t : ℝ) :
      Eval (A i) (x + t • d) = Eval (A i) x + t * Eval (A i) d := by
    rw [eval_add,eval_smul]
  have H : ∀ᶠ t : ℝ in 𝓝 0, (x + t • d) ∈ Poly A b ∧ (x + (-t) • d) ∈ Poly A b := by
    have B : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, Eval (A i) (x + t • d) ≤ b i ∧
        Eval (A i) (x + (-t) • d) ≤ b i := by
      rw [Filter.eventually_all]
      intro i
      rcases lt_or_eq_of_le (hx.1 i) with h|h
      · have P : Continuous (fun t : ℝ => Eval (A i) x + t * Eval (A i) d) :=
          continuous_const.add (continuous_id.mul continuous_const)
        have N : Continuous (fun t : ℝ => Eval (A i) x + -t * Eval (A i) d) :=
          continuous_const.add (continuous_id.neg.mul continuous_const)
        filter_upwards [(P.continuousAt (x:=(0:ℝ))).eventually (gt_mem_nhds (by simpa using h :
            Eval (A i) x + (0:ℝ) * Eval (A i) d < b i)),
          (N.continuousAt (x:=(0:ℝ))).eventually (gt_mem_nhds (by simpa using h :
            Eval (A i) x + -(0:ℝ) * Eval (A i) d < b i))] with t hp hn
        rw [E,E]
        exact ⟨le_of_lt hp,le_of_lt hn⟩
      · exact Eventually.of_forall fun t => by rw [E,E,h,hd i h]; simp
    exact B.mono fun _ h => ⟨fun i => (h i).1,fun i => (h i).2⟩
  obtain ⟨t,⟨hp,hn⟩,ht⟩ := ((H.filter_mono (nhdsWithin_le_nhds :
    𝓝[>] (0:ℝ) ≤ 𝓝 0)).and self_mem_nhdsWithin).exists
  have eq := hx.2 _ _ hp hn (by module)
  have ht' : 0 < t := ht
  ext i
  have hi := congrFun eq i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_mul] at hi
  exact (mul_eq_zero.mp (show t * d i = 0 by linarith)).resolve_left ht'.ne'

lemma active_card_ge (hx : Vertex A b x) :
    4 ≤ Fintype.card {i // Eval (A i) x = b i} := by
  let L : V →ₗ[ℝ] ({i // Eval (A i) x = b i} → ℝ) :=
    { toFun := fun d i => Eval (A i.val) d
      map_add' := by intros; ext; exact eval_add _ _ _
      map_smul' := by intros; ext; exact eval_smul _ _ _ }
  have inj : Function.Injective L := by
    intro u v huv
    apply sub_eq_zero.mp
    apply vertex_dir hx
    intro i hi
    have H : L (u-v) = 0 := by rw [map_sub,huv,sub_self]
    exact congrFun H ⟨i,hi⟩
  simpa [V,Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective inj

lemma active_ge (hx : Vertex A b x) : 4 ≤ (active A b x).card := by
  classical
  have H := active_card_ge hx
  have eq : Fintype.card {i // Eval (A i) x = b i} = (active A b x).card := by
    rw [← Fintype.card_coe (active A b x)]
    apply Fintype.card_congr
    exact { toFun := fun i => ⟨i.val,mem_active.mpr i.property⟩
            invFun := fun i => ⟨i.val,mem_active.mp i.property⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
  rw [← eq]
  exact H

end CubeFacet
