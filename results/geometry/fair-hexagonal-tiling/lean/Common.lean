import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.LinearCombination
open Filter Set Topology
namespace Fair
theorem common {E F I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Finite I]
    (M : E →L[ℝ] F) (L : I → E →L[ℝ] ℝ)
    (h : ∀ i, ∃ v, M v = 0 ∧ L i v ≠ 0) :
    ∃ v, M v = 0 ∧ ∀ i, L i v ≠ 0 := by
  classical
  letI := Fintype.ofFinite I
  suffices ∀ s : Finset I, ∃ v, M v = 0 ∧ ∀ i ∈ s, L i v ≠ 0 by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨0,map_zero _,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨v,hv,good⟩ := ih
    obtain ⟨w,hw,hi⟩ := h i
    have H (j : I) (hj : j ∈ insert i s) :
        {t : ℝ | L j v + t * L j w = 0}.Finite := by
      apply Set.Subsingleton.finite
      intro a ha b hb
      change L j v + a * L j w = 0 at ha
      change L j v + b * L j w = 0 at hb
      have nz : L j w ≠ 0 := by
        rcases Finset.mem_insert.mp hj with rfl|hs
        · exact hi
        · intro e
          exact good j hs (by simpa [e] using ha)
      exact mul_right_cancel₀ nz (add_left_cancel (ha.trans hb.symm))
    obtain ⟨t,ht⟩ := ((insert i s : Finset I).finite_toSet.biUnion H).exists_notMem
    refine ⟨v+t • w,by simp [hv,hw],?_⟩
    intro j hj he
    apply ht
    exact mem_iUnion₂.mpr ⟨j,hj,by simpa [map_add,map_smul,smul_eq_mul] using he⟩

theorem inj_near {f : ℝ → ℝ} {a d : ℝ} (hf : HasStrictDerivAt f d a) (hd : d ≠ 0) :
    ∃ U ∈ 𝓝 a, InjOn f U := by
  let g := hf.localInverse f d a hd
  refine ⟨{x | g (f x) = x},hf.eventually_left_inverse hd,?_⟩
  intro x hx y hy e
  exact (show g (f x)=x from hx).symm.trans ((congrArg g e).trans hy)
end Fair
