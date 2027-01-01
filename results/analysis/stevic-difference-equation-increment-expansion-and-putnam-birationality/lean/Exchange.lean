import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.RingTheory.Algebraic.Integral
open Set
namespace Stevic
variable {K L : Type*} [Field K] [Field L] [Algebra K L] {ι : Type*}
lemma exchange_frac {x : ι → L} {z y a b c d : L}
    (hi : AlgebraicIndependent K (fun o : Option ι => o.elim z x))
    (ha : a ∈ Algebra.adjoin K (range x)) (hb : b ∈ Algebra.adjoin K (range x))
    (hc : c ∈ Algebra.adjoin K (range x)) (hd : d ∈ Algebra.adjoin K (range x))
    (recov : z = (y*d-b)/(a-y*c)) :
    AlgebraicIndependent K (fun o : Option ι => o.elim y x) := by
  let S := Algebra.adjoin K (range x)
  have alg (u : L) (hu : u ∈ S) : IsAlgebraic S u :=
    isAlgebraic_algebraMap (A:=L) (⟨u,hu⟩ : S)
  obtain ⟨hx,hz⟩ := AlgebraicIndependent.option_iff.mp hi
  refine AlgebraicIndependent.option_iff.mpr ⟨hx,?_⟩
  intro hy
  apply hz
  rw [recov, div_eq_mul_inv]
  exact ((hy.mul (alg d hd)).sub (alg b hb)).mul
    (((alg a ha).sub (hy.mul (alg c hc))).inv)
end Stevic
