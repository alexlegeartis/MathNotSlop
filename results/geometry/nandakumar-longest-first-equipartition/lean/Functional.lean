import Side
namespace GreedyCut
lemma functional_line (f : Pt →L[ℝ] ℝ) {a b : Pt} (hab : f a = f b)
    (hne : a ≠ b) (hf : f ≠ 0) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ z, f z - f a = c * side a b z := by
  let r : Pt := (-(b.2-a.2), b.1-a.1)
  have h : lenSq b a ≠ 0 := fun e => hne ((len_eq_zero b a).mp e).symm
  have eq (z : Pt) : f z - f a = (f r / lenSq b a) * side a b z := by
    let t := (b.1-a.1)*(z.1-a.1)+(b.2-a.2)*(z.2-a.2)
    have d : lenSq b a • (z-a) = t • (b-a) + side a b z • r := by
      ext <;> simp [t,side,det,r,lenSq] <;> ring
    have e := congrArg f d
    simp only [map_smul,map_sub,map_add,smul_eq_mul,hab,sub_self,mul_zero,zero_add] at e
    rw [←hab] at e
    field_simp
    nlinarith only [e]
  refine ⟨_,?_,eq⟩
  intro hc
  apply hf
  have k (z : Pt) : f z = f a := sub_eq_zero.mp (by rw [eq z,hc,zero_mul])
  apply ContinuousLinearMap.ext
  intro z
  exact (k z).trans ((k 0).symm.trans (map_zero f))
end GreedyCut
