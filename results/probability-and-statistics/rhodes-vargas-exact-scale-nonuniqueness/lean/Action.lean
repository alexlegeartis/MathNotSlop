import Base
namespace RV
noncomputable section
lemma act_dot (q : O) (x y : Plane) : dot (act q x) (act q y) = dot x y := by
  obtain ⟨_,_,_,a,b,c⟩ := q.property
  unfold act dot
  dsimp
  linear_combination x.1*y.1*a + x.2*y.2*b + (x.1*y.2+x.2*y.1)*c
def compO (q r : O) : O :=
  ⟨(act (trans r) q.val.1, act (trans r) q.val.2),by
    refine ⟨(act_sq _ _).trans q.property.1,(act_sq _ _).trans q.property.2.1,
      (act_dot _ _ _).trans q.property.2.2.1,?_,?_,?_⟩
    · simpa [act,trans,dot,sq,mul_comm] using (act_sq q (trans r).val.1).trans (trans r).property.1
    · simpa [act,trans,dot,sq,mul_comm] using (act_sq q (trans r).val.2).trans (trans r).property.2.1
    · simpa [act,trans,dot,mul_comm] using (act_dot q (trans r).val.1 (trans r).val.2).trans (trans r).property.2.2.1⟩
lemma compO_act (q r : O) (x : Plane) : act (compO q r) x = act q (act r x) := by
  ext <;> simp [act,compO,trans,dot] <;> ring
lemma left_meas (q : O) : Measurable (compO q) := by
  unfold compO
  apply Measurable.subtype_mk
  unfold act trans dot
  fun_prop
end
end RV
