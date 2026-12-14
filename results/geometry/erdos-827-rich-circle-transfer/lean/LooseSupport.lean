import CycleStock
import Mathlib.Tactic.Tauto

namespace OSP.Erdos827
variable {V : Type*} [DecidableEq V]

theorem loose3_card (A B C : Finset V) (x y z : V)
    (hA : A.card=6) (hB : B.card=6) (hC : C.card=6)
    (hAB : A∩B={x}) (hBC : B∩C={y}) (hCA : C∩A={z}) (hyz : y≠z) :
    (A∪B∪C).card=15 := by
  have hAB' := Finset.card_union_add_card_inter A B
  rw [hAB,hA,hB,Finset.card_singleton] at hAB'
  have hX : (A∪B)∩C={y,z} := by
    rw [Finset.union_inter_distrib_right, Finset.inter_comm A C, hCA,hBC]
    ext t
    simp [or_comm]
  have hY := Finset.card_union_add_card_inter (A∪B) C
  rw [hX,Finset.card_insert_of_notMem (by simpa using hyz),Finset.card_singleton,hC] at hY
  omega

theorem loose4_card (A B C D : Finset V) (x y z w : V)
    (hA : A.card=6) (hB : B.card=6) (hC : C.card=6) (hD : D.card=6)
    (hAB : A∩B={x}) (hBC : B∩C={y}) (hCD : C∩D={z}) (hDA : D∩A={w})
    (hAC : A∩C=∅) (hBD : B∩D=∅) (hwz : w≠z) :
    (A∪B∪C∪D).card=20 := by
  have hAB' := Finset.card_union_add_card_inter A B
  rw [hAB,hA,hB,Finset.card_singleton] at hAB'
  have hX : (A∪B)∩C={y} := by
    rw [Finset.union_inter_distrib_right,hAC,hBC,Finset.empty_union]
  have hY := Finset.card_union_add_card_inter (A∪B) C
  rw [hX,Finset.card_singleton,hC] at hY
  have hZ : (A∪B∪C)∩D={w,z} := by
    rw [Finset.union_inter_distrib_right,Finset.union_inter_distrib_right,Finset.inter_comm A D,
      hDA,hBD,hCD,Finset.union_empty]
    ext t
    simp
  have hW := Finset.card_union_add_card_inter (A∪B∪C) D
  rw [hZ,Finset.card_insert_of_notMem (by simpa using hwz),Finset.card_singleton,hD] at hW
  omega

#print axioms loose3_card
#print axioms loose4_card
end OSP.Erdos827
