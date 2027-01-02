import Contrast
namespace StringIP
open Set
noncomputable section
def classes (r:Fin 3→G) : Fin 3→ConjClasses G := fun i=>ConjClasses.mk (r i)
def orders (r:Fin 3→G) : Fin 2→ℕ := fun i=>orderOf (r i.castSucc*r i.succ)
lemma classes_same : classes rp=classes rm := by
  funext i
  exact ConjClasses.mk_eq_mk_iff_isConj.mpr (same_marks.1 i)
lemma orders_same : orders rp=orders rm := by
  funext i
  exact same_marks.2 i.castSucc i.succ (by rfl)
theorem no_class_order_test (e:EndInput G) :
    ¬ ∃ d : (Fin 3→ConjClasses G)→(Fin 2→ℕ)→Prop,
      ∀ r:Fin 3→G, Generates r → Inv r → IsString r → (d (classes r) (orders r) ↔ IP r) := by
  rintro ⟨d,h⟩
  have E := h rp rp_generates rp_inv (lift_string bp)
  have F := h rm rm_generates rm_inv (lift_string bm)
  have q := E.mpr (plus_IP e)
  rw [classes_same,orders_same] at q
  exact minus_not_IP (F.mp q)
end
end StringIP
