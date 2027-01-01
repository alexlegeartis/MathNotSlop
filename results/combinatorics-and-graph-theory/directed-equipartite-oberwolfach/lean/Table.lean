import Phases
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.Sum
namespace Oberwolfach

def ordinary {U W:Type*} : U ⊕ W → Prop
  | .inl _ => True
  | .inr _ => False
instance {U W:Type*} (x:U⊕W) : Decidable (ordinary x) := by cases x <;> unfold ordinary <;> infer_instance
def localE {U W:Type*} (x y:U⊕W) : Prop := x≠y ∧ (ordinary x ∨ ordinary y)
instance {U W:Type*} [DecidableEq U] [DecidableEq W] (x y:U⊕W) : Decidable (localE x y) :=
  inferInstanceAs (Decidable (x≠y ∧ (ordinary x ∨ ordinary y)))
def localS {U W I J:Type*} (i:I⊕J) (u:U⊕W) : Prop :=
  match i with | .inl _=>True | .inr _=>ordinary u
instance {U W I J:Type*} (i:I⊕J) (u:U⊕W) : Decidable (localS i u) := by cases i <;> unfold localS <;> infer_instance
lemma local_symm {U W:Type*} (u v:U⊕W) : localE u v→localE v u :=
  fun h=>⟨h.1.symm,h.2.symm⟩

def tableP {a h:ℕ} [NeZero (a+h)] (T:List (List (List ℕ))) (j:ℕ)
    (i:Fin a⊕Fin (h-1)) (x:Fin a⊕Fin h) : Fin a⊕Fin h :=
  finSumFinEquiv.symm (Fin.ofNat (a+h)
    (((T.getD j []).getD (finSumFinEquiv i).val []).getD (finSumFinEquiv x).val (finSumFinEquiv x).val))

def tableQ {a h:ℕ} [NeZero (a+h)] (Q:List (List ℕ)) (i:Fin a⊕Fin (h-1))
    (x:Fin a⊕Fin h) : Fin a⊕Fin h := tableP [Q] 0 i x

end Oberwolfach
