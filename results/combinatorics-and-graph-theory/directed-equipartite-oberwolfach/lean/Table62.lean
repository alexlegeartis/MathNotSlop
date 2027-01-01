import Table
set_option maxHeartbeats 0
set_option maxRecDepth 10000
namespace Oberwolfach
namespace T62
abbrev L := Fin 6 ⊕ Fin 2
abbrev I := Fin 6 ⊕ Fin 1
def T : List (List (List ℕ)) := [[[3, 2, 5, 7, 6, 4, 0, 1], [6, 3, 1, 2, 7, 0, 4, 5], [5, 4, 7, 1, 3, 6, 2, 0], [7, 6, 0, 5, 1, 2, 3, 4], [4, 0, 3, 6, 5, 7, 1, 2], [2, 7, 6, 4, 0, 1, 5, 3], [1, 5, 4, 0, 2, 3]], [[2, 0, 4, 6, 1, 7, 3, 5], [3, 4, 6, 7, 0, 2, 5, 1], [4, 7, 5, 2, 6, 1, 0, 3], [6, 5, 7, 1, 3, 0, 2, 4], [5, 3, 1, 0, 7, 6, 4, 2], [7, 6, 3, 5, 2, 4, 1, 0], [1, 2, 0, 4, 5, 3]], [[7, 5, 6, 4, 1, 3, 0, 2], [6, 4, 7, 5, 2, 0, 3, 1], [5, 0, 4, 2, 7, 6, 1, 3], [3, 6, 1, 7, 0, 4, 2, 5], [2, 7, 5, 6, 3, 1, 4, 0], [1, 2, 3, 0, 6, 7, 5, 4], [4, 3, 0, 1, 5, 2]]]
def Q : List (List ℕ) := [[6, 7, 1, 0, 5, 2, 4, 3], [5, 2, 3, 1, 6, 7, 0, 4], [7, 3, 6, 4, 1, 0, 5, 2], [2, 4, 5, 6, 7, 3, 1, 0], [1, 6, 7, 2, 0, 4, 3, 5], [4, 5, 0, 7, 3, 6, 2, 1], [3, 0, 4, 5, 2, 1]]
def p : ℕ→I→L→L := tableP (a:=6) (h:=2) T
def q : I→L→L := tableQ (a:=6) (h:=2) Q
theorem cert_closed : ∀ j:Fin 3, ∀ i:I, ∀ x:L, localS i x → localS i (p j.val i x) := by decide
theorem cert_inj : ∀ j:Fin 3, ∀ i:I, ∀ x y:L, localS i x → localS i y → p j.val i x=p j.val i y → x=y := by decide
theorem cert_valid : ∀ j:Fin 3, ∀ i:I, ∀ x:L, localS i x → localE x (p j.val i x) := by decide
theorem cert_cover : ∀ j:Fin 3, ∀ x y:L, localE x y → ∃ i:I, (localS i x ∧ p j.val i x=y) ∧ ∀ l:I, (localS l x ∧ p j.val l x=y) → l=i := by decide
theorem cert_ret : ∀ i:I, ∀ x:L, localS i x → run p i x 3=x := by decide
theorem cert_qclosed : ∀ i:I, ∀ x:L, localS i x → localS i (q i x) := by decide
theorem cert_qleft : ∀ i:I, ∀ x:L, localS i x → q i (p 0 i x)=x := by decide
theorem cert_qright : ∀ i:I, ∀ x:L, localS i x → p 0 i (q i x)=x := by decide
def word : Phases L I 3 localE localS where
  p:=p
  q:=q
  closed:=fun j hj=>cert_closed ⟨j,hj⟩
  inj:=fun j hj=>cert_inj ⟨j,hj⟩
  valid:=fun j hj=>cert_valid ⟨j,hj⟩
  cover:=fun j hj=>cert_cover ⟨j,hj⟩
  ret:=cert_ret
  qclosed:=cert_qclosed
  qleft:=cert_qleft
  qright:=cert_qright
end T62
end Oberwolfach
