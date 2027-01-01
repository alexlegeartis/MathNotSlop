import Table
set_option maxHeartbeats 0
set_option maxRecDepth 10000
namespace Oberwolfach
namespace T64
abbrev L := Fin 6 ⊕ Fin 4
abbrev I := Fin 6 ⊕ Fin 3
def T : List (List (List ℕ)) := [[[2, 4, 8, 7, 6, 9, 3, 1, 5, 0], [3, 5, 7, 6, 9, 8, 2, 0, 4, 1], [6, 9, 4, 0, 8, 7, 5, 3, 1, 2], [9, 8, 5, 1, 7, 6, 4, 2, 0, 3], [8, 7, 6, 9, 0, 2, 1, 5, 3, 4], [7, 6, 9, 8, 1, 3, 0, 4, 2, 5], [1, 0, 3, 2, 5, 4], [4, 2, 0, 5, 3, 1], [5, 3, 1, 4, 2, 0]], [[2, 4, 8, 7, 6, 9, 3, 1, 5, 0], [3, 5, 7, 6, 9, 8, 2, 0, 4, 1], [6, 9, 4, 0, 8, 7, 5, 3, 1, 2], [9, 8, 5, 1, 7, 6, 4, 2, 0, 3], [8, 7, 6, 9, 0, 2, 1, 5, 3, 4], [7, 6, 9, 8, 1, 3, 0, 4, 2, 5], [1, 2, 3, 4, 5, 0], [4, 3, 0, 5, 2, 1], [5, 0, 1, 2, 3, 4]], [[2, 4, 8, 7, 6, 9, 3, 1, 5, 0], [3, 5, 7, 6, 9, 8, 2, 0, 4, 1], [6, 9, 4, 0, 8, 7, 5, 3, 1, 2], [9, 8, 5, 1, 7, 6, 4, 2, 0, 3], [8, 7, 6, 9, 0, 2, 1, 5, 3, 4], [7, 6, 9, 8, 1, 3, 0, 4, 2, 5], [4, 3, 0, 5, 2, 1], [5, 0, 1, 2, 3, 4], [1, 2, 3, 4, 5, 0]], [[2, 4, 8, 7, 6, 9, 3, 1, 5, 0], [3, 5, 7, 6, 9, 8, 2, 0, 4, 1], [6, 9, 4, 0, 8, 7, 5, 3, 1, 2], [9, 8, 5, 1, 7, 6, 4, 2, 0, 3], [8, 7, 6, 9, 0, 2, 1, 5, 3, 4], [7, 6, 9, 8, 1, 3, 0, 4, 2, 5], [5, 0, 1, 2, 3, 4], [1, 2, 3, 4, 5, 0], [4, 3, 0, 5, 2, 1]], [[2, 4, 8, 7, 6, 9, 3, 1, 5, 0], [3, 5, 7, 6, 9, 8, 2, 0, 4, 1], [6, 9, 4, 0, 8, 7, 5, 3, 1, 2], [9, 8, 5, 1, 7, 6, 4, 2, 0, 3], [8, 7, 6, 9, 0, 2, 1, 5, 3, 4], [7, 6, 9, 8, 1, 3, 0, 4, 2, 5], [5, 2, 1, 4, 3, 0], [1, 3, 0, 5, 2, 4], [4, 0, 3, 2, 5, 1]]]
def Q : List (List ℕ) := [[9, 7, 0, 6, 1, 8, 4, 3, 2, 5], [7, 9, 6, 0, 8, 1, 3, 2, 5, 4], [3, 8, 9, 7, 2, 6, 0, 5, 4, 1], [8, 3, 7, 9, 6, 2, 5, 4, 1, 0], [4, 6, 5, 8, 9, 7, 2, 1, 0, 3], [6, 4, 8, 5, 7, 9, 1, 0, 3, 2], [1, 0, 3, 2, 5, 4], [2, 5, 1, 4, 0, 3], [5, 2, 4, 1, 3, 0]]
def p : ℕ→I→L→L := tableP (a:=6) (h:=4) T
def q : I→L→L := tableQ (a:=6) (h:=4) Q
theorem cert_closed : ∀ j:Fin 5, ∀ i:I, ∀ x:L, localS i x → localS i (p j.val i x) := by decide
theorem cert_inj : ∀ j:Fin 5, ∀ i:I, ∀ x y:L, localS i x → localS i y → p j.val i x=p j.val i y → x=y := by decide
theorem cert_valid : ∀ j:Fin 5, ∀ i:I, ∀ x:L, localS i x → localE x (p j.val i x) := by decide
theorem cert_cover : ∀ j:Fin 5, ∀ x y:L, localE x y → ∃ i:I, (localS i x ∧ p j.val i x=y) ∧ ∀ l:I, (localS l x ∧ p j.val l x=y) → l=i := by decide
theorem cert_ret : ∀ i:I, ∀ x:L, localS i x → run p i x 5=x := by decide
theorem cert_qclosed : ∀ i:I, ∀ x:L, localS i x → localS i (q i x) := by decide
theorem cert_qleft : ∀ i:I, ∀ x:L, localS i x → q i (p 0 i x)=x := by decide
theorem cert_qright : ∀ i:I, ∀ x:L, localS i x → p 0 i (q i x)=x := by decide
def word : Phases L I 5 localE localS where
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
end T64
end Oberwolfach
