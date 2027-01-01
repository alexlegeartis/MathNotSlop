import Table
set_option maxHeartbeats 0
set_option maxRecDepth 10000
namespace Oberwolfach
namespace T32
abbrev L := Fin 3 ⊕ Fin 2
abbrev I := Fin 3 ⊕ Fin 1
def T : List (List (List ℕ)) := [[[2, 3, 4, 0, 1], [3, 4, 1, 2, 0], [4, 0, 3, 1, 2], [1, 2, 0]], [[2, 3, 4, 0, 1], [3, 4, 1, 2, 0], [4, 0, 3, 1, 2], [1, 2, 0]], [[2, 3, 4, 0, 1], [3, 4, 1, 2, 0], [4, 0, 3, 1, 2], [1, 2, 0]], [[2, 3, 4, 1, 0], [3, 4, 1, 0, 2], [4, 0, 3, 2, 1], [1, 2, 0]], [[3, 2, 4, 0, 1], [1, 4, 3, 2, 0], [4, 3, 0, 1, 2], [2, 0, 1]]]
def Q : List (List ℕ) := [[3, 4, 0, 1, 2], [4, 2, 3, 0, 1], [1, 3, 4, 2, 0], [2, 0, 1]]
def p : ℕ→I→L→L := tableP (a:=3) (h:=2) T
def q : I→L→L := tableQ (a:=3) (h:=2) Q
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
end T32
end Oberwolfach
