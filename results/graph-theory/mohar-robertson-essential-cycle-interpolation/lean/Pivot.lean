import Rows
import Alt
import FlipAlgebra
namespace Interp
noncomputable section
variable {V E ι : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] [DecidableEq ι]
variable {G : Graph V E} (m : Marks G ι)
lemma pivot (R : Rotation G) (i : ι) (v : V) (d : Dart E)
    (P L M Q : List (Dart E)) (h : R.lists v = P++L++[d]++M++Q)
    (empty : L=[] ∨ M=[]) (hd : ∀ j, ell G d (m.c j)=0) (ne : ell G d ≠ 0)
    (crossing : ∀ j, tot (ell G) L (m.c j) + tot (ell G) M (m.c j) =
        if j=i then 1 else 0) (hz : B G R (m.c i)=0) :
    ∃ S : Rotation G, B G S (m.c i)≠0 ∧ (∀ j, j≠i → B G S (m.c j)=B G R (m.c j)) ∧
      rnk (B G R) ≤ rnk (B G S) := by
  let N := P++M++[d]++L++Q
  have perm : (R.lists v).Perm N := by
    rw [h]; unfold N
    apply List.Perm.append_right
    rcases empty with rfl|rfl
    · simp only [List.append_nil,List.append_assoc]
      exact List.Perm.append_left _ List.perm_append_comm
    · simp only [List.append_nil,List.append_assoc]
      exact List.Perm.append_left _ List.perm_append_comm
  have hv := valid_perm (R.valid v) perm
  let S := edit R v N hv
  let w := tot (ell G) L + tot (ell G) M
  have he : B G S = B G R + wedge (ell G d) w := by
    unfold S
    rw [B_edit,h]
    congr 1
    unfold N w
    rw [block_exchange,wedge_add]
    ext x y
    rcases empty with rfl|rfl <;> simp <;> ring
  have row (j : ι) : B G S (m.c j) = B G R (m.c j) + (if j=i then ell G d else 0) := by
    rw [he]
    ext y
    simp only [LinearMap.add_apply,wedge_apply,hd,zero_mul,zero_add,w,crossing]
    split <;> simp
  have hn : B G S (m.c i) ≠ 0 := by rw [row i,hz,zero_add,if_pos rfl]; exact ne
  exact ⟨S,hn,fun j hj => by rw [row,if_neg hj,add_zero],activation he (B_alt G R) hz hn⟩
end
end Interp
