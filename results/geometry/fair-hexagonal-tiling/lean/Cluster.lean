import Core
import Mathlib.Data.ZMod.Basic
namespace Honey
def cluster : Fin 19 → Cell :=
  ![(-2,0),(-2,1),(-2,2),(-1,-1),(-1,0),(-1,1),(-1,2),(0,-2),(0,-1),
    (0,0),(0,1),(0,2),(1,-2),(1,-1),(1,0),(1,1),(2,-2),(2,-1),(2,0)]
def movable : Fin 24 → Cell :=
  ![(-5,-1),(-5,1),(-4,-2),(-4,0),(-4,2),(-2,-2),(-2,0),(-2,2),(-1,-3),
    (-1,-1),(-1,1),(-1,3),(1,-3),(1,-1),(1,1),(1,3),(2,-2),(2,0),(2,2),
    (4,-2),(4,0),(4,2),(5,-1),(5,1)]
def residue (c : Cell) : ZMod 19 := (c.1 : ZMod 19)+8*(c.2 : ZMod 19)
def representative : ZMod 19 → Fin 19 :=
  ![9,14,18,7,12,16,1,5,10,15,3,8,13,17,2,6,11,0,4]
theorem rep_res : ∀ i : Fin 19, representative (residue (cluster i)) = i := by decide +kernel
theorem res_rep : ∀ r : ZMod 19, residue (cluster (representative r)) = r := by decide +kernel
theorem movable_inj : Function.Injective movable := by decide +kernel
theorem cluster_inj : Function.Injective cluster := by
  intro i j h
  have H := congrArg (representative ∘ residue) h
  change representative (residue (cluster i))=representative (residue (cluster j)) at H
  simpa only [rep_res] using H
theorem residue_add (a b : Cell) : residue (a+b)=residue a+residue b := by
  simp [residue,Int.cast_add,mul_add]; ring
theorem residue_sub (a b : Cell) : residue (a-b)=residue a-residue b := by
  simp [residue,Int.cast_sub,mul_sub]; ring
abbrev Anchor := {c : Cell // residue c=0}
def ci (c : Cell) : Fin 19 := representative (residue c)
def anc (c : Cell) : Anchor :=
  ⟨c-cluster (ci c),by simp [residue_sub,ci,res_rep]⟩
def join (q : Anchor × Fin 19) : Cell := q.1.val + cluster q.2
theorem join_split (c : Cell) : join (anc c,ci c)=c := by
  simp [join,anc]
theorem ci_join (a : Anchor) (i : Fin 19) : ci (join (a,i))=i := by
  simp [ci,join,residue_add,a.property,rep_res]
theorem anc_join (a : Anchor) (i : Fin 19) : anc (join (a,i))=a := by
  apply Subtype.ext
  change join (a,i) - cluster (ci (join (a,i))) = a.val
  rw [ci_join]
  simp [join]
def cellEquiv : (Anchor × Fin 19) ≃ Cell where
  toFun := join
  invFun c := (anc c,ci c)
  left_inv := by rintro ⟨a,i⟩; simp [anc_join,ci_join]
  right_inv := join_split

-- An arbitrary occurrence of a movable vertex must belong to this cluster.
def guess (v : Cell) (i : Fin 6) : Cell :=
  let a := (v.1-(offset i).1)/3
  (a,(v.2-(offset i).2-a)/2)
theorem guess_vertex (c : Cell) (i : Fin 6) : guess (vertex c i) i = c := by
  apply Prod.ext <;> simp [guess,vertex,center] <;> omega
theorem M_hit : ∀ m : Fin 24, ∃ i : Fin 19, ∃ j : Fin 6, vertex (cluster i) j = movable m := by decide +kernel
theorem M_all : ∀ (m : Fin 24) (j : Fin 6),
    vertex (guess (movable m) j) j=movable m → ∃ i : Fin 19, cluster i=guess (movable m) j := by decide +kernel
theorem M_occurs (m : Fin 24) (c : Cell) (j : Fin 6) (h : vertex c j=movable m) :
    ∃ i : Fin 19, cluster i=c := by
  have E : guess (movable m) j = c := by rw [← h,guess_vertex]
  simpa only [E] using M_all m j (by rw [E,h])

def moveVertex (q : Anchor × Fin 24) : Cell := center q.1.val + movable q.2
theorem translated_M_occurs (a : Anchor) (m : Fin 24) (c : Cell) (j : Fin 6)
    (h : vertex c j=moveVertex (a,m)) : anc c=a := by
  have E : c=a.val+(c-a.val) := by abel
  have H : vertex (c-a.val) j = movable m := by
    have := vertex_add a.val (c-a.val) j
    rw [← E,h,moveVertex] at this
    exact add_left_cancel this.symm
  obtain ⟨i,hi⟩ := M_occurs m (c-a.val) j H
  have E' : c=join (a,i) := by unfold join; rw [hi]; abel
  rw [E',anc_join]
theorem moveVertex_inj : Function.Injective moveVertex := by
  intro ⟨a,m⟩ ⟨b,n⟩ h
  obtain ⟨i,j,hij⟩ := M_hit m
  have h₁ : vertex (join (a,i)) j=moveVertex (a,m) := by simp [join,vertex_add,hij,moveVertex]
  have h₂ : vertex (join (a,i)) j=moveVertex (b,n) := h₁.trans h
  have ab := (translated_M_occurs a m _ _ h₁).symm.trans (translated_M_occurs b n _ _ h₂)
  subst b
  change center a.val+movable m = center a.val+movable n at h
  exact Prod.ext rfl (movable_inj (add_left_cancel h))

-- The full list C consists of a radius-two cluster in axial coordinates.
theorem cluster_in_radius : ∀ i : Fin 19, |(cluster i).1| ≤ 2 ∧ |(cluster i).2| ≤ 2 ∧ |(cluster i).1+(cluster i).2| ≤ 2 := by decide +kernel
end Honey
