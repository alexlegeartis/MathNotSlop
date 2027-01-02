import Moves
namespace Interp
open Relation
noncomputable section
variable {V E ι : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] [DecidableEq ι]
variable {G : Graph V E} (m : Marks G ι)

def assembled (v : V) (L R : List (Dart E)) : List (Dart E) :=
  if (m.owner v).isSome then L++(m.a v::(R++[m.b v])) else L
structure Layout (m : Marks G ι) where
  left : V → List (Dart E)
  right : V → List (Dart E)
  valid : ∀ v, Valid G v (assembled m v (left v) (right v))
  empty_right : ∀ v, m.owner v=none → right v=[]

def Layout.rot (Z : Layout m) : Rotation G := ⟨fun v => assembled m v (Z.left v) (Z.right v),Z.valid⟩
lemma assembled_some {v : V} {i : ι} (h : m.owner v=some i) (L R : List (Dart E)) :
    assembled m v L R=L++(m.a v::(R++[m.b v])) := by simp [assembled,h]
lemma assembled_none {v : V} (h : m.owner v=none) (L R : List (Dart E)) :
    assembled m v L R=L := by simp [assembled,h]
lemma layout_valid_some (Z : Layout m) {v : V} {i : ι} (h : m.owner v=some i) :
    Valid G v (Z.left v++(m.a v::(Z.right v++[m.b v]))) := by
  simpa [assembled,h] using Z.valid v
lemma layout_left (Z : Layout m) {v : V} {d : Dart E} (hd : d∈Z.left v) : G.atv d=v := by
  have H := (Z.valid v).2 d
  cases h : m.owner v with
  | none => exact H.mp (by simpa [assembled,h] using hd)
  | some i => exact H.mp (by simp [assembled,h,hd])
lemma layout_right (Z : Layout m) {v : V} {d : Dart E} (hd : d∈Z.right v) : G.atv d=v := by
  cases h : m.owner v with
  | none => rw [Z.empty_right v h] at hd; exact False.elim (List.not_mem_nil hd)
  | some i => exact (layout_valid_some m Z h).2 d |>.mp (by simp [hd])
lemma layout_off_left (Z : Layout m) {v : V} {d : Dart E} (hd : d∈Z.left v) (i : ι) :
    ell G d (m.c i)=0 := by
  apply eval_off m (layout_left m Z hd)
  cases hv : m.owner v with
  | none => exact Or.inl rfl
  | some j =>
    have H := (layout_valid_some m Z hv).1
    have H' := List.nodup_append.mp H
    exact Or.inr ⟨fun e=>H'.2.2 d hd (m.a v) (by simp) e,fun e=>H'.2.2 d hd (m.b v) (by simp) e⟩
lemma layout_off_right (Z : Layout m) {v : V} {d : Dart E} (hd : d∈Z.right v) (i : ι) :
    ell G d (m.c i)=0 := by
  apply eval_off m (layout_right m Z hd)
  cases hv : m.owner v with
  | none => exact Or.inl rfl
  | some j =>
    have H := (layout_valid_some m Z hv).1
    have H' := (List.nodup_append.mp H).2.1
    have hh := List.nodup_cons.mp H'
    exact Or.inr ⟨fun e=>hh.1 (by subst d; simp [hd]),
      fun e=>(List.nodup_append.mp hh.2).2.2 d hd (m.b v) (by simp) e⟩

/-- Cut a circular order after the distinguished second cycle dart. -/
lemma split_list (R : Rotation G) {v : V} {i : ι} (h : m.owner v=some i) :
    ∃ L M : List (Dart E), Valid G v (L++(m.a v::(M++[m.b v]))) ∧
      localQ (ell G) (R.lists v)=localQ (ell G) (L++(m.a v::(M++[m.b v]))) := by
  have hb : m.b v ∈ R.lists v := (R.valid v).2 _ |>.mpr (m.bv v i h)
  obtain ⟨P,Q,he⟩ := List.append_of_mem hb
  have perm : (R.lists v).Perm (Q++P++[m.b v]) := by
    rw [he]
    simpa [List.append_assoc] using (show ((P++[m.b v])++Q).Perm (Q++(P++[m.b v])) from List.perm_append_comm)
  have hvalid := valid_perm (R.valid v) perm
  have ht := local_total G R v
  have equal : localQ (ell G) (R.lists v)=localQ (ell G) (Q++P++[m.b v]) := by
    have H : R.lists v=(P++[m.b v])++Q := by simp [he,List.append_assoc]
    rw [H] at ht ⊢
    simpa [List.append_assoc] using local_shift (ell G) (P++[m.b v]) Q ht
  have ha : m.a v ∈ Q++P := by
    have ha' := hvalid.2 (m.a v) |>.mpr (m.av v i h)
    simpa [m.distinct v i h] using ha'
  obtain ⟨L,M,he'⟩ := List.append_of_mem ha
  exact ⟨L,M,by simpa [he',List.append_assoc] using hvalid,by simpa [he',List.append_assoc] using equal⟩

lemma normalization (R : Rotation G) : ∃ Z : Layout m, B G Z.rot=B G R := by
  classical
  have H (v : V) : ∃ L M : List (Dart E), Valid G v (assembled m v L M) ∧
      (m.owner v=none → M=[]) ∧
      localQ (ell G) (assembled m v L M)=localQ (ell G) (R.lists v) := by
    cases hv : m.owner v with
    | none => exact ⟨R.lists v,[],by simpa [assembled,hv] using R.valid v,by simp,by simp [assembled,hv]⟩
    | some i =>
      obtain ⟨L,M,hL,e⟩ := split_list m R hv
      exact ⟨L,M,by simpa [assembled,hv] using hL,by simp [hv],by simpa [assembled,hv] using e.symm⟩
  choose L M hL hM he using H
  refine ⟨⟨L,M,hL,hM⟩,?_⟩
  unfold B Layout.rot
  simp only
  rw [show (∑ v,localQ (ell G) (assembled m v (L v) (M v)))=(∑ v,localQ (ell G) (R.lists v)) from
    Finset.sum_congr rfl fun v _=>he v]

/-- Every local block of off-cycle darts can be sorted by actual rank-two steps. -/
def layoutEdit (Z : Layout m) (v : V) (L R : List (Dart E))
    (h : Valid G v (assembled m v L R)) (hn : m.owner v=none → R=[]) : Layout m where
  left := Function.update Z.left v L
  right := Function.update Z.right v R
  valid w := by
    by_cases H : w=v
    · subst w; simpa using h
    · simpa [Function.update_of_ne H] using Z.valid w
  empty_right w hw := by
    by_cases H : w=v
    · subst w; simpa using hn hw
    · simpa [Function.update_of_ne H] using Z.empty_right w hw
lemma edit_layout_rot (Z : Layout m) (v : V) (L R : List (Dart E))
    (h : Valid G v (assembled m v L R)) (hn : m.owner v=none → R=[]) :
    (layoutEdit m Z v L R h hn).rot = edit Z.rot v (assembled m v L R) h := by
  apply rotation_ext; funext w
  by_cases H : w=v
  · subst w; simp [layoutEdit,Layout.rot]
  · simp [layoutEdit,Layout.rot,edit,Function.update_of_ne H]
lemma assemble_perm {v : V} {L R L' R' : List (Dart E)} (hL : L.Perm L') (hR : R.Perm R') :
    (assembled m v L R).Perm (assembled m v L' R') := by
  cases hv : m.owner v with
  | none => simpa [assembled,hv] using hL
  | some i =>
    simpa [assembled,hv] using hL.append ((hR.append_right [m.b v]).cons (m.a v))
lemma local_reorder (Z : Layout m) (v : V) (L R : List (Dart E))
    (pL : (Z.left v).Perm L) (pR : (Z.right v).Perm R) (hg : Good m Z.rot) :
    ∃ Z' : Layout m, Path m Z.rot Z'.rot ∧ Z'.left=Function.update Z.left v L ∧ Z'.right=Function.update Z.right v R := by
  let hL := valid_perm (Z.valid v) (assemble_perm m pL (List.Perm.refl _))
  let hM := valid_perm (Z.valid v) (assemble_perm m pL pR)
  have hn : m.owner v=none → R=[] := by
    intro h
    have H := pR.length_eq
    rw [Z.empty_right v h,List.length_nil] at H
    exact List.length_eq_zero_iff.mp H.symm
  let Z' := layoutEdit m Z v L R hM hn
  refine ⟨Z',?_,rfl,rfl⟩
  rw [edit_layout_rot]
  have same (L' : List (Dart E)) (h : Valid G v L') (E : L'=Z.rot.lists v) :
      edit Z.rot v L' h=Z.rot := by subst L'; exact edit_same _ _
  cases hv : m.owner v with
  | none =>
    have hv0 : Z.rot.lists v=Z.left v := by simp [Layout.rot,assembled,hv]
    have h0 : Valid G v (Z.left v) := by simpa [assembled,hv] using Z.valid v
    have H0 := same (Z.left v) h0 hv0.symm
    have hl := safe_perm m Z.rot v pL [] [] (by simpa using h0)
      (by simpa [assembled,hv] using hM) (by simpa only [List.nil_append,List.append_nil,H0] using hg)
      (fun d hd i=>layout_off_left m Z hd i)
    simpa only [List.nil_append,List.append_nil,H0,assembled_none m hv] using hl
  | some i =>
    let Q := m.a v::(Z.right v++[m.b v])
    have hv0 : Z.rot.lists v=Z.left v++Q := by simp [Layout.rot,assembled,hv,Q]
    have h0 : Valid G v (Z.left v++Q) := by simpa [Q,assembled,hv] using Z.valid v
    have H0 := same (Z.left v++Q) h0 hv0.symm
    have H1 := safe_perm m Z.rot v pL [] Q
      (by simpa only [List.nil_append] using h0)
      (by simpa [Q,assembled,hv] using hL)
      (by simpa only [List.nil_append,H0] using hg)
      (fun d hd i=>layout_off_left m Z hd i)
    have D1 : Path m Z.rot (edit Z.rot v (assembled m v L (Z.right v)) hL) := by
      simpa only [List.nil_append,H0,assembled_some m hv,Q] using H1
    have H2 := safe_perm m Z.rot v pR (L++[m.a v]) [m.b v]
      (by simpa [assembled,hv,List.append_assoc] using hL)
      (by simpa [assembled,hv,List.append_assoc] using hM)
      (by simpa [assembled,hv,List.append_assoc] using path_good D1 hg)
      (fun d hd i=>layout_off_right m Z hd i)
    exact D1.trans (by simpa [assembled,hv,List.append_assoc] using H2)

/-- Layouts having the same two side sets differ by safe local reorders. -/
lemma same_sides (Z W : Layout m) (hg : Good m Z.rot)
    (hL : ∀ v, (Z.left v).Perm (W.left v)) (hR : ∀ v, (Z.right v).Perm (W.right v)) :
    Path m Z.rot W.rot := by
  classical
  have H (s : Finset V) : ∃ T : Layout m, Path m Z.rot T.rot ∧
      (∀ v∈s,T.left v=W.left v ∧ T.right v=W.right v) ∧
      (∀ v∉s,T.left v=Z.left v ∧ T.right v=Z.right v) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨Z,ReflTransGen.refl,by simp,by simp⟩
    | @insert v s h ih =>
      obtain ⟨T,ht,h1,h2⟩ := ih
      have hp := h2 v h
      obtain ⟨T',hT',eL,eR⟩ := local_reorder m T v (W.left v) (W.right v)
        (hp.1 ▸ hL v) (hp.2 ▸ hR v) (path_good ht hg)
      refine ⟨T',ht.trans hT',?_,?_⟩
      · intro w hw
        rcases Finset.mem_insert.mp hw with rfl|hw
        · simp [eL,eR]
        · have ne : w≠v := fun e=>h (e ▸ hw)
          simpa [eL,eR,Function.update_of_ne ne] using h1 w hw
      · intro w hw
        have hn : w∉s := fun hh=>hw (Finset.mem_insert_of_mem hh)
        have ne : w≠v := fun hh=>hw (by simp [hh])
        simpa [eL,eR,Function.update_of_ne ne] using h2 w hn
  obtain ⟨T,ht,H,_⟩ := H Finset.univ
  have E : T.rot=W.rot := rotation_ext (funext fun v=>by
    rcases H v (Finset.mem_univ v) with ⟨a,b⟩; simp [Layout.rot,a,b])
  rwa [E] at ht
end
end Interp
