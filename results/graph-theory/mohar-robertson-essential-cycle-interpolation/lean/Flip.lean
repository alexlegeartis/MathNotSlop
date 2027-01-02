import Rows
import FlipAlgebra
open Finset Relation
namespace Interp
noncomputable section
variable {V E ι : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] [DecidableEq ι]
variable {G : Graph V E} (m : Marks G ι)

def pick (S : Finset (Dart E)) (L : List (Dart E)) := L.filter (fun d=>d∈S)
def keep (S : Finset (Dart E)) (L : List (Dart E)) := L.filter (fun d=>d∉S)
@[simp] lemma mem_pick (S : Finset (Dart E)) (L : List (Dart E)) (d : Dart E) :
    d∈pick S L ↔ d∈L ∧ d∈S := by simp [pick]
@[simp] lemma mem_keep (S : Finset (Dart E)) (L : List (Dart E)) (d : Dart E) :
    d∈keep S L ↔ d∈L ∧ d∉S := by simp [keep]
lemma pick_keep_perm (S : Finset (Dart E)) (L : List (Dart E)) (h : L.Nodup) :
    L.Perm (pick S L++keep S L) := by
  apply (List.perm_ext_iff_of_nodup h ?_).mpr
  · intro d; by_cases hd:d∈S <;> simp [hd]
  · apply List.Nodup.append (h.filter _) (h.filter _)
    intro d hd hu; exact (mem_keep S L d).mp hu |>.2 ((mem_pick S L d).mp hd).2
lemma keep_pick_perm (S : Finset (Dart E)) (L : List (Dart E)) (h : L.Nodup) :
    L.Perm (keep S L++pick S L) := (pick_keep_perm S L h).trans (List.perm_append_comm)

def Selection (S : Finset (Dart E)) (i : ι) : Prop :=
  ∀ d∈S,m.owner (G.atv d)=some i ∧ d≠m.a (G.atv d) ∧ d≠m.b (G.atv d)

def prepared (Z : Layout m) (S : Finset (Dart E)) : Layout m where
  left v := keep S (Z.left v)++pick S (Z.left v)
  right v := pick S (Z.right v)++keep S (Z.right v)
  valid v := valid_perm (Z.valid v)
      (assemble_perm m (keep_pick_perm S _ (left_nodup m Z v)) (pick_keep_perm S _ (right_nodup m Z v)))
  empty_right v h := by simp [Z.empty_right v h,pick,keep]
lemma prepared_path (Z : Layout m) (S : Finset (Dart E)) (hg : Good m Z.rot) :
    Path m Z.rot (prepared m Z S).rot :=
  same_sides m Z _ hg (fun v=>keep_pick_perm S _ (left_nodup m Z v)) (fun v=>pick_keep_perm S _ (right_nodup m Z v))

lemma pick_empty_unowned (Z : Layout m) (S : Finset (Dart E)) {i : ι}
    (hs : Selection m S i) (v : V) (hv : m.owner v=none) : pick S (Z.left v)=[] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro d hd
  obtain ⟨hl,hd⟩ := (mem_pick S _ d).mp hd
  have H := (hs d hd).1
  rw [layout_left m Z hl,hv] at H
  simp at H
lemma keep_unowned (Z : Layout m) (S : Finset (Dart E)) {i : ι} (hs : Selection m S i)
    (v : V) (hv : m.owner v=none) : keep S (Z.left v)=Z.left v := by
  apply List.filter_eq_self.mpr
  intro d hd
  simp only [decide_eq_true_eq]
  intro H
  have q := (hs d H).1; rw [layout_left m Z hd,hv] at q; simp at q

lemma swapped_perm (P L M Q : List (Dart E)) (a b : Dart E) :
    (P++L++a::(M++Q)++[b]).Perm (P++M++a::(L++Q)++[b]) := by
  have h : (P++L++[a]++M++Q++[b]).Perm (P++M++[a]++L++Q++[b]) := by
    rw [←Multiset.coe_eq_coe]
    simp only [←Multiset.coe_add]
    abel
  simpa [List.append_assoc] using h

def flipped (Z : Layout m) (S : Finset (Dart E)) {i : ι} (hs : Selection m S i) : Layout m where
  left v := keep S (Z.left v)++pick S (Z.right v)
  right v := pick S (Z.left v)++keep S (Z.right v)
  valid v := by
    cases hv : m.owner v with
    | none =>
      simpa [assembled,hv,Z.empty_right v hv,pick,keep_unowned m Z S hs v hv] using Z.valid v
    | some j =>
      have H := (prepared m Z S).valid v
      simp only [prepared,assembled_some m hv] at H ⊢
      have P := swapped_perm (keep S (Z.left v)) (pick S (Z.left v)) (pick S (Z.right v)) (keep S (Z.right v)) (m.a v) (m.b v)
      exact valid_perm H (by simpa [List.append_assoc] using P)
  empty_right v hv := by simp [pick_empty_unowned m Z S hs v hv,Z.empty_right v hv,keep]

lemma direct_flip_form (Z : Layout m) (S : Finset (Dart E)) {i : ι}
    (hs : Selection m S i) (w : Cyc G→ₗ[K] K) (hw : ∀ d∈S,ell G d=w) :
    ∃ u : Cyc G→ₗ[K] K,
      B G (flipped m Z S hs).rot=B G (prepared m Z S).rot+wedge u w := by
  let f := fun v : V => if (m.owner v).isSome then
    (((pick S (Z.left v)).length+(pick S (Z.right v)).length:ℕ):K) • ell G (m.a v) else 0
  refine ⟨∑ v,f v,?_⟩
  have H (v : V) : localQ (ell G) ((flipped m Z S hs).rot.lists v)=
    localQ (ell G) ((prepared m Z S).rot.lists v)+wedge (f v) w := by
    cases hv : m.owner v with
    | none =>
      have e := pick_empty_unowned m Z S hs v hv
      have z := Z.empty_right v hv
      simp only [Layout.rot,assembled,hv,flipped,prepared,e,z,f,Option.isSome_none,if_false]
      simp [pick,keep,wedge]
    | some j =>
      simp only [Layout.rot,assembled_some m hv,prepared,flipped,f,hv,Option.isSome_some,if_true]
      have hL : ∀ d∈pick S (Z.left v), ell G d=w := fun d hd=>hw d ((mem_pick S _ d).mp hd).2
      have hM : ∀ d∈pick S (Z.right v), ell G d=w := fun d hd=>hw d ((mem_pick S _ d).mp hd).2
      simpa [List.append_assoc] using block_exchange_same (ell G)
        (keep S (Z.left v)) (pick S (Z.left v)) (pick S (Z.right v))
        (keep S (Z.right v)++[m.b v]) (m.a v) w hL hM
  unfold B
  simp_rw [H]
  rw [Finset.sum_add_distrib,←wedge_sum_left]
  abel

lemma flipped_bit (Z : Layout m) (S : Finset (Dart E)) {i : ι}
    (hs : Selection m S i) (d : Dart E) :
    d∈(flipped m Z S hs).right (G.atv d) ↔
      (d∈Z.right (G.atv d) ∧ d∉S) ∨ (d∉Z.right (G.atv d) ∧ d∈S) := by
  change d∈pick S (Z.left (G.atv d))++keep S (Z.right (G.atv d)) ↔ _
  simp only [List.mem_append,mem_pick,mem_keep]
  by_cases hd : d∈S
  · obtain ⟨hi,ha,hb⟩ := hs d hd
    have H := side_cover m Z hi rfl ha hb
    have J := disjoint_sides m Z (G.atv d)
    simp [hd]
    exact ⟨fun h=>fun g=>J h g,fun h=>H.resolve_right h⟩
  · simp [hd]
lemma flipped_set (Z : Layout m) (S : Finset (Dart E)) {i : ι}
    (hs : Selection m S i) :
    rightSet m (flipped m Z S hs) i = ((rightSet m Z i)\S) ∪ (S\(rightSet m Z i)) := by
  ext d
  simp only [rightSet,Finset.mem_filter,Finset.mem_univ,true_and,flipped_bit m Z S hs,Finset.mem_union,Finset.mem_sdiff]
  by_cases hd:d∈S
  · have H := (hs d hd).1; simp [hd,H]
  · simp [hd]
lemma flipped_other (Z : Layout m) (S : Finset (Dart E)) {i j : ι}
    (hs : Selection m S i) (hij : j≠i) :
    rightSet m (flipped m Z S hs) j=rightSet m Z j := by
  ext d
  simp only [rightSet,mem_filter,mem_univ,true_and,flipped_bit m Z S hs]
  by_cases hd:d∈S
  · have H := (hs d hd).1; simp [H,Ne.symm hij]
  · simp [hd]
lemma flipped_row (Z : Layout m) (S : Finset (Dart E)) {i : ι}
    (hs : Selection m S i) :
    B G (flipped m Z S hs).rot (m.c i)=B G Z.rot (m.c i)+∑ d∈S,ell G d := by
  rw [row_eq,row_eq,flipped_set m Z S hs,←sum_difference]
  abel
lemma flip_path (Z : Layout m) (S : Finset (Dart E)) {i : ι}
    (hs : Selection m S i) (w : Cyc G→ₗ[K] K) (hw : ∀ d∈S,ell G d=w)
    (hg : Good m Z.rot) (hnew : B G Z.rot (m.c i)+(∑ d∈S,ell G d)≠0) :
    Path m Z.rot (flipped m Z S hs).rot := by
  have H := prepared_path m Z S hg
  obtain ⟨u,hu⟩ := direct_flip_form m Z S hs w hw
  refine H.tail ⟨path_good H hg,?_,u,w,hu⟩
  intro j
  by_cases hj:j=i
  · subst j; rwa [flipped_row]
  · rw [row_eq,flipped_other m Z S hs hj,←row_eq]
    exact hg j

end
end Interp
