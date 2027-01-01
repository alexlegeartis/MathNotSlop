import Placement
namespace WQ
open Finset
noncomputable section
def ShapeGood (s w : ℕ) : List ℕ → Prop
| [] => True
| m::ms => s≤m ∧ m≤w ∧ ShapeGood s m ms

def boundedShapes (w : ℕ) : ℕ → Finset (List ℕ)
| 0 => {[]}
| n+1 => (range (w+1) ×ˢ boundedShapes w n).image (fun x => x.1::x.2)
lemma boundedShapes_iff {w n : ℕ} {l : List ℕ} :
    l ∈ boundedShapes w n ↔ l.length=n ∧ ∀ x ∈ l, x≤w := by
  induction n generalizing l with
  | zero => cases l <;> simp [boundedShapes]
  | succ n ih =>
    cases l with
    | nil => simp [boundedShapes]
    | cons m l =>
      simp only [boundedShapes,mem_image,mem_product,mem_range,List.cons.injEq,Prod.exists,
        List.length_cons,Nat.succ.injEq,List.mem_cons,forall_eq_or_imp,ih]
      constructor
      · rintro ⟨i,v,⟨hi,hl,hv⟩,rfl,rfl⟩
        exact ⟨hl,by omega,hv⟩
      · rintro ⟨hl,hm,hv⟩
        exact ⟨m,l,⟨by omega,hl,hv⟩,rfl,rfl⟩

lemma shape_bounds {s w : ℕ} {l : List ℕ} (h : ShapeGood s w l) : ∀ x ∈ l, x≤w := by
  induction l generalizing w with
  | nil => simp
  | cons m l ih =>
    rcases h with ⟨hs,hm,hl⟩
    intro x hx
    rcases List.mem_cons.mp hx with he|hx
    · subst x; exact hm
    · exact (ih hl x hx).trans hm

lemma good_shape {s w : ℕ} {p : Board} (h : Good s w p) : ShapeGood s w (p.map Prod.fst) := by
  induction p generalizing w with
  | nil => trivial
  | cons r p ih =>
    rcases h with ⟨hs,hw,hj,hn,ht⟩
    exact ⟨hs,hw,ih ht⟩

def shapes (s w r : ℕ) : Finset (List ℕ) := by
  classical
  exact (boundedShapes w r).filter (ShapeGood s w)
lemma shapes_iff {s w r : ℕ} {l : List ℕ} :
    l ∈ shapes s w r ↔ ShapeGood s w l ∧ l.length=r := by
  classical
  rw [shapes,mem_filter]
  constructor
  · intro h
    exact ⟨h.2,(boundedShapes_iff.mp h.1).1⟩
  · rintro ⟨hg,hr⟩
    exact ⟨boundedShapes_iff.mpr ⟨hr,shape_bounds hg⟩,hg⟩

def byShape (s w : ℕ) (l : List ℕ) : Finset Board := by
  classical
  exact (boundedLists w l.length).filter (fun p => Good s w p ∧ p.map Prod.fst=l)
lemma byShape_iff {s w : ℕ} {l : List ℕ} {p : Board} :
    p ∈ byShape s w l ↔ Good s w p ∧ p.map Prod.fst=l := by
  classical
  rw [byShape,mem_filter]
  constructor
  · exact And.right
  · rintro ⟨hg,hl⟩
    refine ⟨boundedLists_iff.mpr ⟨?_,good_bounds hg⟩,hg,hl⟩
    rw [← hl,List.length_map]

lemma byShape_nil (s w : ℕ) : byShape s w [] = {[]} := by
  ext p
  cases p <;> simp [byShape_iff,Good]

lemma byShape_cons {s w m : ℕ} {l : List ℕ} (hs : s≤m) (hw : m≤w) :
    byShape s w (m::l) = addRow m (fun p => range m \ used p) (byShape s m l) := by
  ext p
  rw [byShape_iff,mem_addRow]
  constructor
  · cases p with
    | nil => simp
    | cons r p =>
      rintro ⟨⟨h1,h2,h3,h4,h5⟩,he⟩
      have hh := List.cons.inj he
      refine ⟨p,byShape_iff.mpr ⟨?_,hh.2⟩,r.2,?_,?_⟩
      · rwa [← hh.1]
      · simp only [mem_sdiff,mem_range]
        exact ⟨hh.1 ▸ h3,h4⟩
      · obtain ⟨m',j⟩ := r
        simp_all
  · rintro ⟨p,hp,j,hj,rfl⟩
    have H := byShape_iff.mp hp
    exact ⟨⟨hs,hw,mem_range.mp (mem_sdiff.mp hj).1,(mem_sdiff.mp hj).2,H.1⟩,
      by simp [H.2]⟩
end
end WQ
