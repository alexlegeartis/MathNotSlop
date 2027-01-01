import Board
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
namespace WQ
open Finset
noncomputable section
def boundedLists (w : ℕ) : ℕ → Finset Board
| 0 => {[]}
| n+1 => (((range (w+1) ×ˢ range w) ×ˢ boundedLists w n)).image (fun x => x.1::x.2)

lemma boundedLists_iff {w n : ℕ} {p : Board} :
    p ∈ boundedLists w n ↔ p.length = n ∧ ∀ r ∈ p, r.1 ≤ w ∧ r.2 < w := by
  induction n generalizing p with
  | zero =>
    cases p <;> simp [boundedLists]
  | succ n ih =>
    cases p with
    | nil =>
      simp [boundedLists]
    | cons r p =>
      simp only [boundedLists,mem_image,mem_product,mem_range,List.cons.injEq,Prod.exists,
        List.length_cons,Nat.succ.injEq,List.mem_cons,forall_eq_or_imp,ih]
      constructor
      · rintro ⟨i,j,v,⟨⟨hi,hj⟩,hl,hv⟩,he,hv'⟩
        subst v
        subst r
        exact ⟨hl,⟨by omega,hj⟩,hv⟩
      · rintro ⟨hl,⟨hi,hj⟩,hv⟩
        exact ⟨r.1,r.2,p,⟨⟨by omega,hj⟩,hl,hv⟩,rfl,rfl⟩

def placements (s t b c : ℕ) : Finset Board := by
  classical
  exact (boundedLists (s+t) (b+c)).filter
    (fun p => Good s (s+t) p ∧ newCount s p = b ∧ oldCount s p = c)

lemma placements_iff {s t b c : ℕ} {p : Board} :
    p ∈ placements s t b c ↔ Good s (s+t) p ∧ newCount s p = b ∧ oldCount s p = c := by
  classical
  rw [placements,mem_filter]
  constructor
  · exact And.right
  · rintro ⟨hg,hb,hc⟩
    refine ⟨boundedLists_iff.mpr ⟨?_,good_bounds hg⟩,hg,hb,hc⟩
    rw [← count_split s p,hb,hc,Nat.add_comm]

def rowCons (w : ℕ) (p : Board) : ℕ ↪ Board :=
  ⟨fun j => (w,j)::p, by intro x y he; simpa using he⟩

@[simp] lemma rowCons_apply (w : ℕ) (p : Board) (j : ℕ) : rowCons w p j = (w,j)::p := rfl

def addRow (w : ℕ) (S : Board → Finset ℕ) (P : Finset Board) : Finset Board :=
  P.biUnion (fun p => (S p).map (rowCons w p))

lemma mem_addRow {w : ℕ} {S : Board → Finset ℕ} {P : Finset Board} {v : Board} :
    v ∈ addRow w S P ↔ ∃ p ∈ P, ∃ j ∈ S p, (w,j)::p = v := by
  simp [addRow,mem_biUnion]

lemma sum_addRow {w : ℕ} {S : Board → Finset ℕ} {P : Finset Board}
    {M : Type*} [AddCommMonoid M] (f : Board → M) :
    ∑ v ∈ addRow w S P, f v = ∑ p ∈ P, ∑ j ∈ S p, f ((w,j)::p) := by
  unfold addRow
  rw [sum_biUnion]
  · simp [sum_map]
  · intro p hp v hv hne
    refine disjoint_left.mpr ?_
    intro z hz hz'
    obtain ⟨j,hj,hj'⟩ := mem_map.mp hz
    obtain ⟨j',hk,hk'⟩ := mem_map.mp hz'
    exact hne (List.cons.inj (hj'.trans hk'.symm)).2

def openSet (s a b c : ℕ) : Finset Board :=
  if 0<a then placements s (a+b-1) b c else ∅
def newSet (s a b c : ℕ) : Finset Board :=
  if 0<b then addRow (s+a+b) (availNew s (s+a+b)) (placements s (a+b) (b-1) c) else ∅
def oldSet (s a b c : ℕ) : Finset Board :=
  if 0<c then addRow (s+a+b) (availOld s) (placements s (a+b) b (c-1)) else ∅

lemma placement_zero (s : ℕ) : placements s 0 0 0 = {[]} := by
  ext p
  rw [placements_iff,mem_singleton]
  constructor
  · rintro ⟨hg,hb,hc⟩
    have H := count_split s p
    rw [hb,hc] at H
    exact List.length_eq_zero_iff.mp (by omega)
  · rintro rfl
    simp [Good,newCount,oldCount]

lemma decomposition {s a b c : ℕ} (hN : 0 < a+2*b+c) :
    placements s (a+b) b c = openSet s a b c ∪ oldSet s a b c ∪ newSet s a b c := by
  ext p
  simp only [placements_iff,mem_union]
  constructor
  · rintro ⟨hg,hb,hc⟩
    cases p with
    | nil =>
      have ha : 0<a := by simp [newCount,oldCount] at hb hc; omega
      exact Or.inl (Or.inl (by simp [openSet,ha,placements_iff,Good,newCount,oldCount] at *; omega))
    | cons r p =>
      rcases hg with ⟨hs,hw,hj,hn,ht⟩
      by_cases hw' : r.1 = s+a+b
      · rcases r with ⟨m,j⟩
        dsimp at hw'
        subst m
        by_cases hjo : j < s
        · have hc' : 0<c := by simp [oldCount,hjo] at hc; omega
          apply Or.inl ∘ Or.inr
          simp only [oldSet,if_pos hc',mem_addRow,placements_iff,availOld,mem_sdiff,mem_range]
          refine ⟨p,⟨?_,?_,?_⟩,j,⟨hjo,hn⟩,rfl⟩
          · simpa [Nat.add_assoc] using ht
          · simpa [newCount,hjo] using hb
          · simp [oldCount,hjo] at hc
            omega
        · have hb' : 0<b := by simp [newCount,hjo] at hb; omega
          apply Or.inr
          simp only [newSet,if_pos hb',mem_addRow,placements_iff,availNew,mem_sdiff,mem_range]
          refine ⟨p,⟨?_,?_,?_⟩,j,⟨⟨hj,hjo⟩,hn⟩,rfl⟩
          · simpa [Nat.add_assoc] using ht
          · simp [newCount,hjo] at hb
            omega
          · simpa [oldCount,hjo] using hc
      · have hv : Good s (s+(a+b-1)) (r::p) := by
          exact ⟨hs,by omega,hj,hn,ht⟩
        have ha : 0<a := by
          have H := new_le hv
          rw [hb] at H
          omega
        apply Or.inl ∘ Or.inl
        simpa [openSet,ha,placements_iff] using (show Good s (s+(a+b-1)) (r::p) ∧
          newCount s (r::p)=b ∧ oldCount s (r::p)=c from ⟨hv,hb,hc⟩)
  · rintro ((ho | hc') | hb')
    · by_cases ha : 0<a
      · have H := placements_iff.mp (by simpa [openSet,ha] using ho :
            p ∈ placements s (a+b-1) b c)
        exact ⟨good_mono H.1 (by omega),H.2⟩
      · simp [openSet,ha] at ho
    · by_cases hc : 0<c
      · simp only [oldSet,if_pos hc,mem_addRow,placements_iff,availOld,mem_sdiff,mem_range] at hc'
        obtain ⟨v,⟨hg,hb,hcv⟩,j,⟨hj,hn⟩,rfl⟩ := hc'
        refine ⟨⟨by omega,by omega,by omega,hn,?_⟩,?_,?_⟩
        · simpa [Nat.add_assoc] using hg
        · simp [newCount,hj,hb]
        · simp [oldCount,hj,hcv]
          omega
      · simp [oldSet,hc] at hc'
    · by_cases hb : 0<b
      · simp only [newSet,if_pos hb,mem_addRow,placements_iff,availNew,mem_sdiff,mem_range] at hb'
        obtain ⟨v,⟨hg,hbv,hc⟩,j,⟨⟨hj,hs⟩,hn⟩,rfl⟩ := hb'
        refine ⟨⟨by omega,by omega,hj,hn,?_⟩,?_,?_⟩
        · simpa [Nat.add_assoc] using hg
        · simp [newCount,hs,hbv]
          omega
        · simp [oldCount,hs,hc]
      · simp [newSet,hb] at hb'

lemma open_disjoint_old (s a b c : ℕ) : Disjoint (openSet s a b c) (oldSet s a b c) := by
  refine disjoint_left.mpr ?_
  intro p hp hq
  by_cases ha : 0<a
  · by_cases hc : 0<c
    · simp only [oldSet,if_pos hc,mem_addRow] at hq
      obtain ⟨v,hv,j,hj,rfl⟩ := hq
      have H := (placements_iff.mp (by simpa [openSet,ha] using hp :
        (s+a+b,j)::v ∈ placements s (a+b-1) b c)).1
      have H2 := (good_bounds H (s+a+b,j) (by simp)).1
      omega
    · simp [oldSet,hc] at hq
  · simp [openSet,ha] at hp

lemma open_disjoint_new (s a b c : ℕ) : Disjoint (openSet s a b c) (newSet s a b c) := by
  refine disjoint_left.mpr ?_
  intro p hp hq
  by_cases ha : 0<a
  · by_cases hb : 0<b
    · simp only [newSet,if_pos hb,mem_addRow] at hq
      obtain ⟨v,hv,j,hj,rfl⟩ := hq
      have H := (placements_iff.mp (by simpa [openSet,ha] using hp :
        (s+a+b,j)::v ∈ placements s (a+b-1) b c)).1
      have H2 := (good_bounds H (s+a+b,j) (by simp)).1
      omega
    · simp [newSet,hb] at hq
  · simp [openSet,ha] at hp

lemma old_disjoint_new (s a b c : ℕ) : Disjoint (oldSet s a b c) (newSet s a b c) := by
  refine disjoint_left.mpr ?_
  intro p hp hq
  by_cases hc : 0<c
  · by_cases hb : 0<b
    · simp only [oldSet,if_pos hc,mem_addRow,availOld,mem_sdiff,mem_range] at hp
      simp only [newSet,if_pos hb,mem_addRow,availNew,mem_sdiff,mem_range] at hq
      obtain ⟨v,hv,j,⟨hj,hj'⟩,rfl⟩ := hp
      obtain ⟨u,hu,i,⟨⟨hi,hi'⟩,hi''⟩,he⟩ := hq
      have H := congrArg Prod.snd (List.cons.inj he).1
      dsimp at H
      omega
    · simp [newSet,hb] at hq
  · simp [oldSet,hc] at hp
end
end WQ
