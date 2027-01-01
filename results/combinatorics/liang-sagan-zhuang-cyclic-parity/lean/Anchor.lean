import Shuffle
import Mathlib.Data.List.Rotate

namespace CyclicParity

theorem rotation_split {α : Type*} {u v : List α} (h : u.IsRotated v) :
    ∃ a b, u = a++b ∧ v = b++a := by
  obtain ⟨n,rfl⟩ := h
  refine ⟨u.take (n%u.length),u.drop (n%u.length),?_,?_⟩
  · exact (List.take_append_drop _ _).symm
  · exact List.rotate_eq_drop_append_take_mod

theorem cycSign_isRotated {u v : List ℕ} (hn : u.Nodup) (h : u.IsRotated v) :
    cycSign u = cycSign v := by
  exact cycSign_rotation hn (rotation_split h)

theorem rotated_filter {α : Type*} (p : α → Bool) {u v : List α} (h : u.IsRotated v) :
    (u.filter p).IsRotated (v.filter p) := by
  obtain ⟨a,b,rfl,rfl⟩ := rotation_split h
  rw [List.filter_append, List.filter_append]
  exact List.isRotated_append

theorem rotate_to_letter {α : Type*} {w : List α} {a : α} (ha : a ∈ w) :
    ∃ t, w.IsRotated (a::t) := by
  obtain ⟨u,v,rfl⟩ := List.mem_iff_append.mp ha
  refine ⟨v++u,?_⟩
  simpa using (List.isRotated_append (l:=u) (l':=a::v))

theorem anchored_rotation_unique {α : Type*} {a : α} {u v : List α}
    (hn : (a::u).Nodup) (h : (a::u).IsRotated (a::v)) : u=v := by
  obtain ⟨s,t,hs,ht⟩ := rotation_split h
  cases s with
  | nil =>
    have hu : a::u=t := by simpa using hs
    have hv : a::v=t := by simpa using ht
    exact (List.cons.inj (hu.trans hv.symm)).2
  | cons b s =>
    cases t with
    | nil =>
      have hs' : a::u = b::s := by simpa using hs
      have ht' : a::v = b::s := by simpa using ht
      simpa using hs'.trans ht'.symm
    | cons c t =>
      have hb : a=b := List.cons.inj hs |>.1
      have hc : a=c := List.cons.inj ht |>.1
      have H : ((b::s)++(c::t)).Nodup := hs ▸ hn
      have H' := List.nodup_append'.mp H
      have HD := List.disjoint_left.mp H'.2.2
      exact False.elim (HD (a:=a) (by simp [hb]) (by simp [hc]))

theorem interleave_filter_left (p : ℕ → Bool) {xs ys w : List ℕ}
    (h : Interleaving xs ys w)
    (hx : ∀ x ∈ xs, p x = true) (hy : ∀ y ∈ ys, p y = false) :
    w.filter p = xs := by
  induction h with
  | nil => simp
  | @left xs ys w x h ih =>
    simp [hx x (by simp), ih (fun a ha => hx a (by simp [ha])) hy]
  | @right xs ys w y h ih =>
    simp [hy y (by simp), ih hx (fun a ha => hy a (by simp [ha]))]

theorem interleave_filter_right (p : ℕ → Bool) {xs ys w : List ℕ}
    (h : Interleaving xs ys w)
    (hx : ∀ x ∈ xs, p x = false) (hy : ∀ y ∈ ys, p y = true) :
    w.filter p = ys := by
  induction h with
  | nil => simp
  | @left xs ys w x h ih =>
    simp [hx x (by simp), ih (fun a ha => hx a (by simp [ha])) hy]
  | @right xs ys w y h ih =>
    simp [hy y (by simp), ih hx (fun a ha => hy a (by simp [ha]))]

theorem interleave_partition (p : ℕ → Bool) (w : List ℕ) :
    Interleaving (w.filter p) (w.filter (fun x => !p x)) w := by
  induction w with
  | nil => exact .nil
  | cons a w ih =>
    cases H : p a with
    | false => simpa [H] using Interleaving.right a ih
    | true => simpa [H] using Interleaving.left a ih

theorem filters_eq_on (p q : ℕ → Bool) (w : List ℕ)
    (h : ∀ x ∈ w, p x = q x) :
    w.filter p = w.filter q := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [List.filter_cons, h a (by simp)]
    rw [ih (fun b hb => h b (by simp [hb]))]

theorem shuffles_nodup (xs ys : List ℕ) (h : (xs++ys).Nodup) :
    (shuffles xs ys).Nodup := by
  induction xs generalizing ys with
  | nil => simp [shuffles]
  | cons x xs ih =>
    induction ys with
    | nil => simp [shuffles]
    | cons y ys ihy =>
      have hnX : (xs++y::ys).Nodup := (List.nodup_cons.mp h).2
      have hnY : ((x::xs)++ys).Nodup := by
        rw [List.nodup_append'] at h ⊢
        exact ⟨h.1,(List.nodup_cons.mp h.2.1).2,
          List.disjoint_left.mpr (fun a ha hb => List.disjoint_left.mp h.2.2 ha (by simp [hb]))⟩
      have Hxy : x≠y := by
        intro E
        apply (List.nodup_cons.mp h).1
        simp [E]
      rw [shuffles]
      apply List.Nodup.append ((ih _ hnX).map (fun _ _ H => List.cons.inj H |>.2))
        ((ihy hnY).map (fun _ _ H => List.cons.inj H |>.2))
      rw [List.disjoint_left]
      intro w h1 h2
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp h1
      obtain ⟨v,_,hv⟩ := List.mem_map.mp h2
      exact Hxy (List.cons.inj hv |>.1).symm

/-- All output representatives starting at the fixed letter a of the first input. -/
def anchor (a : ℕ) (xs v : List ℕ) : List (List ℕ) :=
  v.cyclicPermutations.flatMap (fun r => (shuffles xs r).map (List.cons a))

theorem anchor_mem {a : ℕ} {xs v w : List ℕ} :
    w ∈ anchor a xs v ↔ ∃ r t, v.IsRotated r ∧ Interleaving xs r t ∧ w=a::t := by
  simp only [anchor,List.mem_flatMap,List.mem_map,List.mem_cyclicPermutations_iff,
    mem_shuffles_iff]
  constructor
  · rintro ⟨r,hr,t,ht,rfl⟩
    exact ⟨r,t,hr.symm,ht,rfl⟩
  · rintro ⟨r,t,hr,ht,rfl⟩
    exact ⟨r,hr.symm,t,ht,rfl⟩

theorem anchor_perm {a : ℕ} {xs v w : List ℕ} (h : w ∈ anchor a xs v) :
    w.Perm ((a::xs)++v) := by
  obtain ⟨r,t,hr,ht,rfl⟩ := anchor_mem.mp h
  exact List.Perm.cons a ((interleave_perm ht).trans (hr.perm.symm.append_left xs))

theorem anchor_word_length {a : ℕ} {xs v w : List ℕ} (h : w ∈ anchor a xs v) :
    w.length = xs.length+1+v.length := by
  simpa [Nat.add_right_comm] using (anchor_perm h).length_eq

theorem length_flatMap_constant {α β : Type*} (l : List α) (f : α → List β) (n : ℕ)
    (h : ∀ x ∈ l, (f x).length=n) :
    (l.flatMap f).length = l.length*n := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp [h a (by simp), ih (fun b hb => h b (by simp [hb])), Nat.add_mul, Nat.add_comm]

theorem anchor_count (a : ℕ) (xs v : List ℕ) (hv : v≠[]) :
    (anchor a xs v).length = v.length * (xs.length+v.length).choose xs.length := by
  unfold anchor
  rw [length_flatMap_constant _ _ ((xs.length+v.length).choose xs.length), 
    List.length_cyclicPermutations_of_ne_nil _ hv]
  intro r hr
  simp only [List.length_map, shuffles_length]
  rw [List.length_mem_cyclicPermutations _ hr]

theorem cross_from_nodup {xs ys : List ℕ} (h : (xs++ys).Nodup) : CrossDistinct xs ys :=
  fun x hx y hy he => (List.disjoint_left.mp (List.nodup_append'.mp h).2.2 hx) (he ▸ hy)

theorem anchor_nodup (a : ℕ) (xs v : List ℕ) (h : ((a::xs)++v).Nodup) :
    (anchor a xs v).Nodup := by
  have hnv : v.Nodup := h.of_append_right
  have hnvx : (xs++v).Nodup := (List.nodup_cons.mp h).2
  have hF : ∀ r ∈ v.cyclicPermutations, (xs++r).Nodup := by
    intro r hr
    exact (((List.mem_cyclicPermutations_iff.mp hr).perm).append_left xs).nodup_iff.mpr hnvx
  unfold anchor
  rw [List.nodup_flatMap]
  constructor
  · intro r hr
    exact (shuffles_nodup xs r (hF r hr)).map (fun _ _ H => List.cons.inj H |>.2)
  · apply (List.pairwise_iff_getElem).mpr
    intro i j hi hj hij
    have hn : (v.cyclicPermutations).Nodup := hnv.cyclicPermutations
    let r := v.cyclicPermutations[i]
    let s := v.cyclicPermutations[j]
    have hr : r ∈ v.cyclicPermutations := List.getElem_mem _
    have hs : s ∈ v.cyclicPermutations := List.getElem_mem _
    have hne : r≠s := by
      intro H
      have e := (List.nodup_iff_injective_get.mp hn) (show v.cyclicPermutations.get ⟨i,hi⟩ = v.cyclicPermutations.get ⟨j,hj⟩ from H)
      exact (Nat.ne_of_lt hij) (congrArg Fin.val e)
    change ((shuffles xs r).map (List.cons a)).Disjoint ((shuffles xs s).map (List.cons a))
    rw [List.disjoint_left]
    intro w h1 h2
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h1
    obtain ⟨t',ht',he⟩ := List.mem_map.mp h2
    have htt' : t'=t := List.cons.inj he |>.2
    subst t'
    let p : ℕ → Bool := fun z => decide (z∈v)
    have hpX : ∀ z ∈ xs, p z = false := by
      intro z hz
      exact decide_eq_false ((List.disjoint_left.mp (List.nodup_append'.mp hnvx).2.2) hz)
    have hpR : ∀ z ∈ r, p z = true := by
      intro z hz
      exact decide_eq_true ((List.mem_cyclicPermutations_iff.mp hr).mem_iff.mp hz)
    have hpS : ∀ z ∈ s, p z = true := by
      intro z hz
      exact decide_eq_true ((List.mem_cyclicPermutations_iff.mp hs).mem_iff.mp hz)
    exact hne ((interleave_filter_right p (mem_interleave ht) hpX hpR).symm.trans
      (interleave_filter_right p (mem_interleave ht') hpX hpS))

end CyclicParity
