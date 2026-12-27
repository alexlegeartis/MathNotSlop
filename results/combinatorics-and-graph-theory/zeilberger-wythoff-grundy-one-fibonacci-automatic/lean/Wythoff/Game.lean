import Std

namespace Wythoff

/-- Reduce one pile, or reduce both by the same positive amount. -/
def Move (x y u v : Nat) : Prop :=
  (u < x ∧ v = y) ∨ (u = x ∧ v < y) ∨ (u < x ∧ u+y = x+v)

theorem Move.lt {x y u v} (h : Move x y u v) : u + v < x + y := by
  unfold Move at h; omega

theorem Move.swap {x y u v} (h : Move x y u v) : Move y x v u := by
  unfold Move at *; omega

/-- Lists for the three move types, with diagonal reductions from 1 to min x y. -/
def options (x y : Nat) : List (Nat × Nat) :=
  (List.range x).map (fun u => (u,y)) ++
  (List.range y).map (fun v => (x,v)) ++
  (List.range (min x y)).map (fun k => (x-(k+1),y-(k+1)))

theorem mem_options {x y u v} : (u,v) ∈ options x y ↔ Move x y u v := by
  simp only [options, List.mem_append, List.mem_map, List.mem_range, Prod.mk.injEq, Move]
  constructor
  · rintro ((⟨_,_,_,_⟩|⟨_,_,_,_⟩)|⟨_,_,_,_⟩) <;> omega
  · rintro (⟨_,_⟩|⟨_,_⟩|⟨_,_⟩)
    · exact .inl (.inl ⟨u,by omega,rfl,by omega⟩)
    · exact .inl (.inr ⟨v,by omega,by omega,rfl⟩)
    · exact .inr ⟨x-u-1,by omega,by omega,by omega⟩

private def search (xs : List Nat) : Nat → Nat
  | 0 => 0
  | k+1 => let j := search xs k; if j ∈ xs then k+1 else j

private theorem search_spec (xs : List Nat) (k : Nat) :
    search xs k ≤ k ∧ (search xs k ∈ xs → search xs k = k) ∧
    ∀ j, j < search xs k → j ∈ xs := by
  induction k with
  | zero => simp [search]
  | succ k ih =>
    rw [search]
    split
    next h =>
      have he := ih.2.1 h
      refine ⟨by omega,fun _ => rfl,fun j hj => ?_⟩
      by_cases e : j = search xs k
      · exact e ▸ h
      · exact ih.2.2 j (by omega)
    next h => exact ⟨by omega,fun hc => False.elim (h hc),ih.2.2⟩

def mex (xs : List Nat) := search xs (xs.sum+1)

theorem mex_spec (xs : List Nat) : mex xs ∉ xs ∧ ∀ j, j < mex xs → j ∈ xs := by
  have bounded {n : Nat} (h : n ∈ xs) : n ≤ xs.sum := by
    induction xs with
    | nil => contradiction
    | cons a l ih =>
      rw [List.sum_cons]
      rcases List.mem_cons.mp h with rfl | h
      · omega
      · have := ih h; omega
  have hs := search_spec xs (xs.sum+1)
  refine ⟨fun h => ?_, hs.2.2⟩
  have := hs.2.1 h
  have := bounded h
  unfold mex at *
  omega

private theorem smaller {x y : Nat} (p : {z // z ∈ options x y}) :
    p.val.1 + p.val.2 < x+y := (mem_options.mp p.property).lt

/-- The actual Sprague–Grundy function, with no restriction on the output. -/
def G (x y : Nat) : Nat :=
  mex ((options x y).attach.map (fun p => G p.val.1 p.val.2))
termination_by x+y
decreasing_by exact smaller _

def Has (R : Nat → Nat → Prop) (x y : Nat) := ∃ u v, Move x y u v ∧ R u v

theorem G_spec (x y : Nat) :
    ¬ Has (fun u v => G u v = G x y) x y ∧
    ∀ j, j < G x y → Has (fun u v => G u v = j) x y := by
  let xs := (options x y).attach.map (fun p => G p.val.1 p.val.2)
  have hm (k : Nat) : k ∈ xs ↔ Has (fun u v => G u v = k) x y := by
    unfold xs Has
    rw [List.mem_map]
    constructor
    · rintro ⟨⟨⟨u,v⟩,hp⟩,_,e⟩
      exact ⟨u,v,mem_options.mp hp,e⟩
    · rintro ⟨u,v,h,e⟩
      exact ⟨⟨(u,v),mem_options.mpr h⟩, List.mem_attach _ _, e⟩
  have eq : G x y = mex xs := by rw [G]
  refine ⟨fun h => (mex_spec xs).1 ((hm _).mpr ?_),fun j hj =>
    (hm j).mp ((mex_spec xs).2 j (eq ▸ hj))⟩
  rw [← eq]; exact h

theorem mex_zero (x y : Nat) :
    G x y = 0 ↔ ¬ Has (fun u v => G u v = 0) x y := by
  obtain ⟨absent,below⟩ := G_spec x y
  constructor
  · intro e; rw [← e]; exact absent
  · intro h; apply Classical.byContradiction; intro hn; exact h (below 0 (by omega))

theorem mex_one (x y : Nat) :
    G x y = 1 ↔ G x y ≠ 0 ∧ ¬ Has (fun u v => G u v = 1) x y := by
  obtain ⟨absent,below⟩ := G_spec x y
  constructor
  · intro e; exact ⟨by omega,by rw [← e]; exact absent⟩
  · rintro ⟨h0,h⟩; apply Classical.byContradiction; intro hn; exact h (below 1 (by omega))

end Wythoff
