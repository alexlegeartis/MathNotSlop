import Wythoff.Consequences
import Wythoff.Game

namespace Wythoff
noncomputable section

def Pair (g : Bool) (x y : Nat) : Prop :=
  ∃ i, (x = a g i ∧ y = b g i) ∨ (x = b g i ∧ y = a g i)

theorem Pair.swap {g x y} (h : Pair g x y) : Pair g y x := by
  obtain ⟨i,hi⟩ := h
  exact ⟨i,by omega⟩

theorem Has.swap {g x y} (h : Has (Pair g) x y) : Has (Pair g) y x := by
  obtain ⟨u,v,m,p⟩ := h
  exact ⟨v,u,m.swap,p.swap⟩

private theorem Single.same {p : Nat → Prop} {i j : Nat} (h : Single p)
    (hi : p i) (hj : p j) : i = j := by
  obtain ⟨_,_,hu⟩ := h
  exact (hu i hi).trans (hu j hj).symm

/-- Distinct unordered pairs cannot share a coordinate or an absolute difference. -/
theorem safe {g x y} (h : Pair g x y) : ¬ Has (Pair g) x y := by
  obtain ⟨i,hi⟩ := h
  rintro ⟨u,v,m,j,hj⟩
  have e : i = j := by
    rcases m with ⟨_,_⟩ | ⟨_,_⟩ | ⟨_,_⟩
    · exact (coordinate g y).same (i := i) (j := j) (by omega) (by omega)
    · exact (coordinate g x).same (i := i) (j := j) (by omega) (by omega)
    · apply (diagonal g (d g i)).same (i := i) (j := j) rfl
      unfold b at hi hj
      omega
  subst j
  have := m.lt
  omega

theorem disjoint {x y} (h : Pair true x y) : ¬ Pair false x y := by
  obtain ⟨i,hi⟩ := h
  rintro ⟨j,hj⟩
  have hne := (crossing i).1
  unfold P at hne
  unfold b at hi hj
  rw [d_zero] at hj
  have e : j = d true i := by omega
  subst j
  omega

def Blocked (g : Bool) (x y : Nat) : Prop := g = true ∧ Pair false x y

/-- Locate the pair on the diagonal. If it is farther from the origin
than (x,y), use the pair containing x. Only inversions need the local test. -/
private theorem cover_sorted (g : Bool) (x y : Nat) (hxy : x ≤ y) :
    Pair g x y ∨ Blocked g x y ∨ Has (Pair g) x y := by
  obtain ⟨j,hj,_⟩ := diagonal g (y-x)
  by_cases he : x = a g j
  · exact .inl ⟨j,.inl ⟨he,by unfold b; omega⟩⟩
  by_cases ha : a g j < x
  · exact .inr (.inr ⟨a g j,b g j,.inr (.inr ⟨ha,by unfold b; omega⟩),j,.inl ⟨rfl,rfl⟩⟩)
  obtain ⟨i,hi,_⟩ := coordinate g x
  rcases hi with hx | hx
  · have ij : i < j := by
      by_cases e : j < i
      · have := increasing g e; omega
      · have : j ≠ i := by intro e; subst j; omega
        omega
    by_cases e : b g i = y
    · exact .inl ⟨i,.inl ⟨hx.symm,e.symm⟩⟩
    by_cases hb : b g i < y
    · exact .inr (.inr ⟨x,b g i,.inr (.inl ⟨rfl,hb⟩),i,.inl ⟨hx.symm,rfl⟩⟩)
    have inv : d g j < d g i := by unfold b at e hb; omega
    cases g
    · simp only [d_zero] at inv; omega
    · rcases (crossing i).2 j ij inv with hz | ⟨k,hk,hy⟩
      · unfold P at hz
        right; left
        exact ⟨rfl,d true j,.inl ⟨by omega,by unfold b; rw [d_zero]; omega⟩⟩
      · have := increasing true hk
        right; right
        exact ⟨a true k,y,.inl ⟨by omega,rfl⟩,k,.inl ⟨rfl,by omega⟩⟩
  · by_cases e : a g i = y
    · exact .inl ⟨i,.inr ⟨hx.symm,e.symm⟩⟩
    · exact .inr (.inr ⟨x,a g i,.inr (.inl ⟨rfl,by unfold b at hx; omega⟩),i,
        .inr ⟨hx.symm,rfl⟩⟩)

theorem certificate (g : Bool) (x y : Nat) :
    Pair g x y ↔ ¬ Blocked g x y ∧ ¬ Has (Pair g) x y := by
  constructor
  · intro h
    refine ⟨?_, safe h⟩
    rintro ⟨rfl,h0⟩
    exact disjoint h h0
  · rintro ⟨hz,hm⟩
    by_cases h : x ≤ y
    · exact (cover_sorted g x y h).resolve_right (fun e => e.elim hz hm)
    · rcases cover_sorted g y x (by omega) with p | ⟨hg,p⟩ | p
      · exact p.swap
      · exact False.elim (hz ⟨hg,p.swap⟩)
      · exact False.elim (hm p.swap)

theorem mex_certificate (x y : Nat) :
    Pair true x y ↔ ¬ Pair false x y ∧ ¬ Has (Pair true) x y := by
  simpa only [Blocked, true_and] using certificate true x y

/-- Induct on the sum of the piles, establishing the zero layer at
each position before using it in the one layer. -/
theorem layers (x y : Nat) : (G x y = 0 ↔ Pair false x y) ∧ (G x y = 1 ↔ Pair true x y) := by
  induction x,y using G.induct with
  | case1 x y ih =>
    have h0 : Has (fun u v => G u v = 0) x y ↔ Has (Pair false) x y := by
      constructor
      · rintro ⟨u,v,m,h⟩
        exact ⟨u,v,m,(ih ⟨(u,v),mem_options.mpr m⟩).1.mp h⟩
      · rintro ⟨u,v,m,h⟩
        exact ⟨u,v,m,(ih ⟨(u,v),mem_options.mpr m⟩).1.mpr h⟩
    have h1 : Has (fun u v => G u v = 1) x y ↔ Has (Pair true) x y := by
      constructor
      · rintro ⟨u,v,m,h⟩
        exact ⟨u,v,m,(ih ⟨(u,v),mem_options.mpr m⟩).2.mp h⟩
      · rintro ⟨u,v,m,h⟩
        exact ⟨u,v,m,(ih ⟨(u,v),mem_options.mpr m⟩).2.mpr h⟩
    have z : G x y = 0 ↔ Pair false x y := by
      rw [mex_zero, h0, certificate]
      simp [Blocked]
    exact ⟨z,by rw [mex_one,Ne,z,h1,mex_certificate]⟩

end
end Wythoff
