import Base

open Finset Function
namespace Christensen

/-- All points except x belong to one block; x is a singleton. -/
def oneLabel {n : ℕ} (x i : Fin n) : ℕ := if i=x then 1 else 0
def oneOut {n : ℕ} (x : Fin n) : Part n := fromLabel (oneLabel x)

/-- Two outsiders x,y, either joined in a single pair or separate. -/
def twoLabel {n : ℕ} (x y : Fin n) (b : Bool) (i : Fin n) : ℕ :=
  if i=x then 1 else if i=y then (if b then 1 else 2) else 0

def twoOut {n : ℕ} (x y : Fin n) (b : Bool) : Part n :=
  fromLabel (twoLabel x y b)

@[simp] theorem same_one {n : ℕ} (x i j : Fin n) :
    Same (oneOut x) i j ↔ (i=x ↔ j=x) := by
  rw [oneOut,fromLabel_same]
  by_cases hi : i=x <;> by_cases hj : j=x <;> simp [oneLabel,hi,hj]

theorem same_two {n : ℕ} (x y : Fin n) (b : Bool) (hxy : x≠y) (i j : Fin n) :
    Same (twoOut x y b) i j ↔
      i=j ∨ (i≠x ∧ i≠y ∧ j≠x ∧ j≠y) ∨
       (b=true ∧ ((i=x ∧ j=y) ∨ (i=y ∧ j=x))) := by
  rw [twoOut,fromLabel_same]
  cases b <;>
  by_cases hi : i=x <;> by_cases hi' : i=y <;>
  by_cases hj : j=x <;> by_cases hj' : j=y <;>
    simp_all [twoLabel] <;> aesop

theorem two_swap {n : ℕ} (x y : Fin n) (b : Bool) (hxy : x≠y) :
    twoOut x y b = twoOut y x b := by
  apply part_ext
  intro i j
  rw [same_two x y b hxy,same_two y x b hxy.symm]
  tauto

theorem same_one_anchor {n : ℕ} {x z : Fin n} (hz : z≠x) (i : Fin n) :
    Same (oneOut x) i z ↔ i≠x := by simp [hz]

theorem same_two_anchor {n : ℕ} {x y z : Fin n} (b : Bool)
    (hxy : x≠y) (hzx : z≠x) (hzy : z≠y) (i : Fin n) :
    Same (twoOut x y b) i z ↔ i≠x ∧ i≠y := by
  rw [same_two x y b hxy]
  constructor
  · intro h
    rcases h with h|h|h
    · simpa [h] using And.intro hzx hzy
    · exact ⟨h.1,h.2.1⟩
    · rcases h.2 with h|h <;> simp_all
  · intro h
    exact Or.inr (Or.inl ⟨h.1,h.2,hzx,hzy⟩)

theorem same_two_pair {n : ℕ} {x y : Fin n} (b : Bool) (hxy : x≠y) :
    Same (twoOut x y b) x y ↔ b=true := by
  simp [same_two x y b hxy,hxy,hxy.symm]

/-- Classifying a host after choosing which single point is deleted.
    The repeated block is determined on every retained position. The
    extra point either joins that block, joins the retained outsider,
    or is a new singleton. -/
theorem classify_delete {k : ℕ} (hk : 2 ≤ k) (P : Part (k+1))
    (p : Fin (k+1)) (a : Fin k)
    (h : ∀ i j, Same P (p.succAbove i) (p.succAbove j) ↔ Same (oneOut a) i j) :
    P = oneOut (p.succAbove a) ∨ ∃ b : Bool, P = twoOut (p.succAbove a) p b := by
  let x := p.succAbove a
  have hxp : x≠p := Fin.succAbove_ne p a
  have hb : ∃ t : Fin k, t≠a := by
    by_cases ha : a.val=0
    · exact ⟨⟨1,by omega⟩,by intro q; have := congrArg Fin.val q; simp at this; omega⟩
    · exact ⟨⟨0,by omega⟩,by intro q; have := congrArg Fin.val q; simp at this; omega⟩
  obtain ⟨t,ht⟩ := hb
  let z := p.succAbove t
  have hxz : ¬Same P x z := by
    change ¬Same P (p.succAbove a) (p.succAbove t)
    rw [h a t,same_one]
    simp [ht]
  have hrest (u : Fin (k+1)) (hup : u≠p) (hux : u≠x) : Same P u z := by
    obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hup
    have hj : j≠a := by intro he; exact hux (congrArg p.succAbove he)
    change Same P (p.succAbove j) (p.succAbove t)
    rw [h j t,same_one]
    simp [hj,ht]
  by_cases hpz : Same P p z
  · left
    change P = oneOut x
    apply part_ext
    intro i j
    have hre (u : Fin (k+1)) :
        P.1 u = if u=x then P.1 x else P.1 z := by
      by_cases hux : u=x
      · simp [hux]
      · rw [if_neg hux]
        by_cases hup : u=p
        · simpa [hup,Same] using hpz
        · exact hrest u hup hux
    rw [same_one]
    unfold Same at *
    rw [hre i,hre j]
    by_cases hi : i=x <;> by_cases hj : j=x <;>
      simp [hi,hj,hxz,Ne.symm hxz]
  · right
    let b := decide (Same P x p)
    refine ⟨b,?_⟩
    change P = twoOut x p b
    apply part_ext
    intro i j
    have hre (u : Fin (k+1)) : P.1 u =
        if u=x then P.1 x else if u=p then P.1 p else P.1 z := by
      by_cases hux : u=x
      · simp [hux]
      · rw [if_neg hux]
        by_cases hup : u=p
        · simp [hup]
        · rw [if_neg hup]; exact hrest u hup hux
    rw [same_two x p b hxp,show b=true ↔ Same P x p by simp [b]]
    unfold Same at *
    rw [hre i,hre j]
    clear hre h hrest
    by_cases hi : i=x <;> by_cases hi' : i=p <;>
    by_cases hj : j=x <;> by_cases hj' : j=p <;>
      simp only [hi,hi',hj,hj',if_true,if_false,not_true_eq_false,not_false_eq_true,
        true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false] <;> aesop

/-- If the retained outsider is x, deleting a different point induces its
    one-outsider pattern. -/
theorem one_delete {k : ℕ} (p : Fin (k+1)) (a : Fin k) :
    ∀ i j, Same (oneOut (p.succAbove a)) (p.succAbove i) (p.succAbove j) ↔ Same (oneOut a) i j := by
  intro i j
  simp [Fin.succAbove_right_inj]

theorem two_delete {k : ℕ} (p : Fin (k+1)) (a : Fin k) (b : Bool) :
    ∀ i j, Same (twoOut (p.succAbove a) p b) (p.succAbove i) (p.succAbove j) ↔ Same (oneOut a) i j := by
  intro i j
  rw [same_two _ _ _ (Fin.succAbove_ne p a),same_one]
  simp only [Fin.succAbove_right_inj,Fin.succAbove_ne,not_false_eq_true,and_true,false_or,
    and_false,or_false, true_and]
  by_cases hi : i=a <;> by_cases hj : j=a <;> simp_all <;> aesop

end Christensen
