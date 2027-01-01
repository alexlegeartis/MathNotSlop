import Joint

open Finset Function
namespace Christensen

/-- Order reversal, with canonical block representatives restored. -/
def reverse {n : ℕ} (P : Part n) : Part n :=
  fromLabel (fun i => P.1 i.rev)

@[simp] theorem reverse_same {n : ℕ} (P : Part n) (i j : Fin n) :
    Same (reverse P) i j ↔ Same P i.rev j.rev := fromLabel_same _ _ _

@[simp] theorem reverse_reverse {n : ℕ} (P : Part n) : reverse (reverse P) = P := by
  apply part_ext
  intro i j
  simp

theorem reverse_inj {n : ℕ} : Function.Injective (@reverse n) := by
  intro P Q h
  have hh := congrArg reverse h
  simpa using hh

theorem contains_reverse_forward {k n : ℕ} (P : Part n) (Q : Part k) :
    Contains P Q → Contains (reverse P) (reverse Q) := by
  rintro ⟨f,hf,h⟩
  let g : Fin k→Fin n := fun i => (f i.rev).rev
  refine ⟨g,?_ ,?_⟩
  · intro i j hij
    exact Fin.rev_strictAnti (hf (Fin.rev_strictAnti hij))
  · intro i j
    simp [g,h]

theorem contains_reverse_iff {k n : ℕ} (P : Part n) (Q : Part k) :
    Contains (reverse P) (reverse Q) ↔ Contains P Q := by
  constructor
  · intro h
    simpa using contains_reverse_forward (reverse P) (reverse Q) h
  · exact contains_reverse_forward P Q

theorem reverse_one {n : ℕ} (a : Fin n) : reverse (oneOut a) = oneOut a.rev := by
  apply part_ext
  intro i j
  rw [reverse_same,same_one,same_one]
  have hi : i.rev=a ↔ i=a.rev := by
    constructor
    · intro h; simpa using congrArg Fin.rev h
    · intro h; simpa [h]
  have hj : j.rev=a ↔ j=a.rev := by
    constructor
    · intro h; simpa using congrArg Fin.rev h
    · intro h; simpa [h]
  rw [hi,hj]

theorem avoid_reverse_image {k l n : ℕ} (Q : Part k) (R : Part l) :
    (avoid (reverse Q) (reverse R) : Finset (Part n)) = (avoid Q R).image reverse := by
  classical
  ext P
  rw [mem_avoid,mem_image]
  constructor
  · intro h
    refine ⟨reverse P,?_,reverse_reverse P⟩
    rw [mem_avoid]
    have h1 : Contains (reverse P) Q ↔ Contains P (reverse Q) := by
      simpa using contains_reverse_iff P (reverse Q)
    have h2 : Contains (reverse P) R ↔ Contains P (reverse R) := by
      simpa using contains_reverse_iff P (reverse R)
    rwa [h1,h2]
  · rintro ⟨S,hS,rfl⟩
    rw [mem_avoid] at hS
    rwa [contains_reverse_iff,contains_reverse_iff]

/-- Simultaneous complementation always preserves every avoidance count,
    irrespective of the extra hypotheses in Conjecture 6.1(ii). -/
theorem simultaneous {k l n : ℕ} (Q : Part k) (R : Part l) :
    (avoid Q R : Finset (Part n)).card =
      (avoid (reverse Q) (reverse R) : Finset (Part n)).card := by
  classical
  rw [avoid_reverse_image,card_image_of_injective _ reverse_inj]

def WilfPairs {k l k' l' : ℕ}
    (P : Part k) (Q : Part l) (R : Part k') (S : Part l') : Prop :=
  ∀ n : ℕ, (avoid P Q : Finset (Part n)).card = (avoid R S : Finset (Part n)).card

theorem simultaneous_wilf {k l : ℕ} (P : Part k) (Q : Part l) :
    WilfPairs P Q (reverse P) (reverse Q) := fun _ => simultaneous P Q

theorem penult_rev_second {d : ℕ} (hd : 3≤d) :
    (penult d hd).rev = second d hd := by
  apply Fin.ext
  simp [penult,second,Fin.val_rev]
  omega

theorem q_reverse_r {d : ℕ} (hd : 3≤d) :
    reverse (oneOut (penult d hd)) = oneOut (second d hd) := by
  rw [reverse_one,penult_rev_second hd]

/-- The noncontainment hypotheses are literal induced-partition avoidance
    at the same size, not assumptions about a pattern word substring. -/
theorem conjecture_hypotheses {d : ℕ} (hd : 3≤d) :
    ¬Contains (oneOut (penult d hd)) (oneOut (top d)) ∧
    ¬Contains (reverse (oneOut (penult d hd))) (oneOut (top d)) := by
  rw [q_reverse_r hd,contains_same_size,contains_same_size]
  refine ⟨?_,?_⟩
  · intro h; exact penult_ne_top hd (one_inj (by omega : 3≤d+1) h)
  · intro h; exact second_ne_top hd (one_inj (by omega : 3≤d+1) h)

/-- For each k=d+1≥4, the exhibited pair contradicts the conjectured
    Wilf equivalence, witnessed at host size d+2. -/
theorem counterexample {d : ℕ} (hd : 3≤d) :
    ¬ WilfPairs (oneOut (top d)) (oneOut (penult d hd))
      (oneOut (top d)) (reverse (oneOut (penult d hd))) := by
  intro h
  have hh := h (d+2)
  rw [q_reverse_r hd] at hh
  have hs := counts_strict hd
  omega

end Christensen
