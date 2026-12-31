import Basics

namespace FHT
open Finset
noncomputable section

/-- Insert the label i on the new rightmost domino, raising old labels
at or above i by one. Fin.succAbove performs exactly this insertion. -/
def insertLabel {k : ℕ} (i : Fin (k+1)) (p : Equiv.Perm (Fin k)) :
    Equiv.Perm (Fin (k+1)) :=
  (finSuccEquiv k).trans (p.optionCongr.trans (finSuccEquiv' i).symm)

@[simp] theorem insertLabel_zero {k : ℕ} (i : Fin (k+1)) (p : Equiv.Perm (Fin k)) :
    insertLabel i p 0 = i := by simp [insertLabel]

@[simp] theorem insertLabel_succ {k : ℕ} (i : Fin (k+1)) (p : Equiv.Perm (Fin k)) (x : Fin k) :
    insertLabel i p x.succ = i.succAbove (p x) := by simp [insertLabel]

theorem insertLabel_injective (k : ℕ) :
    Function.Injective (fun q : Fin (k+1) × Equiv.Perm (Fin k) => insertLabel q.1 q.2) := by
  rintro ⟨i,p⟩ ⟨j,q⟩ h
  have hij : i = j := by
    simpa using congrArg (fun e : Equiv.Perm (Fin (k+1)) => e 0) h
  subst j
  have hpq : p = q := by
    ext x
    have hh := congrArg (fun e : Equiv.Perm (Fin (k+1)) => e x.succ) h
    simp only [insertLabel_succ] at hh
    exact congrArg Fin.val ((finSuccAboveEquiv i).injective (Subtype.ext hh))
  subst q
  rfl

/-- The actual order-preserving label insertion is a bijection. The usual
finite permutation decomposition gives the same cardinality; injectivity
therefore gives surjectivity of this precise map. -/
def labelEquiv (k : ℕ) : Fin (k+1) × Equiv.Perm (Fin k) ≃ Equiv.Perm (Fin (k+1)) :=
  Equiv.ofBijective _ ⟨insertLabel_injective k,
    (Finite.injective_iff_surjective_of_equiv (Equiv.Perm.decomposeFin.symm)).mp
      (insertLabel_injective k)⟩

@[simp] theorem labelEquiv_zero (k : ℕ) (i : Fin (k+1)) (p : Equiv.Perm (Fin k)) :
    labelEquiv k (i,p) 0 = i := insertLabel_zero i p
@[simp] theorem labelEquiv_succ (k : ℕ) (i : Fin (k+1)) (p : Equiv.Perm (Fin k)) (x : Fin k) :
    labelEquiv k (i,p) x.succ = i.succAbove (p x) := insertLabel_succ i p x

abbrev HeadShape (n : ℕ) (c : Bool) :=
  {w : Shape n // w.1.head? = some c}
abbrev HeadTiling (n : ℕ) (c : Bool) :=
  {t : Tiling n // t.1.1.head? = some c}

def stepWeight (c : Bool) : ℕ := if c then 2 else 1

theorem weight_cons (c : Bool) (w : List Bool) :
    weight (c :: w) = weight w + stepWeight c := by cases c <;> simp [stepWeight]

theorem eq_cons_tail {w : List Bool} {c : Bool} (h : w.head? = some c) :
    w = c :: w.tail := by
  cases w with
  | nil => simp at h
  | cons a t => simpa using h

/-- Appending one tile is cons because words are stored in reverse order. -/
def headShapeEquiv (n : ℕ) (c : Bool) :
    Shape n ≃ HeadShape (n+stepWeight c) c where
  toFun w := ⟨⟨c :: w.1, by rw [weight_cons, w.2]⟩, rfl⟩
  invFun v := ⟨v.1.1.tail, by
    have h := v.1.2
    rw [eq_cons_tail v.2, weight_cons] at h
    omega⟩
  left_inv w := Subtype.ext rfl
  right_inv v := Subtype.ext (Subtype.ext (eq_cons_tail v.2).symm)

def headTilingSigma (n : ℕ) (c : Bool) :
    HeadTiling n c ≃ Σ w : HeadShape n c, Labels w.1.1 :=
  { toFun := fun t => ⟨⟨t.1.1,t.2⟩, t.1.2⟩
    invFun := fun t => ⟨⟨t.1.1,t.2⟩, t.1.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

/-- Removing a final monomer leaves the label permutation unchanged. -/
def appendMonoEquiv (n : ℕ) : Tiling n ≃ HeadTiling (n+1) false :=
  (Equiv.sigmaCongr (headShapeEquiv n false)
    (fun w => Equiv.cast (by change Labels w.1 = Labels (false :: w.1); simp [Labels]))).trans
      (headTilingSigma (n+1) false).symm

/-- Append a final domino with a choice of its label. -/
def appendDomEquiv (n : ℕ) : AppendChoice n ≃ FinalDomino (n+2) :=
  let e : (Σ w : Shape n, Labels w.1 × Fin (dom w.1 + 1)) ≃
      Σ w : HeadShape (n+2) true, Labels w.1.1 :=
    Equiv.sigmaCongr (headShapeEquiv n true) (fun w =>
      (Equiv.prodComm _ _).trans ((labelEquiv (dom w.1)).trans
        (Equiv.cast (by change Equiv.Perm (Fin (dom w.1 + 1)) = Labels (true :: w.1); simp [Labels]))))
  (((Equiv.sigmaAssoc (fun (w : Shape n) (_ : Labels w.1) => Fin (dom w.1 + 1))).trans
      (Equiv.sigmaCongrRight (fun _ => Equiv.sigmaEquivProd _ _))).trans e).trans (headTilingSigma (n+2) true).symm

theorem not_end_iff_mono {n : ℕ} (t : Tiling (n+1)) :
    ¬ EndsDomino t ↔ t.1.1.head? = some false := by
  obtain ⟨⟨w, hw⟩, p⟩ := t
  cases w with
  | nil => simp at hw
  | cons c w => cases c <;> simp [EndsDomino]

/-- Every nonempty tiling has either a final monomer or final domino. -/
def finalSplit (n : ℕ) : Tiling (n+1) ≃ Tiling n ⊕ FinalDomino (n+1) := by
  classical
  exact ((Equiv.sumCompl (EndsDomino (n := n+1))).symm.trans (Equiv.sumComm _ _)).trans
    (Equiv.sumCongr ((Equiv.subtypeEquivRight not_end_iff_mono).trans
      (appendMonoEquiv n).symm) (Equiv.refl _))

theorem final_count (n : ℕ) : a (n+1) = a n + b (n+1) := by
  simpa [a,b] using Fintype.card_congr (finalSplit n)

end
end FHT
