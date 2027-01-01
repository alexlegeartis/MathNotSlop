import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Linarith
namespace EPPF
def normal (l : List ℕ) : List ℕ :=
  if l = [] then [] else l.sum :: List.replicate (l.length-1) 0

lemma transfer_normal (F : List ℕ → ℝ)
    (symm : ∀ l l' : List ℕ, l.Perm l' → F l = F l')
    (tr : ∀ a b xs, F ((a+1)::b::xs) = F (a::(b+1)::xs)) (l : List ℕ) :
    F l = F (normal l) := by
  have absorb (a b : ℕ) (xs : List ℕ) :
      F (a::b::xs) = F ((a+b)::0::xs) := by
    induction b generalizing a with
    | zero => simp
    | succ b ih =>
      rw [← tr a b xs, ih (a+1),show a+1+b = a+b.succ by omega]
  have aux (xs : List ℕ) (a : ℕ) (ys : List ℕ) :
      F (a :: (xs ++ ys)) =
        F ((a+xs.sum) :: (List.replicate xs.length 0 ++ ys)) := by
    induction xs generalizing a ys with
    | nil => simp
    | cons b xs ih =>
      simp only [List.cons_append,List.length_cons,List.sum_cons]
      rw [absorb]
      calc
        _ = F ((a+b) :: (xs ++ (0::ys))) :=
          symm _ _ (List.Perm.cons _ List.perm_middle.symm)
        _ = _ := by
          rw [ih,← Nat.add_assoc, List.replicate_succ',List.append_assoc]
          rfl
  cases l with
  | nil => rfl
  | cons a xs => simpa [normal] using aux xs a []

lemma affine_positive (f : ℕ → ℝ) (h0 : f 0 = 1)
    (hp : ∀ a, 0 < f a) (hs : ∀ a, f (a+1) + f 0 = f a + f 1) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ a : ℕ, f a = 1 + a*c := by
  have form (a : ℕ) : f a = 1 + a*(f 1-1) := by
    induction a with
    | zero => simp [h0]
    | succ n ih => rw [Nat.cast_succ];linarith [hs n]
  refine ⟨f 1-1,?_,form⟩
  by_contra! h
  obtain ⟨n,hn⟩ := exists_nat_gt (1/(1-f 1))
  linarith [(div_lt_iff₀ (show 0 < 1-f 1 by linarith)).mp hn,hp n,form n]
end EPPF
