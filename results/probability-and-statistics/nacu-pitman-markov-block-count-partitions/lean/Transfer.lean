import Append
namespace EPPF

noncomputable def ratio (P : Law) (a b : ℕ) : ℝ := P.p [a+1,b] / P.p [a,b+1]

noncomputable def f (P : Law) (a : ℕ) : ℝ := ratio P a 0

def PairsPos (P : Law) : Prop := ∀ a b, 0 < P.p [a,b]

def TriplesPos (P : Law) : Prop := ∀ a b c, 0 < P.p [a,b,c]

theorem ratio_pos (P : Law) (hp : PairsPos P) (a b : ℕ) :
    0 < ratio P a b := div_pos (hp _ _) (hp _ _)

theorem f_pos (P : Law) (hp : PairsPos P) (a : ℕ) :
    0 < f P a := ratio_pos P hp a 0

theorem f_zero (P : Law) (hp : PairsPos P) : f P 0 = 1 := by
  unfold f ratio
  rw [P.symm (List.Perm.swap _ _ [] : [1,0].Perm [0,1])]
  exact div_self (hp _ _).ne'

theorem pair_transfer (P : Law) (hs : Single P) (hp : PairsPos P)
    (a b : ℕ) (xs : List ℕ) :
    P.p ((a+1)::b::xs) = ratio P a b * P.p (a::(b+1)::xs) := by
  have H := append_ratio P hs (l:=[a+1,b]) (m:=[a,b+1])
      (by simp [total]; omega) (by simp) (ratio P a b)
      (by unfold ratio; field_simp [(hp _ _).ne']) xs
  exact H

theorem cocycle (P : Law) (hs : Single P) (hp : PairsPos P) (h3 : TriplesPos P)
    (a b : ℕ) : ratio P a b * f P b = f P a := by
  have H₁ := pair_transfer P hs hp a b [1]
  have H₂ := pair_transfer P hs hp b 0 [a+1]
  have H₃ := pair_transfer P hs hp a 0 [b+1]
  change P.p [a+1,b,1] = ratio P a b * P.p [a,b+1,1] at H₁
  change P.p [b+1,0,a+1] = f P b * P.p [b,1,a+1] at H₂
  change P.p [a+1,0,b+1] = f P a * P.p [a,1,b+1] at H₃
  have H₄ : P.p [b+1,0,a+1] = P.p [a+1,0,b+1] :=
    P.symm (by
      calc
        [b+1,0,a+1].Perm [0,b+1,a+1] := List.Perm.swap _ _ _
        List.Perm _ [0,a+1,b+1] := List.Perm.cons _ (List.Perm.swap _ _ _)
        List.Perm _ [a+1,0,b+1] := List.Perm.swap _ _ _)
  have H₅ : P.p [b,1,a+1] = P.p [a+1,b,1] :=
    P.symm (by
      calc
        [b,1,a+1].Perm [b,a+1,1] := List.Perm.cons _ (List.Perm.swap _ _ _)
        List.Perm _ [a+1,b,1] := List.Perm.swap _ _ _)
  have H₆ : P.p [a,1,b+1] = P.p [a,b+1,1] :=
    P.symm (List.Perm.cons _ (List.Perm.swap _ _ _))
  rw [H₄,H₅,H₁] at H₂
  rw [H₆] at H₃
  have H : (ratio P a b * f P b)*P.p [a,b+1,1] = f P a * P.p [a,b+1,1] := by
    calc
      _ = f P b * (ratio P a b * P.p [a,b+1,1]) := by ring
      _ = P.p [a+1,0,b+1] := H₂.symm
      _ = _ := H₃
  exact mul_right_cancel₀ (h3 _ _ _).ne' H

theorem transfer (P : Law) (hs : Single P) (hp : PairsPos P) (h3 : TriplesPos P)
    (a b : ℕ) (xs : List ℕ) :
    P.p ((a+1)::b::xs) * f P b = f P a * P.p (a::(b+1)::xs) := by
  rw [pair_transfer P hs hp]
  calc
    _ = (ratio P a b*f P b)*P.p (a::(b+1)::xs) := by ring
    _ = _ := by rw [cocycle P hs hp h3]
end EPPF
