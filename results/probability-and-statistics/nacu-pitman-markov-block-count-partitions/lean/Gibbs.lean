import Transfer
import Normal
namespace EPPF

noncomputable def weights (P : Law) : ℕ → ℝ
  | 0 => 1
  | n+1 => f P n * weights P n

theorem weights_pos (P : Law) (hp : PairsPos P) (n : ℕ) : 0 < weights P n := by
  induction n with
  | zero => norm_num [weights]
  | succ n ih => exact mul_pos (f_pos P hp n) ih

theorem weight_prod_pos (P : Law) (hp : PairsPos P) (l : List ℕ) :
    0 < (l.map (weights P)).prod := by
  induction l with
  | nil => simp
  | cons a xs ih => exact mul_pos (weights_pos P hp a) ih

noncomputable def normalized (P : Law) (l : List ℕ) :=
  P.p l / (l.map (weights P)).prod

theorem norm_symm (P : Law) (l m : List ℕ) (h : l.Perm m) :
    normalized P l = normalized P m := by
  unfold normalized
  rw [P.symm h,(h.map (weights P)).prod_eq]

theorem norm_transfer (P : Law) (hs : Single P) (hp : PairsPos P) (h3 : TriplesPos P)
    (a b : ℕ) (xs : List ℕ) :
    normalized P ((a+1)::b::xs) = normalized P (a::(b+1)::xs) := by
  unfold normalized
  simp only [List.map_cons,List.prod_cons,weights]
  have h₁ := weights_pos P hp a
  have h₂ := weights_pos P hp b
  have h₃ := weight_prod_pos P hp xs
  have h₄ := f_pos P hp a
  have h₅ := f_pos P hp b
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  calc
    _ = (P.p ((a+1)::b::xs)*f P b) * (weights P a * weights P b *
      (List.map (weights P) xs).prod) := by ring
    _ = (f P a * P.p (a::(b+1)::xs)) * (weights P a * weights P b *
      (List.map (weights P) xs).prod) := by rw [transfer P hs hp h3 a b xs]
    _ = _ := by ring

noncomputable def V (P : Law) (n k : ℕ) : ℝ :=
  normalized P (if k=0 then [] else (n-k)::List.replicate (k-1) 0)

theorem V_nonneg (P : Law) (hp : PairsPos P) (n k : ℕ) : 0 ≤ V P n k :=
  div_nonneg (P.nonneg _) (weight_prod_pos P hp _).le

theorem normal_eq (l : List ℕ) :
    normal l = (if l.length=0 then [] else (total l-l.length)::List.replicate (l.length-1) 0) := by
  cases l <;> simp [normal,total]

theorem Gibbs_formula (P : Law) (hs : Single P) (hp : PairsPos P) (h3 : TriplesPos P)
    (l : List ℕ) : P.p l = V P (total l) l.length * (l.map (weights P)).prod := by
  have H := transfer_normal (normalized P) (norm_symm P) (norm_transfer P hs hp h3) l
  rw [normal_eq] at H
  change normalized P l = V P (total l) l.length at H
  exact (div_eq_iff (weight_prod_pos P hp l).ne').mp H

theorem gibbs_of_three (P : Law) (hs : Single P) (hp : PairsPos P) (h3 : TriplesPos P) :
    Gibbs P :=
  ⟨weights P,V P,rfl,weights_pos P hp,V_nonneg P hp,Gibbs_formula P hs hp h3⟩
end EPPF
