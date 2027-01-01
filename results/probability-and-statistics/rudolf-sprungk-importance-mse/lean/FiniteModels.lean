import Expansion
import Three
import Balance
open Finset
noncomputable section
namespace RS
variable {S : Type*} [Fintype S] [DecidableEq S]
/-- The probability of a proposal y and its subsequent accepted/rejected state z. -/
def jointStep (p q : S→ℝ) (x y z : S) :=
  (if z=y then accepted p q x y else 0)+(if z=x then q y-accepted p q x y else 0)
theorem jointStep_nonneg (p q : S→ℝ) (hp : ∀ i,0<p i) (hq : ∀ i,0≤q i) (x y z : S) :
    0≤jointStep p q x y z := by
  have H : 0≤accepted p q x y := le_min (hq y) (div_nonneg (mul_nonneg (hp y).le (hq x)) (hp x).le)
  have J : accepted p q x y≤q y := min_le_left _ _
  unfold jointStep
  split_ifs <;> linarith
theorem joint_proposal (p q : S→ℝ) (x y : S) :
    ∑ z,jointStep p q x y z=q y := by
  simp [jointStep,sum_add_distrib]
theorem joint_transition (p q : S→ℝ) (hs : ∑ i,q i=1) (x z : S) :
    ∑ y,jointStep p q x y z=transMH p q x z := by
  unfold jointStep transMH
  rw [sum_add_distrib]
  have H : (∑ y : S,if z=y then accepted p q x y else 0)=accepted p q x z := by
    simp [eq_comm]
  rw [H]
  split_ifs with h
  · subst z
    simp only [if_true,sum_sub_distrib,hs]
    have K := sum_erase_add univ (accepted p q x) (mem_univ x)
    linarith
  · simp [h]
/-- Finite proposal-word probability, conditioned on an arbitrary initial state. -/
def proposalWord (p q : S→ℝ) : S→List S→ℝ
  | _,[] => 1
  | x,y::ys => ∑ z,jointStep p q x y z*proposalWord p q z ys
theorem proposalWord_product (p q : S→ℝ) (x : S) (ys : List S) :
    proposalWord p q x ys=(ys.map q).prod := by
  induction ys generalizing x with
  | nil => rfl
  | cons y ys ih =>
    simp only [proposalWord,List.map_cons,List.prod_cons,ih,←sum_mul,joint_proposal]

/-- These finite ensembles are stationary independence-proposal MH examples, not just
arbitrary ratios of iid weights. -/
theorem three_stationary {d e : ℝ} (hd : 0<d) (hd1 : d<1) (he : 0<e) (he1 : e<1) :
    (∀ x y,0≤transMH (p3 d) (q3 e) x y) ∧
    (∀ x,∑ y,transMH (p3 d) (q3 e) x y=1) ∧
    (∀ y,∑ x,p3 d x*transMH (p3 d) (q3 e) x y=p3 d y) ∧
    (∀ x ys,proposalWord (p3 d) (q3 e) x ys=(ys.map (q3 e)).prod) :=
  ⟨posMH _ _ (p3_pos hd hd1) (fun x=>(q3_pos he he1 x).le) (q3_sum e),
   rowMH _ _,stationaryMH _ _ (p3_pos hd hd1),proposalWord_product _ _⟩
theorem two_stationary {q : ℝ} (hq : 0<q) (hq1 : q<1) :
    (∀ x y,0≤transMH p2 (wt q) x y) ∧
    (∀ x,∑ y,transMH p2 (wt q) x y=1) ∧
    (∀ y,∑ x,p2 x*transMH p2 (wt q) x y=p2 y) ∧
    (∀ x ys,proposalWord p2 (wt q) x ys=(ys.map (wt q)).prod) :=
  ⟨posMH _ _ p2_pos (fun x=>(wt_pos hq hq1 x).le) (wt_sum q),
   rowMH _ _,stationaryMH _ _ p2_pos,proposalWord_product _ _⟩

theorem three_sharp {d e : ℝ} (hd : 0<d) (hd1 : d<1) (he : 0<e) (he1 : e<1)
    {n : ℕ} (hn : 0<n) :
    (1-e)^(n+1)*(1/(∑ x : Three,p3 d x*|g3 x|))^2≤(n:ℝ)*mse3 d e n/var3 d e := by
  rw [p3_abs]
  exact three_ratio hd hd1 he he1 hn
end RS
