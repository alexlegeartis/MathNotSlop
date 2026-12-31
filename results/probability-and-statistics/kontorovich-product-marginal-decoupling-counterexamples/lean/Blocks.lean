import Condition
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.Card
open scoped BigOperators
open Set Function
namespace Kontorovich
noncomputable section

abbrev Pair := Bool×Bool
abbrev BlockWord (m : ℕ) := Fin m→Pair
abbrev Coord (m : ℕ) := Fin m×Bool

def num {m : ℕ} (i : Coord m) : ℕ := 2*i.1.val+(if i.2 then 1 else 0)

def bit {m : ℕ} (x : BlockWord m) (i : Coord m) : Bool :=
  if i.2 then (x i.1).2 else (x i.1).1

theorem num_lt {m : ℕ} (i : Coord m) : num i<2*m := by
  obtain ⟨r,b⟩:=i
  have hr:=r.isLt
  cases b <;> simp [num] <;> omega

theorem num_injective (m : ℕ) : Injective (num (m:=m)) := by
  rintro ⟨r,b⟩ ⟨s,c⟩ h
  cases b <;> cases c <;> simp [num] at h
  · exact Prod.ext (Fin.ext (by omega)) rfl
  · omega
  · omega
  · exact Prod.ext (Fin.ext (by omega)) rfl

/-- The order on paired coordinates really is the original consecutive
coordinate order 0,1,...,2m-1, not a graph distance on pairs. -/
def coordEquiv (m : ℕ) : Coord m≃Fin (2*m) :=
  Equiv.ofBijective (fun i=>⟨num i,num_lt i⟩) ⟨
    fun i j h=>num_injective m (congrArg Fin.val h),
    by
      intro j
      let r : Fin m := ⟨j.val/2,by have H:=j.isLt; omega⟩
      let b : Bool := decide (j.val%2=1)
      refine ⟨(r,b),Fin.ext ?_⟩
      by_cases h : j.val%2=1 <;> simp [num,r,b,h] <;> omega⟩

theorem coordEquiv_val {m : ℕ} (i : Coord m) : (coordEquiv m i).val=num i := rfl

def wordEquiv (m : ℕ) : BlockWord m≃(Fin (2*m)→Bool) where
  toFun x j := bit x ((coordEquiv m).symm j)
  invFun y r := (y (coordEquiv m (r,false)),y (coordEquiv m (r,true)))
  left_inv x := by
    funext r
    simp [bit]
  right_inv y := by
    funext j
    let i := (coordEquiv m).symm j
    have hj : coordEquiv m i=j := (coordEquiv m).apply_symm_apply j
    change bit (fun r=>(y (coordEquiv m (r,false)),y (coordEquiv m (r,true)))) i=y j
    rw [←hj]
    rcases i with ⟨r,b⟩; cases b <;> rfl

theorem wordEquiv_bit {m : ℕ} (x : BlockWord m) (i : Coord m) :
    wordEquiv m x (coordEquiv m i)=bit x i := by
  change bit x ((coordEquiv m).symm (coordEquiv m i))=_
  rw [Equiv.symm_apply_apply]

def pairWeight (p : ℝ) (s : Pair) : ℝ :=
  if s.1=s.2 then p/2 else (1-p)/2

def agree (s : Pair) : ℝ := if s.1=s.2 then 1 else 0

theorem pair_weight_valid {p : ℝ} (hp : 0≤p) (hp1 : p≤1) : Valid (pairWeight p) := by
  refine ⟨fun s=>by unfold pairWeight; split_ifs <;> linarith,?_⟩
  rw [Fintype.sum_prod_type]
  simp [Fintype.sum_bool,pairWeight]
  ring

theorem pair_weight_full {p : ℝ} (hp : 0<p) (hp1 : p<1) : FullSupport (pairWeight p) :=
  ⟨pair_weight_valid hp.le hp1.le,fun s=>by unfold pairWeight; split_ifs <;> linarith⟩

theorem pair_agree_mean {p : ℝ} : expect (pairWeight p) agree=p := by
  rw [expect,Fintype.sum_prod_type]
  simp [Fintype.sum_bool,pairWeight,agree]
  ring

def pairBit (s : Pair) (b : Bool) : Bool := if b then s.2 else s.1

theorem pair_fair (p : ℝ) (b c : Bool) :
    pushWeight (pairWeight p) (fun s=>pairBit s b) c=1/2 := by
  classical
  unfold pushWeight mass
  rw [Fintype.sum_prod_type]
  cases b <;> cases c <;> simp [Fintype.sum_bool,pairBit,pairWeight] <;> ring

def law (m : ℕ) (p : ℝ) : Weight (BlockWord m) := productWeight (fun _=>pairWeight p)
abbrev mu (m : ℕ) : Weight (BlockWord m) := law m (3/4)
abbrev nu (m : ℕ) : Weight (BlockWord m) := law m (1/2)

theorem law_valid (m : ℕ) {p : ℝ} (hp : 0≤p) (hp1 : p≤1) : Valid (law m p) :=
  product_valid _ (fun _=>pair_weight_valid hp hp1)

theorem law_full (m : ℕ) {p : ℝ} (hp : 0<p) (hp1 : p<1) : FullSupport (law m p) :=
  product_full _ (fun _=>pair_weight_full hp hp1)

theorem mu_full (m : ℕ) : FullSupport (mu m) := law_full m (by norm_num) (by norm_num)
theorem nu_full (m : ℕ) : FullSupport (nu m) := law_full m (by norm_num) (by norm_num)

theorem coord_marginal (m : ℕ) {p : ℝ} (hp : 0≤p) (hp1 : p≤1) (i : Coord m) (b : Bool) :
    pushWeight (law m p) (fun x=>bit x i) b=1/2 := by
  classical
  rw [pushWeight,mass_eq_expect]
  have H : ({x : BlockWord m|bit x i=b}.indicator (fun _=>(1:ℝ)))=
      (fun x=>({s : Pair|pairBit s i.2=b}.indicator (fun _=>(1:ℝ))) (x i.1)) := by
    funext x; simp [Set.indicator_apply,bit,pairBit]
  rw [H]
  unfold law
  rw [expect_one_coord _ (fun _=>pair_weight_valid hp hp1) i.1,←mass_eq_expect]
  exact pair_fair p i.2 b

theorem uniform_pair (s : Pair) : pairWeight (1/2) s=1/4 := by
  unfold pairWeight; split_ifs <;> norm_num

theorem nu_uniform (m : ℕ) (x : BlockWord m) : nu m x=(1/4:ℝ)^m := by
  simp only [law,productWeight,uniform_pair,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

/-- Literally the product of the one-coordinate marginal masses, indexed
by the actual 2m Hamming coordinates. -/
def productMarginal {m : ℕ} (w : Weight (BlockWord m)) (x : BlockWord m) : ℝ :=
  ∏i : Coord m,pushWeight w (fun z=>bit z i) (bit x i)

theorem nu_is_productMarginal (m : ℕ) : productMarginal (mu m)=nu m := by
  funext x
  unfold productMarginal
  simp_rw [coord_marginal m (by norm_num : (0:ℝ)≤3/4) (by norm_num : (3/4:ℝ)≤1)]
  rw [nu_uniform,Finset.prod_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,mul_comm m 2,pow_mul]
  norm_num

def score {m : ℕ} (x : BlockWord m) : ℝ := ∑r,agree (x r)
def hamming {m : ℕ} (x y : BlockWord m) : ℝ := ∑i : Coord m,if bit x i=bit y i then 0 else 1

theorem agree_nonneg (s : Pair) : 0≤agree s := by unfold agree; split_ifs <;> norm_num
theorem agree_le_one (s : Pair) : agree s≤1 := by unfold agree; split_ifs <;> norm_num
theorem score_nonneg {m : ℕ} (x : BlockWord m) : 0≤score x :=
  Finset.sum_nonneg fun r _=>agree_nonneg _
theorem score_le_m {m : ℕ} (x : BlockWord m) : score x≤m := by
  calc
    _ ≤ ∑_ : Fin m,(1:ℝ) := Finset.sum_le_sum (fun r _=>agree_le_one _)
    _ = _ := by simp

theorem expect_score (m : ℕ) {p : ℝ} (hp : 0≤p) (hp1 : p≤1) :
    expect (law m p) score=(m:ℝ)*p := by
  unfold score law
  rw [expect_sum]
  simp_rw [expect_one_coord _ (fun _=>pair_weight_valid hp hp1),pair_agree_mean]
  simp

def pairHamming (s t : Pair) : ℝ :=
  (if s.1=t.1 then 0 else 1)+(if s.2=t.2 then 0 else 1)

theorem agree_diff (s t : Pair) : |agree s-agree t|≤pairHamming s t := by
  obtain ⟨a,b⟩:=s; obtain ⟨c,d⟩:=t
  cases a <;> cases b <;> cases c <;> cases d <;> norm_num [agree,pairHamming]

theorem hamming_pairs {m : ℕ} (x y : BlockWord m) :
    hamming x y=∑r,pairHamming (x r) (y r) := by
  unfold hamming
  rw [Fintype.sum_prod_type]
  simp [Fintype.sum_bool,bit,pairHamming,add_comm]

theorem score_lip {m : ℕ} (x y : BlockWord m) : |score x-score y|≤hamming x y := by
  rw [score,score,←Finset.sum_sub_distrib,hamming_pairs]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _=>agree_diff _ _)

theorem hamming_original {m : ℕ} (x y : BlockWord m) :
    hamming x y=∑i : Fin (2*m),if wordEquiv m x i=wordEquiv m y i then 0 else 1 := by
  unfold hamming
  apply Fintype.sum_equiv (coordEquiv m)
  intro i
  rw [wordEquiv_bit,wordEquiv_bit]

def phi {m : ℕ} (x : BlockWord m) : ℝ := max (score x-5*(m:ℝ)/8) 0

theorem phi_nonneg {m : ℕ} (x : BlockWord m) : 0≤phi x := le_max_right _ _
theorem phi_le_m {m : ℕ} (x : BlockWord m) : phi x≤m := by
  apply max_le (by linarith [score_le_m x,Nat.cast_nonneg (α:=ℝ) m]) (Nat.cast_nonneg m)

theorem max_zero_lip (a b : ℝ) : |max a 0-max b 0|≤|a-b| := by
  by_cases ha : 0≤a <;> by_cases hb : 0≤b
  · rw [max_eq_left ha,max_eq_left hb]
  · rw [max_eq_left ha,max_eq_right (not_le.mp hb).le,sub_zero,abs_of_nonneg ha,
      abs_of_nonneg (by linarith)]
    linarith
  · rw [max_eq_right (not_le.mp ha).le,max_eq_left hb,zero_sub,abs_neg,abs_of_nonneg hb,
      abs_of_nonpos (by linarith)]
    linarith
  · rw [max_eq_right (not_le.mp ha).le,max_eq_right (not_le.mp hb).le,sub_self,abs_zero]
    exact abs_nonneg _

theorem phi_lip {m : ℕ} (x y : BlockWord m) : |phi x-phi y|≤hamming x y := by
  have H := max_zero_lip (score x-5*(m:ℝ)/8) (score y-5*(m:ℝ)/8)
  unfold phi
  refine H.trans ?_
  rw [show (score x-5*(m:ℝ)/8)-(score y-5*(m:ℝ)/8)=score x-score y by ring]
  exact score_lip x y

def event (m : ℕ) : Set (BlockWord m) := {x|5*(m:ℝ)/8≤score x}

theorem phi_le_event {m : ℕ} (x : BlockWord m) :
    phi x≤(event m).indicator (fun _=>(m:ℝ)) x := by
  classical
  by_cases h : x∈event m
  · simpa [Set.indicator_apply,h] using phi_le_m x
  · have H : score x-5*(m:ℝ)/8≤0 := by
      apply sub_nonpos.mpr
      exact (lt_of_not_ge h).le
    simp [Set.indicator_apply,h,phi,max_eq_right H]

theorem mu_phi_lower (m : ℕ) : (m:ℝ)/8≤expect (mu m) phi := by
  have H := expect_mono (mu_full m).1 (fun x : BlockWord m=>le_max_left (score x-5*(m:ℝ)/8) 0)
  rw [expect_sub,expect_score m (by norm_num : (0:ℝ)≤3/4) (by norm_num : (3/4:ℝ)≤1),
    expect_const (mu_full m).1] at H
  change (m:ℝ)*(3/4)-5*(m:ℝ)/8≤expect (mu m) phi at H
  linarith

end
end Kontorovich
