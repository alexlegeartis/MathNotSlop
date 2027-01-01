import BlockSign
import Factor
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
namespace CompactChain
open scoped BigOperators
abbrev Bit := ZMod 2
abbrev Block := BlockSign.Bits 6
abbrev Word (n:ℕ) := Fin n → Block
noncomputable section

def sign (b:Bit) : ℝ := (BlockSign.sg b:ℤ)
lemma sign_add (a b:Bit) : sign (a+b)=sign a*sign b := by unfold sign; rw [BlockSign.sg_add,Int.cast_mul]
@[simp] lemma sign_zero : sign 0=1 := by norm_num [sign,BlockSign.sg]
@[simp] lemma sign_one : sign 1= -1 := by norm_num [sign,BlockSign.sg,ZMod.val_one'' (by decide : (2:ℕ)≠1)]
lemma abs_sign (b:Bit) : |sign b|=1 := by fin_cases b <;> norm_num [sign,BlockSign.sg]
lemma sign_sq (b:Bit) : sign b*sign b=1 := by
  have H : ∀ b:Bit,b+b=0 := by decide +kernel
  rw [←sign_add,H,sign_zero]
lemma sign_sum {I:Type*} (s:Finset I) (f:I→Bit) : sign (∑ i∈s,f i)=∏ i∈s,sign (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty=>simp
  | insert i s hi ih=>rw [Finset.sum_insert hi,Finset.prod_insert hi,sign_add,ih]

lemma sum_bit (f:Bit→ℝ) : ∑ b:Bit,f b=f 0+f 1 := by
  rw [← Equiv.sum_comp (ZMod.finEquiv 2).toEquiv f,Fin.sum_univ_two]
  rfl

lemma bitSum (a:Bit) : (∑ b:Bit,sign (a*b))=if a=0 then 2 else 0 := by
  rw [sum_bit,mul_zero,mul_one,sign_zero]
  have H : ∀ a:Bit,a=0 ∨ a=1 := by decide +kernel
  rcases H a with rfl|rfl <;> norm_num

def bdot (x y:Block) : Bit := ∑ j,x j*y j

theorem block_orth (x:Block) : (∑ y:Block,sign (bdot x y))=if x=0 then 64 else 0 := by
  rw [show (fun y:Block=>sign (bdot x y))=(fun y=>∏ j,sign (x j*y j)) by funext y; exact sign_sum _ _]
  rw [sum_words (B:=Bit) (R:=ℝ) (n:=6) (fun j b=>sign (x j*b))]
  simp_rw [bitSum]
  by_cases h:x=0
  · simp [h]; norm_num
  · have H : ∃ j,x j≠0 := by
      by_contra! h'; exact h (funext h')
    obtain ⟨j,hj⟩:=H
    rw [if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)

lemma bdot_add (u v x:Block) : bdot (u+v) x=bdot u x+bdot v x := by
  simp [bdot,Pi.add_apply,add_mul,Finset.sum_add_distrib]

def wordChar {n:ℕ} (u x:Word n) : ℝ := ∏ j,sign (bdot (u j) (x j))
def char {n:ℕ} (u:Word n) (x:Word n×Bit) : ℝ := sign x.2*wordChar u x.1
lemma wordChar_add {n:ℕ} (u v x:Word n) : wordChar u x*wordChar v x=wordChar (u+v) x := by
  rw [wordChar,wordChar,wordChar,←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl; intro j _
  rw [Pi.add_apply,bdot_add,sign_add]
lemma abs_wordChar {n:ℕ} (u x:Word n) : |wordChar u x|=1 := by
  rw [wordChar,Finset.abs_prod]; simp [abs_sign]
lemma abs_char {n:ℕ} (u:Word n) (x:Word n×Bit) : |char u x|=1 := by rw [char,abs_mul,abs_sign,abs_wordChar,mul_one]
lemma sum_char {n:ℕ} (u:Word n) : (∑ x:Word n×Bit,char u x)=0 := by
  simp only [Fintype.sum_prod_type,char,←Finset.sum_mul]
  have H := bitSum (1:Bit)
  norm_num at H
  simp [H]
lemma word_orth {n:ℕ} (u:Word n) : (∑ x:Word n,wordChar u x)=if u=0 then (64:ℝ)^n else 0 := by
  unfold wordChar;rw [sum_words (B:=Block) (R:=ℝ) (n:=n) (fun j b=>sign (bdot (u j) b))];simp_rw [block_orth]
  by_cases h:u=0
  · simp [h]
  · have H : ∃ j,u j≠0 := by by_contra! h'; exact h (funext h')
    obtain ⟨j,hj⟩:=H; rw [if_neg h]; exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)
lemma add_eq_zero_bit (x y:Bit) : x+y=0 ↔ x=y := by
  have H : ∀ x y:Bit,x+y=0 ↔ x=y := by decide +kernel
  exact H x y
lemma word_add_eq_zero {n:ℕ} (u v:Word n) : u+v=0 ↔ u=v := by
  constructor
  · intro h; funext i j; exact (add_eq_zero_bit _ _).1 (congrArg (fun w:Word n=>w i j) h)
  · intro h; subst v; funext i j; exact (add_eq_zero_bit _ _).2 rfl
lemma sum_char_mul {n:ℕ} (u v:Word n) :
   (∑ x:Word n×Bit,char u x*char v x)=if u=v then 2*(64:ℝ)^n else 0 := by
  have H (x:Word n×Bit) : char u x*char v x=wordChar (u+v) x.1 := by
    unfold char
    calc
      sign x.2 * wordChar u x.1 * (sign x.2 * wordChar v x.1) =
        (sign x.2*sign x.2)*(wordChar u x.1*wordChar v x.1) := by ring
      _ = wordChar (u+v) x.1 := by rw [sign_sq,one_mul,wordChar_add]
  rw [Fintype.sum_prod_type]
  simp_rw [H]
  have he (x:Word n) : (∑ _ :Bit,wordChar (u+v) x)=2*wordChar (u+v) x := by rw [sum_bit];ring
  simp_rw [he]
  rw [←Finset.mul_sum,word_orth]
  simp only [word_add_eq_zero]
  split <;> simp_all

lemma bdot_snoc {n:ℕ} (u x:Word n) (a b:Block) : wordChar (Fin.snoc u a) (Fin.snoc x b)=wordChar u x*sign (bdot a b) := by
  simp [wordChar,Fin.prod_univ_castSucc,Fin.snoc_castSucc,Fin.snoc_last]
end
end CompactChain
