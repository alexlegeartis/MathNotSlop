import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
open scoped BigOperators
open Set Function
namespace Bacher
noncomputable section
abbrev DIndex := Fin 3×Fin 3
abbrev Word (k : ℕ) := Fin k→DIndex
abbrev Mask (k : ℕ) := Fin k→Bool

def ad (i : Fin 3) : ℕ := ![0,1,3] i
def bd (i : Fin 3) : ℕ := ![0,7,12] i
def digit (b : Bool) (x : DIndex) : ℕ := ad x.1+(if b then 12-bd x.2 else bd x.2)

theorem digit_le : ∀b x,digit b x≤15 := by decide
theorem digit_injective (b : Bool) : Injective (digit b) := by cases b <;> decide
theorem digit_zero (b : Bool) : ∃x,digit b x=0 := by cases b <;> decide
theorem digit_top (b : Bool) : ∃x,digit b x=15 := by cases b <;> decide
theorem digit_top_minus_two (b : Bool) : ∃x,digit b x=13 := by cases b <;> decide
theorem digit_no_two : ∀b x,digit b x≠2 := by decide
theorem digit_seven_false : ∃x,digit false x=7 := by decide
theorem digit_seven_true : ∀x,digit true x≠7 := by decide

def enc : {k : ℕ}→(Fin k→ℕ)→ℕ
  | 0,_=>0
  | k+1,f=>f 0+32*enc (fun i : Fin k=>f i.succ)
def maxEnc : ℕ→ℕ
  | 0=>0
  | k+1=>15+32*maxEnc k

theorem enc_zero {k : ℕ} : enc (fun _ : Fin k=>0)=0 := by
  induction k with
  | zero=>rfl
  | succ k ih=>simp [enc,ih]
theorem enc_top {k : ℕ} : enc (fun _ : Fin k=>15)=maxEnc k := by
  induction k with
  | zero=>rfl
  | succ k ih=>simp [enc,maxEnc,ih]
theorem enc_le_top {k : ℕ} (f : Fin k→ℕ) (h : ∀i,f i≤15) : enc f≤maxEnc k := by
  induction k with
  | zero=>rfl
  | succ k ih=>
    rw [enc,maxEnc]
    have ht := ih (fun i=>f i.succ) (fun i=>h i.succ)
    have h0 := h 0
    omega

theorem enc_injective_bounded {k : ℕ} {f g : Fin k→ℕ}
    (hf : ∀i,f i<32) (hg : ∀i,g i<32) (he : enc f=enc g) : f=g := by
  induction k with
  | zero=>funext i; exact Fin.elim0 i
  | succ k ih=>
    rw [enc,enc] at he
    have hf0 := hf 0
    have hg0 := hg 0
    have h0 : f 0=g 0 := by have H := congrArg (fun n : ℕ=>n%32) he; omega
    have ht : enc (fun i : Fin k=>f i.succ)=enc (fun i : Fin k=>g i.succ) := by omega
    have ht' := ih (fun i=>hf i.succ) (fun i=>hg i.succ) ht
    funext i
    refine Fin.cases h0 (fun j=>congrFun ht' j) i

theorem enc_diff {k : ℕ} {f g u v : Fin k→ℕ}
    (h : ∀i,(f i:ℤ)-(g i:ℤ)=(u i:ℤ)-(v i:ℤ)) :
    (enc f:ℤ)-(enc g:ℤ)=(enc u:ℤ)-(enc v:ℤ) := by
  induction k with
  | zero=>simp [enc]
  | succ k ih=>
    have ht := ih (fun i=>h i.succ)
    have h0 := h 0
    simp only [enc,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    omega

def code {k : ℕ} (b : Mask k) (x : Word k) : ℕ := enc (fun i=>digit (b i) (x i))
def E {k : ℕ} (b : Mask k) : Set ℤ := {n|∃x : Word k,(code b x:ℤ)=n}
theorem code_le {k : ℕ} (b : Mask k) (x : Word k) : code b x≤maxEnc k :=
  enc_le_top _ (fun i=>digit_le _ _)
theorem code_injective {k : ℕ} (b : Mask k) : Injective (code b) := by
  intro x y he
  have hd := enc_injective_bounded (f:=fun i=>digit (b i) (x i)) (g:=fun i=>digit (b i) (y i))
    (fun i=>(digit_le _ _).trans_lt (by decide)) (fun i=>(digit_le _ _).trans_lt (by decide)) he
  funext i
  exact digit_injective (b i) (congrFun hd i)
theorem E_bound {k : ℕ} (b : Mask k) {n : ℤ} (hn : n∈E b) : 0≤n ∧ n≤maxEnc k := by
  obtain ⟨x,rfl⟩ := hn
  exact ⟨by positivity,by exact_mod_cast code_le b x⟩
theorem E_zero {k : ℕ} (b : Mask k) : 0∈E b := by
  choose x hx using (fun i=>digit_zero (b i))
  refine ⟨x,?_⟩
  unfold code
  simp [hx,enc_zero]
theorem E_top {k : ℕ} (b : Mask k) : (maxEnc k:ℤ)∈E b := by
  choose x hx using (fun i=>digit_top (b i))
  refine ⟨x,?_⟩
  unfold code
  simp [hx,enc_top]
theorem E_top_minus_two {k : ℕ} (b : Mask (k+1)) : (maxEnc (k+1):ℤ)-2∈E b := by
  obtain ⟨x0,h0⟩ := digit_top_minus_two (b 0)
  choose x hx using (fun i : Fin k=>digit_top (b i.succ))
  refine ⟨Fin.cons x0 x,?_⟩
  simp [code,enc,maxEnc,h0,hx,enc_top]
  ring

theorem E_no_two {k : ℕ} (b : Mask (k+1)) : 2∉E b := by
  rintro ⟨x,hx⟩
  have he : code b x=2 := by exact_mod_cast hx
  rw [code,enc] at he
  have h0 := digit_le (b 0) (x 0)
  have h0' : digit (b 0) (x 0)=2 := by omega
  exact digit_no_two _ _ h0'

theorem E_mask_injective {k : ℕ} : Injective (E (k:=k)) := by
  intro b c h
  funext i
  by_contra hn
  have H (b c : Mask k) (i : Fin k) (hb : b i=false) (hc : c i=true) (he : E b=E c) : False := by
    obtain ⟨xi,hxi⟩ := digit_seven_false
    choose z hz using (fun j : Fin k=>digit_zero (b j))
    let x := Function.update z i xi
    have hx : (code b x:ℤ)∈E b := ⟨x,rfl⟩
    rw [he] at hx
    obtain ⟨y,hy⟩ := hx
    have hcode : code b x=code c y := by exact_mod_cast hy.symm
    have hd := enc_injective_bounded (f:=fun j=>digit (b j) (x j)) (g:=fun j=>digit (c j) (y j))
      (fun j=>(digit_le _ _).trans_lt (by decide)) (fun j=>(digit_le _ _).trans_lt (by decide)) hcode
    have hi := congrFun hd i
    simp [x,hb,hc,hxi] at hi
    exact digit_seven_true (y i) hi.symm
  cases hb : b i <;> cases hc : c i
  · exact hn (hb.trans hc.symm)
  · exact H b c i hb hc h
  · exact H c b i hc hb h.symm
  · exact hn (hb.trans hc.symm)
end
end Bacher
