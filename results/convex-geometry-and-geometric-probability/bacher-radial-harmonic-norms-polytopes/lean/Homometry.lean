import Digits
open scoped BigOperators
open Set Function
namespace Bacher
noncomputable section

def swapDigit (b c : Bool) (x y : DIndex) : DIndex×DIndex :=
  if b=c then (x,y) else ((x.1,y.2),(y.1,x.2))
theorem swapDigit_diff : ∀ b c x y,
    (digit b x:ℤ)-(digit b y:ℤ)=
      (digit c (swapDigit b c x y).1:ℤ)-(digit c (swapDigit b c x y).2:ℤ) := by decide

def pairSwap {k : ℕ} (b c : Mask k) (p : Word k×Word k) : Word k×Word k :=
  (fun i=>(swapDigit (b i) (c i) (p.1 i) (p.2 i)).1,
   fun i=>(swapDigit (b i) (c i) (p.1 i) (p.2 i)).2)

theorem pairSwap_involutive {k : ℕ} (b c : Mask k) : Involutive (pairSwap b c) := by
  intro p
  apply Prod.ext
  · funext i; by_cases h : b i=c i <;> simp [pairSwap,swapDigit,h]
  · funext i; by_cases h : b i=c i <;> simp [pairSwap,swapDigit,h]

def pairWordEquiv {k : ℕ} (b c : Mask k) : (Word k×Word k)≃(Word k×Word k) :=
  ⟨pairSwap b c,pairSwap b c,pairSwap_involutive b c,pairSwap_involutive b c⟩

theorem pairSwap_code_diff {k : ℕ} (b c : Mask k) (p : Word k×Word k) :
    (code b p.1:ℤ)-(code b p.2:ℤ)=
      (code c (pairSwap b c p).1:ℤ)-(code c (pairSwap b c p).2:ℤ) := enc_diff (fun i=>swapDigit_diff _ _ _ _)

/-- The extra copy at half a period ensures central symmetry. -/
abbrev FullWord (k : ℕ) := Word k×Fin 2
def N0 (k : ℕ) : ℕ := 2*maxEnc k+1
def N (k : ℕ) : ℕ := 2*N0 k
def fcode {k : ℕ} (b : Mask k) (x : FullWord k) : ℕ := code b x.1+N0 k*x.2.val
def F {k : ℕ} (b : Mask k) : Set ℤ := {n|∃x : FullWord k,(fcode b x:ℤ)=n}
theorem fcode_lt {k : ℕ} (b : Mask k) (x : FullWord k) : fcode b x<N k := by
  have h := code_le b x.1
  obtain ⟨x,i⟩ := x
  fin_cases i <;> simp [fcode,N,N0] at * <;> omega

theorem fcode_injective {k : ℕ} (b : Mask k) : Injective (fcode b) := by
  rintro ⟨x,i⟩ ⟨y,j⟩ he
  have hx := code_le b x
  have hy := code_le b y
  fin_cases i <;> fin_cases j <;> simp [fcode,N0] at he ⊢
  · exact code_injective b he
  · omega
  · omega
  · apply code_injective b; omega

theorem F_bound {k : ℕ} (b : Mask k) {n : ℤ} (hn : n∈F b) : 0≤n ∧ n<N k := by
  obtain ⟨x,rfl⟩ := hn
  exact ⟨by positivity,by exact_mod_cast fcode_lt b x⟩

theorem E_subset_F {k : ℕ} (b : Mask k) : E b⊆F b := by
  intro n hn
  obtain ⟨x,rfl⟩ := hn
  exact ⟨(x,0),by simp [fcode]⟩

theorem F_mod_E {k : ℕ} (b : Mask k) {n : ℤ} (hn : n∈F b) : n%(N0 k:ℤ)∈E b := by
  obtain ⟨⟨x,i⟩,rfl⟩ := hn
  have h : (code b x:ℤ)<N0 k := by exact_mod_cast (show code b x<N0 k from by unfold N0; have H:=code_le b x; omega)
  refine ⟨x,?_⟩
  simp only [fcode,Nat.cast_add,Nat.cast_mul]
  rw [Int.add_mul_emod_self_left,Int.emod_eq_of_lt (by positivity) h]

theorem F_antipodal {k : ℕ} (b : Mask k) {n : ℤ} (hn : n∈F b) : (n+(N0 k:ℤ))%(N k:ℤ)∈F b := by
  obtain ⟨⟨x,i⟩,rfl⟩ := hn
  have hc : (code b x:ℤ)<N0 k := by exact_mod_cast (show code b x<N0 k from by unfold N0; have H:=code_le b x; omega)
  have hN0 : (0:ℤ)<N0 k := by simp [N0]; omega
  fin_cases i
  · refine ⟨(x,1),?_⟩
    simp [fcode,N,Int.emod_eq_of_lt (by omega : 0≤(code b x:ℤ)+(N0 k:ℤ)) (by omega : (code b x:ℤ)+(N0 k:ℤ)<2*(N0 k:ℤ))]
  · refine ⟨(x,0),?_⟩
    simp only [fcode,Fin.val_zero,mul_zero,add_zero,Fin.val_one,mul_one,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,N]
    rw [show (code b x:ℤ)+(N0 k:ℤ)+(N0 k:ℤ)=(code b x:ℤ)+(2*(N0 k:ℤ))*1 by ring,Int.add_mul_emod_self_left]
    rw [Int.emod_eq_of_lt (by positivity)]
    omega

def fullPairSwap {k : ℕ} (b c : Mask k) (p : FullWord k×FullWord k) : FullWord k×FullWord k :=
  (((pairSwap b c (p.1.1,p.2.1)).1,p.1.2),((pairSwap b c (p.1.1,p.2.1)).2,p.2.2))
theorem fullPairSwap_involutive {k : ℕ} (b c : Mask k) : Involutive (fullPairSwap b c) := by
  intro p
  rcases p with ⟨⟨x,i⟩,⟨y,j⟩⟩
  have H := pairSwap_involutive b c (x,y)
  simp only [fullPairSwap]
  change (((pairSwap b c (pairSwap b c (x,y))).1,i),((pairSwap b c (pairSwap b c (x,y))).2,j))=_
  rw [H]

def fullPairEquiv {k : ℕ} (b c : Mask k) : (FullWord k×FullWord k)≃(FullWord k×FullWord k) :=
  ⟨fullPairSwap b c,fullPairSwap b c,fullPairSwap_involutive b c,fullPairSwap_involutive b c⟩

/-- Exact, integer (not just modular) ordered pair differences are
preserved by a bijection of index pairs. This is the two-deck version of
the note's product-polynomial modulus identity. -/
theorem fullPair_diff {k : ℕ} (b c : Mask k) (p : FullWord k×FullWord k) :
    (fcode b p.1:ℤ)-(fcode b p.2:ℤ)=
      (fcode c (fullPairEquiv b c p).1:ℤ)-(fcode c (fullPairEquiv b c p).2:ℤ) := by
  have H := pairSwap_code_diff b c (p.1.1,p.2.1)
  change (fcode b p.1:ℤ)-(fcode b p.2:ℤ)=(fcode c (fullPairSwap b c p).1:ℤ)-(fcode c (fullPairSwap b c p).2:ℤ)
  simp only [fullPairSwap,fcode,Nat.cast_add,Nat.cast_mul]
  change (code b p.1.1:ℤ)+(N0 k:ℤ)*p.1.2.val-((code b p.2.1:ℤ)+(N0 k:ℤ)*p.2.2.val)=_
  simp only [Prod.fst,Prod.snd] at H
  linarith
end
end Bacher
