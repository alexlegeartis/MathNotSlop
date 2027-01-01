import Model
import Mathlib.Algebra.Group.Nat.Even
open Finset
namespace Graffiti247

/-- The two designated vertices in the first block construction. -/
def zeroV {n:ℕ} (hn:2≤n) : Fin n := ⟨0,by omega⟩
def oneV {n:ℕ} (hn:2≤n) : Fin n := ⟨1,by omega⟩
def twoV {n:ℕ} (hn:3≤n) : Fin n := ⟨2,by omega⟩

@[simp] lemma zeroV_val {n:ℕ} (hn:2≤n) : (zeroV hn).val=0 := rfl
@[simp] lemma oneV_val {n:ℕ} (hn:2≤n) : (oneV hn).val=1 := rfl
@[simp] lemma twoV_val {n:ℕ} (hn:3≤n) : (twoV hn).val=2 := rfl
lemma zero_ne_one {n:ℕ} (hn:2≤n) : zeroV hn≠oneV hn := by intro h; have := congrArg Fin.val h; simp at this
lemma two_ne_zero {n:ℕ} (hn:3≤n) : twoV hn≠zeroV (by omega:2≤n) := by intro h; have := congrArg Fin.val h; simp at this
lemma two_ne_one {n:ℕ} (hn:3≤n) : twoV hn≠oneV (by omega:2≤n) := by intro h; have := congrArg Fin.val h; simp at this

def firstMate {n:ℕ} (hn:2≤n) (x:Fin n) : Fin n :=
  if x=zeroV hn then oneV hn else if x=oneV hn then zeroV hn else x

def firstPort {n:ℕ} (hn:2≤n) (x:Fin n) : Option (Fin 1) :=
  if x=zeroV hn ∨ x=oneV hn then some 0 else none

lemma firstMate_inv {n:ℕ} (hn:2≤n) : Function.Involutive (firstMate hn) := by
  intro x
  by_cases h0:x=zeroV hn
  · subst x; simp [firstMate,(zero_ne_one hn).symm]
  · by_cases h1:x=oneV hn
    · subst x; simp [firstMate,(zero_ne_one hn).symm]
    · simp [firstMate,h0,h1]

def firstModel {n:ℕ} (hn:2≤n) : Model n 1 where
  mate:=firstMate hn
  port:=firstPort hn
  inv:=firstMate_inv hn
  designated:=by
    intro x; by_cases h0:x=zeroV hn
    · subst x; simp [firstMate,firstPort,zero_ne_one hn,(zero_ne_one hn).symm]
    · by_cases h1:x=oneV hn
      · subst x; simp [firstMate,firstPort,zero_ne_one hn,(zero_ne_one hn).symm]
      · simp [firstMate,firstPort,h0,h1]

@[simp] lemma first_mate_zero {n:ℕ} (hn:2≤n) : (firstModel hn).mate (zeroV hn)=oneV hn := by simp [firstModel,firstMate]
@[simp] lemma first_mate_one {n:ℕ} (hn:2≤n) : (firstModel hn).mate (oneV hn)=zeroV hn := by simp [firstModel,firstMate,(zero_ne_one hn).symm]
lemma first_mate_other {n:ℕ} (hn:2≤n) {x:Fin n} (h0:x≠zeroV hn) (h1:x≠oneV hn) : (firstModel hn).mate x=x := by simp [firstModel,firstMate,h0,h1]
@[simp] lemma first_port_zero {n:ℕ} (hn:2≤n) : (firstModel hn).port (zeroV hn)=some 0 := by simp [firstModel,firstPort]
@[simp] lemma first_port_one {n:ℕ} (hn:2≤n) : (firstModel hn).port (oneV hn)=some 0 := by simp [firstModel,firstPort]
lemma first_port_other {n:ℕ} (hn:2≤n) {x:Fin n} (h0:x≠zeroV hn) (h1:x≠oneV hn) : (firstModel hn).port x=none := by simp [firstModel,firstPort,h0,h1]
lemma first_fiber {n:ℕ} (hn:2≤n) (j:Fin 1) : (firstModel hn).portFiber j={zeroV hn,oneV hn} := by
  have hj:j=0:=Subsingleton.elim _ _
  subst j
  ext x
  by_cases h0:x=zeroV hn <;> by_cases h1:x=oneV hn <;> simp [Model.portFiber,firstModel,firstPort,h0,h1]
lemma first_fiber_card {n:ℕ} (hn:2≤n) (j:Fin 1) : ((firstModel hn).portFiber j).card=2 := by
  rw [first_fiber]
  simp [zero_ne_one hn]

/-- In the high-connectivity model the first `s` labels are designated and
paired by consecutive even/odd indices. -/
def highMate {n s:ℕ} (hsn:s≤n) (he:Even s) (x:Fin n) : Fin n :=
  if h:x.val<s then
    if hp:x.val%2=0 then ⟨x.val+1,by obtain ⟨m,hm⟩:=he; omega⟩
    else ⟨x.val-1,by omega⟩
  else x

def highPort {n s:ℕ} (x:Fin n) : Option (Fin s) :=
  if hx:x.val<s then some ⟨x.val,hx⟩ else none

lemma highMate_val {n s:ℕ} (hsn:s≤n) (he:Even s) (x:Fin n) :
  (highMate hsn he x).val=if x.val<s then (if x.val%2=0 then x.val+1 else x.val-1) else x.val := by
  unfold highMate
  split
  · split <;> simp_all
  · rfl

lemma highMate_inv {n s:ℕ} (hsn:s≤n) (he:Even s) : Function.Involutive (highMate hsn he) := by
  intro x; apply Fin.ext
  rw [highMate_val,highMate_val]
  obtain ⟨m,hm⟩:=he
  split_ifs <;> omega

lemma highMate_designated {n s:ℕ} (hsn:s≤n) (he:Even s) (x:Fin n) :
  highPort (s:=s) x≠none ↔ highMate hsn he x≠x := by
  by_cases hx:x.val<s
  · simp [highPort,hx]
    intro h
    have H:=congrArg Fin.val h
    rw [highMate_val,if_pos hx] at H
    split_ifs at H <;> omega
  · simp [highPort,highMate,hx]

def highModel {n s:ℕ} (hsn:s≤n) (he:Even s) : Model n s where
  mate:=highMate hsn he
  port:=highPort
  inv:=highMate_inv hsn he
  designated:=highMate_designated hsn he

def portLabel {n s:ℕ} (hsn:s≤n) (j:Fin s) : Fin n := ⟨j.val,j.isLt.trans_le hsn⟩
lemma portLabel_inj {n s:ℕ} (hsn:s≤n) : Function.Injective (portLabel hsn) := by
  intro i j h; apply Fin.ext; exact congrArg (fun x : Fin n=>x.val) h
@[simp] lemma high_portLabel {n s:ℕ} (hsn:s≤n) (he:Even s) (j:Fin s) : (highModel hsn he).port (portLabel hsn j)=some j := by
  simp [highModel,highPort,portLabel,j.isLt]
lemma high_port_none {n s:ℕ} (hsn:s≤n) (he:Even s) {x:Fin n} (hx:s≤x.val) : (highModel hsn he).port x=none := by
  simp [highModel,highPort,not_lt.mpr hx]
lemma high_fiber {n s:ℕ} (hsn:s≤n) (he:Even s) (j:Fin s) : (highModel hsn he).portFiber j={portLabel hsn j} := by
  ext x
  simp only [Model.portFiber,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
  change highPort x=some j ↔ x=portLabel hsn j
  unfold highPort
  split
  · rename_i h; constructor
    · intro he
      have H : (⟨x.val,h⟩:Fin s)=j:=Option.some.inj he
      exact Fin.ext (congrArg (fun z:Fin s=>z.val) H)
    · intro he; subst x; rfl
  · rename_i h; constructor
    · intro h'; contradiction
    · intro he; subst x; exact (h j.isLt).elim
lemma high_fiber_card {n s:ℕ} (hsn:s≤n) (he:Even s) (j:Fin s) : ((highModel hsn he).portFiber j).card=1 := by rw [high_fiber]; simp
end Graffiti247
