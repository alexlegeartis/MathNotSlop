import Regular
import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic.Group

namespace Miller
universe u
variable {G I L : Type u} [Group G]

/-- The extra identity is a separate constructor even when the underlying
Rees semigroup happens to possess an identity. -/
inductive Rees (G I L : Type u) (P : L→I→Option G)
  | unit : Rees G I L P
  | zero : Rees G I L P
  | elem : I→G→L→Rees G I L P

variable (P : L→I→Option G)
abbrev R := Rees G I L P

def rMul : R P→R P→R P
  | .unit,b => b
  | a,.unit => a
  | .zero,_ => .zero
  | _,.zero => .zero
  | .elem i g l,.elem j h m =>
    match P l j with
    | none => .zero
    | some p => .elem i (g*p*h) m

theorem rMul_assoc (a b c : R P) :
    rMul P (rMul P a b) c = rMul P a (rMul P b c) := by
  cases a <;> cases b <;> cases c <;> simp [rMul]
  case elem.elem.elem i g l j h m k v q =>
    cases h1 : P l j <;> cases h2 : P m k <;> simp [h1,h2,mul_assoc]
  case zero.elem.elem i g l j h m => cases hp : P l j <;> simp
  case elem.elem.unit i g l j h m => cases hp : P l j <;> simp
  case elem.elem.zero i g l j h m => cases hp : P l j <;> simp

instance : Monoid (R P) where
  mul := rMul P
  one := Rees.unit
  mul_assoc := rMul_assoc P
  one_mul := by intro x; rfl
  mul_one := by intro x; cases x <;> rfl

@[simp] theorem unit_eq_one : (Rees.unit : R P)=1 := rfl
@[simp] theorem zero_mul_rees (a : R P) : Rees.zero*a=Rees.zero := by cases a <;> rfl
@[simp] theorem mul_zero_rees (a : R P) : a*Rees.zero=Rees.zero := by cases a <;> rfl
@[simp] theorem elem_ne_one (i : I) (g : G) (l : L) : (Rees.elem i g l : R P)≠1 := by
  intro h; cases h
@[simp] theorem zero_ne_one : (Rees.zero : R P)≠1 := by intro h; cases h
omit [Group G] in
@[simp] theorem elem_ne_zero (i : I) (g : G) (l : L) : (Rees.elem i g l : R P)≠Rees.zero := by
  intro h; cases h

theorem elem_mul_some (i j : I) (g h p : G) (l m : L) (hp : P l j=some p) :
    (Rees.elem i g l : R P)*Rees.elem j h m=Rees.elem i (g*p*h) m := by
  change rMul P _ _ = _
  simp [rMul,hp]

theorem elem_mul_none (i j : I) (g h : G) (l m : L) (hp : P l j=none) :
    (Rees.elem i g l : R P)*Rees.elem j h m=Rees.zero := by
  change rMul P _ _ = _
  simp [rMul,hp]

def RowRegular : Prop := ∀ l : L,∃ i : I,∃ g : G,P l i=some g
def ColRegular : Prop := ∀ i : I,∃ l : L,∃ g : G,P l i=some g

theorem rees_no_top (a b : R P) (ha : a≠1) : a*b≠1 := by
  cases a with
  | unit => exact False.elim (ha rfl)
  | zero => simp
  | elem i g l =>
    cases b with
    | unit => change (Rees.elem i g l : R P)*1≠1; simp
    | zero => simp
    | elem j h m =>
      cases hp : P l j with
      | none => rw [elem_mul_none P i j g h l m hp]; exact zero_ne_one P
      | some p => rw [elem_mul_some P i j g h p l m hp]; exact elem_ne_one P _ _ _

theorem rees_regular (hr : RowRegular P) (hc : ColRegular P) (a : R P) :
    ∃ b : R P,a*b*a=a := by
  cases a with
  | unit => exact ⟨1,by change (1:R P)*1*1=1; simp⟩
  | zero => exact ⟨1,by simp⟩
  | elem i g l =>
    obtain ⟨j,p,hp⟩ := hr l
    obtain ⟨m,q,hq⟩ := hc i
    refine ⟨Rees.elem j (p⁻¹*g⁻¹*q⁻¹) m,?_⟩
    rw [elem_mul_some P i j _ _ p l m hp,elem_mul_some P i i _ _ q m l hq]
    congr 1; group

theorem rees_reverseR (hr : RowRegular P) (a b : R P)
    (ha : a≠1) (hab : a*b≠Rees.zero) : ∃ c : R P,(a*b)*c=a := by
  cases a with
  | unit => exact False.elim (ha rfl)
  | zero => exact False.elim (hab (zero_mul_rees P b))
  | elem i g l =>
    cases b with
    | unit => exact ⟨1,by change (Rees.elem i g l : R P)*1*1=_; simp⟩
    | zero => exact False.elim (hab (mul_zero_rees P _))
    | elem j h m =>
      cases hp : P l j with
      | none => exact False.elim (hab (elem_mul_none P i j g h l m hp))
      | some p =>
        obtain ⟨k,q,hq⟩ := hr m
        refine ⟨Rees.elem k (q⁻¹*h⁻¹*p⁻¹) l,?_⟩
        rw [elem_mul_some P i j _ _ p l m hp,elem_mul_some P i k _ _ q m l hq]
        congr 1; group

theorem rees_reverseL (hc : ColRegular P) (a b : R P)
    (ha : a≠1) (hab : b*a≠Rees.zero) : ∃ c : R P,c*(b*a)=a := by
  cases a with
  | unit => exact False.elim (ha rfl)
  | zero => exact False.elim (hab (mul_zero_rees P b))
  | elem i g l =>
    cases b with
    | unit => exact ⟨1,by change 1*(1*(Rees.elem i g l : R P))=_; simp⟩
    | zero => exact False.elim (hab (zero_mul_rees P _))
    | elem j h m =>
      cases hp : P m i with
      | none => exact False.elim (hab (elem_mul_none P j i h g m l hp))
      | some p =>
        obtain ⟨qidx,q,hq⟩ := hc j
        refine ⟨Rees.elem i (p⁻¹*h⁻¹*q⁻¹) qidx,?_⟩
        rw [elem_mul_some P j i _ _ p m l hp,elem_mul_some P i j _ _ q qidx l hq]
        congr 1; group

def reesBiRow (hr : RowRegular P) (hc : ColRegular P) : BiRow (R P) where
  zero := Rees.zero
  zero_mul := zero_mul_rees P
  mul_zero := mul_zero_rees P
  newTop := True
  no_top := fun _ => rees_no_top P
  regular := rees_regular P hr hc
  reverseR := fun a b ha hab=>rees_reverseR P hr a b (fun H=>ha ⟨trivial,H⟩) hab
  reverseL := fun a b ha hab=>rees_reverseL P hc a b (fun H=>ha ⟨trivial,H⟩) hab

end Miller
