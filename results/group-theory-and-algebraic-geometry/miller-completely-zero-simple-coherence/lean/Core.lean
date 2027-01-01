import Rees

namespace Miller
universe u
variable {G I L : Type u} [Group G] {P : L→I→Option G}

/-- A genuine identity of the zero-matrix semigroup before adjoining
a new one. This is data, not a premise that the core is coherent. -/
structure CoreId (P : L→I→Option G) [Group G] where
  e : R P
  ene : e≠1
  left : ∀ a : R P,a≠1 → e*a=a
  right : ∀ a : R P,a≠1 → a*e=a

/-- The non-adjoined part, with its already existing identity. -/
structure Core (D : CoreId P) where
  val : R P
  ne_unit : val≠1

variable (D : CoreId P)

@[ext] theorem core_ext {a b : Core D} (h : a.val=b.val) : a=b := by
  cases a; cases b; simp_all

instance : Monoid (Core D) where
  mul a b := ⟨a.val*b.val,rees_no_top P a.val b.val a.ne_unit⟩
  one := ⟨D.e,D.ene⟩
  mul_assoc := by intro a b c; apply core_ext; exact mul_assoc _ _ _
  one_mul := by intro a; apply core_ext; exact D.left a.val a.ne_unit
  mul_one := by intro a; apply core_ext; exact D.right a.val a.ne_unit

def coreZero : Core D := ⟨Rees.zero,zero_ne_one P⟩

@[simp] theorem core_val_mul (a b : Core D) : (a*b).val=a.val*b.val := rfl
@[simp] theorem core_val_one : (1:Core D).val=D.e := rfl

/-- Collapse the new identity to the old one; otherwise keep the element. -/
noncomputable def collapse (a : R P) : Core D := by
  classical
  exact if h : a=1 then 1 else ⟨a,h⟩

@[simp] theorem collapse_one : collapse D 1=1 := by
  classical
  simp [collapse]
theorem collapse_nonunit (a : R P) (ha : a≠1) :
    collapse D a=⟨a,ha⟩ := by
  classical
  simp [collapse,ha]
@[simp] theorem collapse_val (a : Core D) : collapse D a.val=a := by
  rw [collapse_nonunit D _ a.ne_unit]

theorem collapse_mul (a b : R P) : collapse D (a*b)=collapse D a*collapse D b := by
  classical
  by_cases ha : a=1
  · simp [ha]
  · by_cases hb : b=1
    · simp [hb]
    · rw [collapse_nonunit D _ (rees_no_top P a b ha),collapse_nonunit D _ ha,
        collapse_nonunit D _ hb]
      rfl

@[simp] theorem collapse_zero : collapse D Rees.zero=coreZero D := by
  exact collapse_nonunit D _ (zero_ne_one P)

def coreBiRow (hr : RowRegular P) (hc : ColRegular P) : BiRow (Core D) where
  zero := coreZero D
  zero_mul := by intro a; apply core_ext; exact zero_mul_rees P _
  mul_zero := by intro a; apply core_ext; exact mul_zero_rees P _
  newTop := False
  no_top := by intro h; exact False.elim h
  regular := by
    intro a
    obtain ⟨b,hb⟩ := rees_regular P hr hc a.val
    refine ⟨collapse D b,?_⟩
    have H := congrArg (collapse D) hb
    simpa only [collapse_mul,collapse_val] using H
  reverseR := by
    intro a b _ hab
    have hne : a.val*b.val≠Rees.zero := fun H=>hab (core_ext D H)
    obtain ⟨c,hc'⟩ := rees_reverseR P hr a.val b.val a.ne_unit hne
    refine ⟨collapse D c,?_⟩
    have H := congrArg (collapse D) hc'
    simpa only [collapse_mul,collapse_val] using H
  reverseL := by
    intro a b _ hab
    have hne : b.val*a.val≠Rees.zero := fun H=>hab (core_ext D H)
    obtain ⟨c,hc'⟩ := rees_reverseL P hc a.val b.val a.ne_unit hne
    refine ⟨collapse D c,?_⟩
    have H := congrArg (collapse D) hc'
    simpa only [collapse_mul,collapse_val] using H

/-- If the indices are singletons and the only sandwich entry is nonzero,
the existing identity is the expected (i,p^{-1},l). -/
def singletonCoreId (i : I) (l : L) (p : G) (hp : P l i=some p)
    [Subsingleton I] [Subsingleton L] : CoreId P where
  e := Rees.elem i p⁻¹ l
  ene := elem_ne_one P _ _ _
  left := by
    intro a ha
    cases a with
    | unit => exact False.elim (ha rfl)
    | zero => simp
    | elem j h m =>
      have hji : j=i := Subsingleton.elim _ _
      subst j
      rw [elem_mul_some P i i _ _ p l m hp]
      congr 1; group
  right := by
    intro a ha
    cases a with
    | unit => exact False.elim (ha rfl)
    | zero => simp
    | elem j h m =>
      have hml : m=l := Subsingleton.elim _ _
      subst m
      rw [elem_mul_some P j i _ _ p l l hp]
      congr 1; group

include D in
/-- If a Rees 0-semigroup has an identity, its nonzero first and last
coordinates must be unique. This is the precise optional-S^1 case. -/
theorem identity_singletons [Nonempty I] [Nonempty L] :
    Subsingleton I ∧ Subsingleton L := by
  cases h : D.e with
  | unit => exact False.elim (D.ene h)
  | zero =>
    obtain ⟨i⟩ := ‹Nonempty I›
    obtain ⟨l⟩ := ‹Nonempty L›
    have H := D.left (.elem i 1 l) (elem_ne_one P _ _ _)
    rw [h,zero_mul_rees] at H
    cases H
  | elem i g l =>
    constructor
    · constructor
      intro j k
      have Hj := D.left (.elem j 1 l) (elem_ne_one P _ _ _)
      have Hk := D.left (.elem k 1 l) (elem_ne_one P _ _ _)
      rw [h] at Hj Hk
      cases hp : P l j with
      | none => rw [elem_mul_none P i j g 1 l l hp] at Hj; cases Hj
      | some p =>
        rw [elem_mul_some P i j g 1 p l l hp] at Hj
        cases hk : P l k with
        | none => rw [elem_mul_none P i k g 1 l l hk] at Hk; cases Hk
        | some q =>
          rw [elem_mul_some P i k g 1 q l l hk] at Hk
          have H1 : i=j := (Rees.elem.inj Hj).1
          have H2 : i=k := (Rees.elem.inj Hk).1
          exact H1.symm.trans H2
    · constructor
      intro m q
      have Hm := D.right (.elem i 1 m) (elem_ne_one P _ _ _)
      have Hq := D.right (.elem i 1 q) (elem_ne_one P _ _ _)
      rw [h] at Hm Hq
      cases hp : P m i with
      | none => rw [elem_mul_none P i i 1 g m l hp] at Hm; cases Hm
      | some p =>
        rw [elem_mul_some P i i 1 g p m l hp] at Hm
        cases hq : P q i with
        | none => rw [elem_mul_none P i i 1 g q l hq] at Hq; cases Hq
        | some r =>
          rw [elem_mul_some P i i 1 g r q l hq] at Hq
          have H1 : l=m := (Rees.elem.inj Hm).2.2
          have H2 : l=q := (Rees.elem.inj Hq).2.2
          exact H1.symm.trans H2

end Miller
