import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.FieldTheory.Finiteness
import Mathlib.Tactic

namespace DB
open Finset Function Set
noncomputable section

abbrev Code := Fin 16
abbrev V := Fin 4 → ZMod 2

def decode (a:Code) : V := fun i=>((a.val.testBit i.val).toNat : ZMod 2)

def xorCode (a b:Code) : Code :=
  ⟨a.val ^^^ b.val, Nat.xor_lt_two_pow (n:=4) a.isLt b.isLt⟩

theorem decode_inj : Injective decode := by
  intro a b h
  have hc : ∀ i j:Code, decode i=decode j → i=j := by decide
  exact hc a b h

theorem decode_surj : Surjective decode := by
  exact ((Fintype.bijective_iff_injective_and_card decode).2 ⟨decode_inj,by
    norm_num [V,Code,Fintype.card_pi,ZMod.card]⟩).2

theorem decode_zero : decode 0=0 := by decide

theorem decode_xor (a b:Code) : decode (xorCode a b)=decode a+decode b := by
  have hc : ∀ a b:Code, decode (xorCode a b)=decode a+decode b := by decide
  exact hc a b

def coding : Code ≃ V := Equiv.ofBijective decode ⟨decode_inj,decode_surj⟩

abbrev Mask := Nat

def inMask (m:Mask) (a:Code) : Prop := m.testBit a.val=true

instance (m:Mask) (a:Code) : Decidable (inMask m a) := inferInstanceAs (Decidable (m.testBit a.val=true))

def subMask (m k:Mask) : Prop := ∀a:Code,inMask m a→inMask k a

instance (m k:Mask) : Decidable (subMask m k) := inferInstanceAs (Decidable (∀a:Code, inMask m a→inMask k a))

def validMask (m:Mask) : Prop :=
  inMask m 0 ∧ ∀a b:Code,inMask m a→inMask m b→inMask m (xorCode a b)

instance (m:Mask) : Decidable (validMask m) := inferInstanceAs (Decidable (inMask m 0 ∧ ∀a b:Code,inMask m a→inMask m b→inMask m (xorCode a b)))

def maskModule (m:Mask) (h:validMask m) : Submodule (ZMod 2) V where
  carrier:={v | inMask m (coding.symm v)}
  zero_mem':=by
    change inMask m (coding.symm 0)
    rw [←decode_zero]
    change inMask m (coding.symm (coding 0))
    rw [Equiv.symm_apply_apply]
    exact h.1
  add_mem':=by
    intro x y hx hy
    change inMask m (coding.symm x) at hx
    change inMask m (coding.symm y) at hy
    change inMask m (coding.symm (x+y))
    have he:coding.symm (x+y)=xorCode (coding.symm x) (coding.symm y):=by
      apply coding.injective
      rw [Equiv.apply_symm_apply]
      change x+y=decode (xorCode ..)
      rw [decode_xor]
      exact congrArg₂ (·+·) (coding.apply_symm_apply x).symm (coding.apply_symm_apply y).symm
    rw [he]
    exact h.2 _ _ hx hy
  smul_mem':=by
    intro c x hx
    have hc:c=0∨c=1:=by
      have hh:∀c:ZMod 2,c=0∨c=1:=by decide
      exact hh c
    rcases hc with rfl|rfl
    · rw [zero_smul]
      change inMask m (coding.symm 0)
      rw [←decode_zero]
      change inMask m (coding.symm (coding 0))
      rw [Equiv.symm_apply_apply]
      exact h.1
    · simpa only [one_smul] using hx

theorem mask_decode {m:Mask} (h:validMask m) (a:Code) :
    decode a∈maskModule m h ↔ inMask m a := by
  change inMask m (coding.symm (decode a)) ↔ inMask m a
  exact (by rw [show decode a=coding a from rfl,Equiv.symm_apply_apply])

theorem module_subset_iff {m k:Mask} (hm:validMask m) (hk:validMask k) :
    maskModule m hm≤maskModule k hk ↔ subMask m k := by
  constructor
  · intro h a ha
    exact (mask_decode hk a).1 (h ((mask_decode hm a).2 ha))
  · intro h v hv
    change inMask m (coding.symm v) at hv
    exact h _ hv

/-- Literal set of vectors in a mask, encoded as a finite list. -/
def maskCodes (m:Mask) : Finset Code := Finset.univ.filter (fun a=>inMask m a)

def bitCount (m:Mask) : ℕ := (maskCodes m).card

noncomputable instance maskModuleFintype (m:Mask) (h:validMask m) : Fintype (maskModule m h) := Fintype.ofFinite _

theorem card_maskModule (m:Mask) (h:validMask m) :
    Fintype.card (maskModule m h) = bitCount m := by
  let e:(maskModule m h) ≃ {a:Code // a∈maskCodes m} :=
    { toFun := fun v=>⟨coding.symm v.1,by
        have hv : inMask m (coding.symm v.1) := v.property
        simpa [maskCodes] using hv⟩
      invFun := fun a=>⟨coding a.1,(mask_decode h a.1).2 (by simpa [maskCodes] using a.property)⟩
      left_inv := fun v=>Subtype.ext (coding.apply_symm_apply _)
      right_inv := fun a=>Subtype.ext (coding.symm_apply_apply _) }
  rw [Fintype.card_congr e,Fintype.card_coe]
  rfl

theorem dim_maskModule (m:Mask) (h:validMask m) {d:ℕ} (hc:bitCount m=2^d) :
    Module.finrank (ZMod 2) (maskModule m h)=d := by
  have he:=Module.card_eq_pow_finrank (K:=ZMod 2) (V:=maskModule m h)
  rw [card_maskModule m h,hc,ZMod.card] at he
  exact (Nat.pow_right_injective (by norm_num : 1<(2:ℕ))) he.symm

end
end DB
