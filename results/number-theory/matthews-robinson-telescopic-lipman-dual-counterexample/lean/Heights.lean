import Base
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.SetTheory.Cardinal.Finite

namespace MR
open Set
open scoped BigOperators
noncomputable section

abbrev R := Fin 77
abbrev Height := R→ℕ

def res (n:ℕ) : R := ⟨n%77,Nat.mod_lt _ (by decide)⟩

def Repr (T:AddSubmonoid ℕ) (h:Height) : Prop :=
  ∀ n:ℕ,n∈T ↔ h (res n)≤n/77

def posHeight (h:Height) (s:R) : ℕ := if s=0 then 1 else h s

def demand (h:Height) (r s:R) : ℕ :=
  h (res (r.val+s.val)) - (posHeight h s+(r.val+s.val)/77)

/-- Actual dual height: each positive residue generator of T gives one
    necessary and sufficient inequality. -/
def step (h:Height) (r:R) : ℕ := Finset.univ.sup (demand h r)

lemma res_val (n:ℕ) : (res n).val=n%77:=rfl

lemma res_zero : res 0=0:=rfl

lemma res_add (a b:ℕ) : res (a+b)=res ((res a).val+(res b).val) := by
  apply Fin.ext
  change (a+b)%77=((a%77)+(b%77))%77
  exact Nat.add_mod a b 77

lemma div_add (a b:ℕ) : (a+b)/77=a/77+b/77+((res a).val+(res b).val)/77 := by
  change (a+b)/77=a/77+b/77+(a%77+b%77)/77
  omega

lemma res_coord (r:R) (q:ℕ) : res (r.val+77*q)=r := by
  apply Fin.ext
  change (r.val+77*q)%77=r.val
  have H:=r.isLt
  omega

lemma div_coord (r:R) (q:ℕ) : (r.val+77*q)/77=q := by
  have H:=r.isLt
  omega

lemma zero_height {T:AddSubmonoid ℕ} {h:Height} (H:Repr T h) : h 0=0 := by
  have E: h (res 0)≤0/77:=(H 0).mp T.zero_mem
  simp [res_zero] at E
  exact E

lemma posHeight_ge {T:AddSubmonoid ℕ} {h:Height} (H:Repr T h)
    {t:ℕ} (ht:t∈T) (hp:0<t) : posHeight h (res t)≤t/77 := by
  unfold posHeight
  split
  · have E: t%77=0:=by
      have A:=congrArg Fin.val ‹res t=0›
      exact A
    omega
  · exact (H t).mp ht

lemma pos_sample {T:AddSubmonoid ℕ} {h:Height} (H:Repr T h) (s:R) :
    s.val+77*posHeight h s∈T ∧ 0<s.val+77*posHeight h s := by
  constructor
  · rw [H,res_coord,div_coord]
    unfold posHeight
    split
    · have E:=zero_height H
      simp_all
    · exact le_rfl
  · unfold posHeight
    split
    · omega
    · have Hs:s.val≠0:=by
        intro Z
        apply ‹s≠0›
        exact Fin.ext Z
      omega

lemma step_le_iff (h:Height) (r:R) (q:ℕ) :
    step h r≤q ↔ ∀ s:R,demand h r s≤q := by
  simp [step,Finset.sup_le_iff]

lemma repr_dual {T:AddSubmonoid ℕ} {h:Height} (H:Repr T h) :
    Repr (dual T) (step h) := by
  intro n
  change (∀ t:ℕ,t∈T→0<t→n+t∈T) ↔ step h (res n)≤n/77
  rw [step_le_iff]
  constructor
  · intro hn s
    let t := s.val+77*posHeight h s
    have ht:=pos_sample H s
    have Hnt: h (res (n+t))≤(n+t)/77:=(H (n+t)).mp (hn t ht.1 ht.2)
    rw [res_add,div_add,show res t=s from res_coord s _,show t/77=posHeight h s from div_coord s _] at Hnt
    unfold demand
    omega
  · intro hn t ht hp
    have E:=hn (res t)
    have Ht:=posHeight_ge H ht hp
    rw [H,res_add,div_add]
    unfold demand at E
    omega

lemma repr_B_step {T:AddSubmonoid ℕ} {h h':Height} (H:Repr T h)
    (E:∀ r,step h r=h' r) : Repr (dual T) h' := by
  intro n
  rw [repr_dual H n,E]

/-- Every gap belongs to its unique residue r and has quotient below h(r).
    Thus the exact number of gaps is the sum of the heights. -/
def gapCount (T:AddSubmonoid ℕ) : ℕ := Nat.card {n:ℕ // n∉T}

def gapEquiv {T:AddSubmonoid ℕ} {h:Height} (H:Repr T h) :
    {n:ℕ // n∉T} ≃ Σ r:R,Fin (h r) where
  toFun n:=⟨res n.val,⟨n.val/77,Nat.lt_of_not_ge (fun he=>n.property ((H _).mpr he))⟩⟩
  invFun x:=⟨x.1.val+77*x.2.val,by
    rw [H,res_coord,div_coord]
    exact Nat.not_le_of_lt x.2.isLt⟩
  left_inv n:=by
    apply Subtype.ext
    change n.val%77+77*(n.val/77)=n.val
    exact Nat.mod_add_div n.val 77
  right_inv x:=by
    obtain ⟨r,q⟩:=x
    apply Sigma.ext
    · exact res_coord _ _
    · apply (Fin.heq_ext_iff (congrArg h (res_coord r q.val))).mpr
      exact div_coord _ _

lemma gapCount_height {T:AddSubmonoid ℕ} {h:Height} (H:Repr T h) :
    gapCount T=∑ r:R,h r:=by
  unfold gapCount
  rw [Nat.card_congr (gapEquiv H),Nat.card_eq_fintype_card,Fintype.card_sigma]
  simp

end
end MR

