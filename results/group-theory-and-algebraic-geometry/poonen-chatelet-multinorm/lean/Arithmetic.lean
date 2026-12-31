import Places
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace Chatelet
universe u
variable {K:Type u} [Field K]

/-- Actual square and quadratic norm-form value, over any field. -/
def Square (d:K):Prop := ∃ s:K,s^2=d
def qnorm (d y z:K):K := y^2-d*z^2
def NormValue (d t:K):Prop := ∃ y z:K,qnorm d y z=t

lemma norm_one (d:K):NormValue d 1:=⟨1,0,by simp [qnorm]⟩
lemma norm_mul {d s t:K} (hs:NormValue d s) (ht:NormValue d t):NormValue d (s*t):=by
  obtain ⟨y,z,hy⟩:=hs
  obtain ⟨w,v,hw⟩:=ht
  refine ⟨y*w+d*z*v,y*v+z*w,?_⟩
  rw [←hy,←hw]
  simp [qnorm]; ring
lemma norm_inv {d t:K} (ht:NormValue d t) (ht0:t≠0):NormValue d t⁻¹:=by
  obtain ⟨y,z,hy⟩:=ht
  refine ⟨y/t,-z/t,?_⟩
  unfold qnorm at hy ⊢
  field_simp [ht0]
  linear_combination hy

lemma norm_map {L:Type*} [Field L] (f:K→+*L) {d t:K} (h:NormValue d t):
    NormValue (f d) (f t):=by
  obtain ⟨y,z,hy⟩:=h
  refine ⟨f y,f z,?_⟩
  have hh:=congrArg f hy
  simpa [qnorm] using hh

lemma norm_square [CharZero K] {d t:K} (hd:d≠0) (hs:Square d):NormValue d t:=by
  obtain ⟨s,hs⟩:=hs
  have hs0:s≠0:=by intro h; apply hd; simpa [h] using hs.symm
  refine ⟨(t+1)/2,(t-1)/(2*s),?_⟩
  unfold qnorm
  rw [←hs]
  field_simp [hs0]
  ring

lemma norm_zero_nonsquare {d y z:K} (hd:¬Square d) (h:qnorm d y z=0):
    y=0 ∧ z=0:=by
  by_cases hz:z=0
  · subst z
    have hy:y^2=0:=by simpa [qnorm] using h
    exact ⟨by simpa [pow_two] using mul_eq_zero.mp (show y*y=0 by simpa [pow_two] using hy),rfl⟩
  · exfalso
    apply hd
    refine ⟨y/z,?_⟩
    unfold qnorm at h
    field_simp [hz]
    linear_combination h

lemma square_of_pow_eq {d x:K} (h:x^2=d):Square d:=⟨x,h⟩

/-- Square-class independence: the three nonidentity combinations are
    all nonsquares; both scalars are nonzero. -/
def IndependentClasses (a b:K):Prop :=
  a≠0 ∧ b≠0 ∧ ¬Square a ∧ ¬Square b ∧ ¬Square (a*b)

def SplitAt (d:K) (v:Place K):Prop := Square (localMap v d)
def CyclicEverywhere (a b:K):Prop :=
  ∀ v:Place K,SplitAt a v ∨ SplitAt b v ∨ SplitAt (a*b) v

/-- The exact classical existence input is the C₂×C₂ case of
Frei–Loughran–Newton Proposition 5.5 (Shafarevich), expressed through
square classes of K, with all actual completions. -/
structure BiquadraticFacts (K:Type u) [Field K] [NumberField K] where
  cyclic : ∃ a b:K,IndependentClasses a b ∧ CyclicEverywhere a b
  /-- Chebotarev for each Frobenius in a biquadratic extension, expressed
      as both square splitting flags; the witness is a finite place. -/
  chebotarev : ∀ a b:K,IndependentClasses a b→∀ εa εb:Bool,∃ v:Place K,
    isFinite v ∧ (SplitAt a v ↔ εa=true) ∧ (SplitAt b v ↔ εb=true)

/-- Half-invariants (0 or 1/2), encoded additively by ZMod 2. The Finsupp
type expresses finite support over the entire set of actual places. -/
abbrev InvPattern (K:Type u) [Field K] := Place K →₀ ZMod 2
def totalInv : InvPattern K →+ ZMod 2 :=
  Finsupp.liftAddHom (fun _=>AddMonoidHom.id (ZMod 2))

lemma total_single (v:Place K) (r:ZMod 2):
    totalInv (Finsupp.single v r)=r:=by
  classical simp [totalInv]

/-- Established Hilbert-symbol theorems, not a new multinorm/surface
obstruction hypothesis. The zero criterion fixes the values of the
symbols via actual local quadratic norm equations. -/
structure HilbertFacts (K:Type u) [Field K] [NumberField K] where
  symbol : K→K→InvPattern K
  norm_iff_zero : ∀ a t:K,a≠0→t≠0→∀ v:Place K,
    symbol a t v=0 ↔ NormValue (localMap v a) (localMap v t)
  left_mul : ∀ a b t:K,a≠0→b≠0→t≠0→
    symbol (a*b) t=symbol a t+symbol b t
  right_mul : ∀ a s t:K,a≠0→s≠0→t≠0→
    symbol a (s*t)=symbol a s+symbol a t
  reciprocity : ∀ a t:K,a≠0→t≠0→totalInv (symbol a t)=0
  /-- The standard quadratic Hilbert-symbol prescription theorem: ABHN
  realizes a finite even pattern of half-invariants at finite places;
  if all nonzero entries are at places nonsplit in K(√a), restriction
  multiplies the corresponding invariant by two and vanishes at all
  places. ABHN injectivity and the cyclic-algebra description of the
  relative Brauer group then realize it as (a,c). This statement is
  general for every nonsquare a and every such finite pattern. -/
  prescribe : ∀ a:K,a≠0→¬Square a→∀ p:InvPattern K,totalInv p=0→
    (∀ v:Place K,p v≠0→isFinite v ∧ ¬SplitAt a v)→
    ∃ c:K,c≠0 ∧ symbol a c=p

section Obstruction
variable [NumberField K] (H:HilbertFacts K)

def phi (a b t:K):ZMod 2:= by
  classical exact totalInv ((H.symbol a t).filter (SplitAt b))

lemma phi_mul {a b s t:K} (ha:a≠0) (hs:s≠0) (ht:t≠0):
    phi H a b (s*t)=phi H a b s+phi H a b t:=by
  classical
  unfold phi
  rw [H.right_mul a s t ha hs ht]
  exact (totalInv.comp (Finsupp.filterAddHom (SplitAt b))).map_add _ _

lemma hilbert_norm {a t:K} (ha:a≠0) (ht:t≠0) (hn:NormValue a t):
    H.symbol a t=0:=by
  ext v
  rw [Finsupp.zero_apply,H.norm_iff_zero a t ha ht]
  exact norm_map (localMap v) hn

lemma hilbert_split {a t:K} {v:Place K} (ha:a≠0) (ht:t≠0) (hv:SplitAt a v):
    H.symbol a t v=0:=
  (H.norm_iff_zero a t ha ht v).mpr
    (norm_square ((map_ne_zero (localMap v)).2 ha) hv)

lemma phi_norm_a {a b t:K} (ha:a≠0) (ht:t≠0) (hn:NormValue a t):
    phi H a b t=0:=by
  classical
  unfold phi
  rw [hilbert_norm H ha ht hn]
  have hf:(0:InvPattern K).filter (SplitAt b)=0:=by
    ext v; simp [Finsupp.filter_apply]
  rw [hf,map_zero]

lemma phi_norm_ab {a b t:K} (ha:a≠0) (hb:b≠0) (ht:t≠0) (hn:NormValue (a*b) t):
    phi H a b t=0:=by
  classical
  have hz:=hilbert_norm H (mul_ne_zero ha hb) ht hn
  have he:H.symbol a t+H.symbol b t=0:=(H.left_mul a b t ha hb ht).symm.trans hz
  have hfilter:(H.symbol a t).filter (SplitAt b)=0:=by
    ext v
    by_cases hv:SplitAt b v
    · rw [Finsupp.filter_apply_pos _ _ hv,Finsupp.zero_apply]
      have hh:=congrArg (fun f:InvPattern K=>f v) he
      change H.symbol a t v+H.symbol b t v=0 at hh
      simpa [hilbert_split H hb ht hv] using hh
    · rw [Finsupp.filter_apply_neg _ _ hv,Finsupp.zero_apply]
  simp [phi,hfilter]

lemma phi_norm_b {a b t:K} (ha:a≠0) (hb:b≠0) (ht:t≠0)
    (hc:CyclicEverywhere a b) (hn:NormValue b t):phi H a b t=0:=by
  classical
  have hbn:=hilbert_norm H hb ht hn
  have he:H.symbol (a*b) t=H.symbol a t:=by rw [H.left_mul a b t ha hb ht,hbn,add_zero]
  have hfilter:(H.symbol a t).filter (fun v=>¬SplitAt b v)=0:=by
    ext v
    by_cases hv:SplitAt b v
    · simp [Finsupp.filter_apply,hv]
    · simp only [Finsupp.filter_apply,hv,not_false_eq_true,if_true,Finsupp.zero_apply]
      rcases hc v with ha'|hb'|hab'
      · exact hilbert_split H ha ht ha'
      · exact False.elim (hv hb')
      · rw [←he]
        exact hilbert_split H (mul_ne_zero ha hb) ht hab'
  have hf:=Finsupp.filter_add_filter_not (H.symbol a t) (SplitAt b)
  rw [hfilter,add_zero] at hf
  simp [phi,hf,H.reciprocity a t ha ht]

/-- Every product of the three nonzero norm values has phi=0. -/
theorem phi_three_norms {a b r s t:K} (ha:a≠0) (hb:b≠0)
    (hc:CyclicEverywhere a b) (hr:r≠0) (hs:s≠0) (ht:t≠0)
    (nr:NormValue a r) (ns:NormValue b s) (nt:NormValue (a*b) t):
    phi H a b (r*s*t)=0:=by
  rw [phi_mul H ha (mul_ne_zero hr hs) ht,phi_mul H ha hr hs,
    phi_norm_a H ha hr nr,phi_norm_b H ha hb hs hc ns,phi_norm_ab H ha hb ht nt]
  simp

/-- Pick two appropriately split finite places, realize a two-entry
    invariant pattern by ABHN, and obtain phi(c)=1. -/
theorem obstruction (B:BiquadraticFacts K) {a b:K} (hi:IndependentClasses a b):
    ∃ c:K,c≠0 ∧ phi H a b c=1:=by
  classical
  obtain ⟨v₁,hf₁,ha₁,hb₁⟩:=B.chebotarev a b hi false true
  obtain ⟨v₂,hf₂,ha₂,hb₂⟩:=B.chebotarev a b hi false false
  have ha₁':¬SplitAt a v₁:=by simpa using ha₁
  have hb₁':SplitAt b v₁:=hb₁.mpr rfl
  have ha₂':¬SplitAt a v₂:=by simpa using ha₂
  have hb₂':¬SplitAt b v₂:=by simpa using hb₂
  have hv:v₁≠v₂:=by intro he; exact hb₂' (he ▸ hb₁')
  let p:InvPattern K:=Finsupp.single v₁ 1+Finsupp.single v₂ 1
  have hp:totalInv p=0:=by
    simp only [p,map_add,total_single]
    decide
  have hs:∀ v:Place K,p v≠0→isFinite v ∧ ¬SplitAt a v:=by
    intro v h
    by_cases h₁:v=v₁
    · subst v; exact ⟨hf₁,ha₁'⟩
    by_cases h₂:v=v₂
    · subst v; exact ⟨hf₂,ha₂'⟩
    exfalso
    apply h
    simp [p,Finsupp.single_apply,h₁,h₂,Ne.symm h₁,Ne.symm h₂]
  obtain ⟨c,hc,hp'⟩:=H.prescribe a hi.1 hi.2.2.1 p hp hs
  refine ⟨c,hc,?_⟩
  unfold phi
  rw [hp']
  have hf:p.filter (SplitAt b)=Finsupp.single v₁ 1:=by
    ext v
    by_cases h₁:v=v₁
    · subst v
      simp [p,Finsupp.filter_apply,hb₁',Finsupp.single_apply,hv,hv.symm]
    by_cases h₂:v=v₂
    · subst v
      simp [p,Finsupp.filter_apply,hb₂',Finsupp.single_apply,hv,hv.symm]
    simp [p,Finsupp.filter_apply,Finsupp.single_apply,h₁,h₂,Ne.symm h₁,Ne.symm h₂]
  rw [hf,total_single]

#print axioms phi_three_norms
#print axioms obstruction
end Obstruction
end Chatelet
