import Symbols
open Set Filter Complex
open scoped ComplexConjugate
noncomputable section
namespace Stroethoff
structure Sites where
  a : ℂ
  b : ℂ
  c : ℂ
  ua : ‖a‖=1
  ub : ‖b‖=1
  uc : ‖c‖=1
  ab : a≠b
  ac : a≠c
  bc : b≠c
namespace Sites
def ha (s:Sites) : HInf := HAtom s.a s.ua
def hb (s:Sites) : HInf := HAtom s.b s.ub
def hc (s:Sites) : HInf := HAtom s.c s.uc
def F (s:Sites) : Symbol := fSym s.ha s.hb s.hc
def G (s:Sites) : Symbol := gSym s.ha s.hb s.hc
end Sites
def localH (P:HoffmanInput) (m:M) (A:HInf) := pull P.L m (fun n=>n A)
lemma localH_analytic (P:HoffmanInput) (m:M) (A:HInf) : IsAnalytic (localH P m A) := P.analytic m A
lemma off_char (C:CoronaInput) {ζ ξ:ℂ} (hζ:‖ζ‖=1) (hne:ζ≠ξ) {m:M} (h:m Z=ξ) :
    m (HAtom ζ hζ)=atom ζ ξ := by
  have hc : ContinuousAt (atom ζ) (m Z) := by rw [h]; exact atom_cont (sub_ne_zero.mpr hne)
  simpa only [h] using char_limit_value C (HAtom ζ hζ) (HAtom_val ζ hζ) hc
lemma off_pull (C:CoronaInput) (P:HoffmanInput) {m:M} (hm:Corona m) {ζ:ℂ}
    (hζ:‖ζ‖=1) (hne:ζ≠m Z) {z:ℂ} (hz:z∈D) :
    localH P m (HAtom ζ hζ) z=atom ζ (m Z) := by
  let n:=P.L m ⟨z,hz⟩
  have hpart : n∈part m := by rw [←P.range_eq m]; exact ⟨⟨z,hz⟩,rfl⟩
  have hf := part_const_Z P C hm n hpart
  change pull P.L m (fun n=>n (HAtom ζ hζ)) (⟨z,hz⟩:Disk).val=_
  rw [pull_in]
  exact off_char C hζ hne hf
variable (P:HoffmanInput) (s:Sites) (m:M)
lemma local_F (z:ℂ) (hz:z∈D) :
    pairPull P m s.F z=localH P m s.ha z+conj (localH P m s.hb z)+localH P m s.hc z+conj (localH P m s.hc z) := by
  change pairPull P m s.F (⟨z,hz⟩:Disk).val=localH P m s.ha (⟨z,hz⟩:Disk).val+conj (localH P m s.hb (⟨z,hz⟩:Disk).val)+localH P m s.hc (⟨z,hz⟩:Disk).val+conj (localH P m s.hc (⟨z,hz⟩:Disk).val)
  simp [pairPull,localH,pull,extendF,hz,Sites.F,fSym_val]
lemma local_G (z:ℂ) (hz:z∈D) :
    pairPull P m s.G z=(localH P m s.ha z)^2+conj ((localH P m s.hb z)^2)+localH P m s.hc z+conj (localH P m s.hc z) := by
  change pairPull P m s.G (⟨z,hz⟩:Disk).val=(localH P m s.ha (⟨z,hz⟩:Disk).val)^2+conj ((localH P m s.hb (⟨z,hz⟩:Disk).val)^2)+localH P m s.hc (⟨z,hz⟩:Disk).val+conj (localH P m s.hc (⟨z,hz⟩:Disk).val)
  simp [pairPull,localH,pull,extendF,hz,Sites.G,gSym_val]
lemma local1 (C:CoronaInput) (hm:Corona m) (he:m Z=s.a) :
    ∃ c d:ℂ, EqOn (pairPull P m s.F) (fun z=>localH P m s.ha z+c) D ∧
      EqOn (pairPull P m s.G) (fun z=>(localH P m s.ha z)^2+d) D := by
  let b:=atom s.b (m Z)
  let c:=atom s.c (m Z)
  refine ⟨conj b+c+conj c,conj (b^2)+c+conj c,?_,?_⟩
  all_goals intro z hz
  have Hb : localH P m s.hb z=b := off_pull C P hm s.ub (he.symm ▸ s.ab.symm) hz
  have Hc : localH P m s.hc z=c := off_pull C P hm s.uc (he.symm ▸ s.ac.symm) hz
  · rw [local_F P s m z hz,Hb,Hc]; ring
  · have Hb : localH P m s.hb z=b := off_pull C P hm s.ub (he.symm ▸ s.ab.symm) hz
    have Hc : localH P m s.hc z=c := off_pull C P hm s.uc (he.symm ▸ s.ac.symm) hz
    rw [local_G P s m z hz,Hb,Hc]; ring
lemma local2 (C:CoronaInput) (hm:Corona m) (he:m Z=s.b) :
    ∃ c d:ℂ, EqOn (pairPull P m s.F) (fun z=>conj (localH P m s.hb z)+c) D ∧
      EqOn (pairPull P m s.G) (fun z=>(conj (localH P m s.hb z))^2+d) D := by
  let a:=atom s.a (m Z)
  let c:=atom s.c (m Z)
  refine ⟨a+c+conj c,a^2+c+conj c,?_,?_⟩
  · intro z hz
    have Ha : localH P m s.ha z=a := off_pull C P hm s.ua (he.symm ▸ s.ab) hz
    have Hc : localH P m s.hc z=c := off_pull C P hm s.uc (he.symm ▸ s.bc.symm) hz
    rw [local_F P s m z hz,Ha,Hc]; ring
  · intro z hz
    have Ha : localH P m s.ha z=a := off_pull C P hm s.ua (he.symm ▸ s.ab) hz
    have Hc : localH P m s.hc z=c := off_pull C P hm s.uc (he.symm ▸ s.bc.symm) hz
    rw [local_G P s m z hz,Ha,Hc,map_pow]; ring
lemma local3 (C:CoronaInput) (hm:Corona m) (he:m Z=s.c) :
    ∃ c d:ℂ, EqOn (pairPull P m s.F) (fun z=>localH P m s.hc z+conj (localH P m s.hc z)+c) D ∧
      EqOn (pairPull P m s.G) (fun z=>localH P m s.hc z+conj (localH P m s.hc z)+d) D := by
  let a:=atom s.a (m Z)
  let b:=atom s.b (m Z)
  refine ⟨a+conj b,a^2+conj (b^2),?_,?_⟩
  · intro z hz
    have Ha : localH P m s.ha z=a := off_pull C P hm s.ua (he.symm ▸ s.ac) hz
    have Hb : localH P m s.hb z=b := off_pull C P hm s.ub (he.symm ▸ s.bc) hz
    rw [local_F P s m z hz,Ha,Hb]; ring
  · intro z hz
    have Ha : localH P m s.ha z=a := off_pull C P hm s.ua (he.symm ▸ s.ac) hz
    have Hb : localH P m s.hb z=b := off_pull C P hm s.ub (he.symm ▸ s.bc) hz
    rw [local_G P s m z hz,Ha,Hb]; ring
lemma local_other (C:CoronaInput) (hm:Corona m) (h1:m Z≠s.a) (h2:m Z≠s.b) (h3:m Z≠s.c) :
    IsConstant (pairPull P m s.F) ∧ IsConstant (pairPull P m s.G) := by
  let a:=atom s.a (m Z)
  let b:=atom s.b (m Z)
  let c:=atom s.c (m Z)
  constructor
  · refine ⟨a+conj b+c+conj c,fun z hz=>?_⟩
    have Ha : localH P m s.ha z=a := off_pull C P hm s.ua h1.symm hz
    have Hb : localH P m s.hb z=b := off_pull C P hm s.ub h2.symm hz
    have Hc : localH P m s.hc z=c := off_pull C P hm s.uc h3.symm hz
    rw [local_F P s m z hz,Ha,Hb,Hc]
  · refine ⟨a^2+conj (b^2)+c+conj c,fun z hz=>?_⟩
    have Ha : localH P m s.ha z=a := off_pull C P hm s.ua h1.symm hz
    have Hb : localH P m s.hb z=b := off_pull C P hm s.ub h2.symm hz
    have Hc : localH P m s.hc z=c := off_pull C P hm s.uc h3.symm hz
    rw [local_G P s m z hz,Ha,Hb,Hc]
end Stroethoff
