import Phases
import Return
import Solver
open Function
namespace Oberwolfach

def step {L I t E S} [NeZero t] (D:Phases L I t E S) (i:I) :
    {u:L // S i u} × ZMod t → {u:L // S i u} × ZMod t :=
  fun x=>(⟨D.p x.2.val i x.1,D.closed _ (ZMod.val_lt x.2) i x.1 x.1.property⟩,x.2+1)

lemma step_inj {L I t E S} [NeZero t] (D:Phases L I t E S) (i:I) : Injective (step D i) := by
  intro x y he
  have hlev : x.2=y.2 := add_right_cancel (congrArg Prod.snd he)
  apply Prod.ext
  · apply Subtype.ext
    have H := congrArg (fun u:{u:L // S i u} × ZMod t=>u.1.val) he
    change D.p x.2.val i x.1.val=D.p y.2.val i y.1.val at H
    rw [←hlev] at H
    exact D.inj _ (ZMod.val_lt x.2) _ _ _ x.1.property y.1.property H
  · exact hlev

lemma step_level {L I t E S} [NeZero t] (D:Phases L I t E S) (i:I)
    (u:{u:L // S i u}) (n:ℕ) : ((step D i)^[n] (u,0)).2=(n:ZMod t) := by
  induction n with
  | zero=>simp
  | succ n ih=> rw [iterate_succ_apply']; change ((step D i)^[n] (u,0)).2+1 = _; rw [ih,Nat.cast_succ]

lemma step_run {L I t E S} [NeZero t] (D:Phases L I t E S) (i:I)
    (u:{u:L // S i u}) (n:ℕ) (hn:n≤t) :
    ((step D i)^[n] (u,0)).1.val=run D.p i u n := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    rw [iterate_succ_apply',run]
    change D.p (((step D i)^[n] (u,0)).2.val) i (((step D i)^[n] (u,0)).1.val)=_
    rw [step_level,ZMod.val_natCast_of_lt (by omega),ih (by omega)]

lemma step_start {L I t E S} [NeZero t] (D:Phases L I t E S) (i:I)
    (x:{u:L // S i u} × ZMod t) (hx:x.2=0) :
    (step D i)^[t] x=x := by
  have H : x=(x.1,0) := Prod.ext rfl hx
  rw [H]
  apply Prod.ext
  · apply Subtype.ext
    rw [step_run _ _ _ _ le_rfl,D.ret i x.1 x.1.property]
  · rw [step_level,ZMod.natCast_self]

lemma step_period {L I t E S} [NeZero t] (D:Phases L I t E S) (i:I)
    (u:{u:L // S i u} × ZMod t) (k:ℕ) : (step D i)^[k] u=u ↔ t∣k :=
  PhaseReturn.exact_period (step D i) Prod.snd (step_inj D i) (fun _=>rfl) (step_start D i) u k

-- Maps between phase-level coordinates and the actual translated vertex.
def toLevel {t:ℕ} [Fact t.Prime] {L:Type*} (a b:L→ZMod t) (c:ZMod t)
    (x:L×ZMod t) : ZMod t := (x.2-b x.1*c)/a x.1

def fromLevel {t:ℕ} [Fact t.Prime] {L:Type*} (a b:L→ZMod t) (c:ZMod t)
    (u:L) (j:ZMod t) : L×ZMod t := (u,a u*j+b u*c)

lemma to_from {t:ℕ} [Fact t.Prime] {L:Type*} {a b:L→ZMod t} (ha:∀u,a u≠0)
    (c:ZMod t) (u:L) (j:ZMod t) : toLevel a b c (fromLevel a b c u j)=j := by
  unfold toLevel fromLevel; simp only; rw [add_sub_cancel_right,mul_div_cancel_left₀ _ (ha u)]

lemma from_to {t:ℕ} [Fact t.Prime] {L:Type*} {a b:L→ZMod t} (ha:∀u,a u≠0)
    (c:ZMod t) (x:L×ZMod t) : fromLevel a b c x.1 (toLevel a b c x)=x := by
  apply Prod.ext
  · rfl
  · change a x.1*((x.2-b x.1*c)/a x.1)+b x.1*c=x.2
    rw [mul_div_cancel₀ _ (ha x.1),sub_add_cancel]

def translatedNext {L I t E S} [Fact t.Prime] (D:Phases L I t E S) (a b:L→ZMod t) :
    I×ZMod t → L×ZMod t → L×ZMod t :=
  fun ic x=>let j:=toLevel a b ic.2 x
    let v:=D.p j.val ic.1 x.1
    fromLevel a b ic.2 v (j+1)

lemma translated_iter {L I t E S} [Fact t.Prime] (D:Phases L I t E S) {a b:L→ZMod t}
    (ha:∀u,a u≠0) (i:I) (c:ZMod t) (x:{u:L // S i u} × ZMod t) (n:ℕ) :
    (translatedNext D a b (i,c))^[n] (fromLevel a b c x.1 x.2) =
    fromLevel a b c ((step D i)^[n] x).1 ((step D i)^[n] x).2 := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    rw [iterate_succ_apply',iterate_succ_apply',ih]
    simp only [translatedNext]
    rw [to_from ha]
    rfl

def affine {L I t E S} [Fact t.Prime] (D:Phases L I t E S) (a b:L→ZMod t)
    (ha:∀u,a u≠0) (hdet:∀u v,E u v→a u*b v-a v*b u≠0) :
    Design (L×ZMod t) (I×ZMod t) t (fun x y=>E x.1 y.1) (fun ic x=>S ic.1 x.1) where
  next := translatedNext D a b
  closed := by intro ic x hx; exact D.closed _ (ZMod.val_lt _) _ _ hx
  valid := by intro ic x hx; exact D.valid _ (ZMod.val_lt _) _ _ hx
  period := by
    intro ic x hx
    let y:{u:L // S ic.1 u} × ZMod t := (⟨x.1,hx⟩,toLevel a b ic.2 x)
    have H : fromLevel a b ic.2 y.1 y.2=x := from_to ha _ _
    rw [←H,translated_iter D ha, (step_period D ic.1 y t).2 dvd_rfl]
  least := by
    intro ic x hx k hk hkt H
    let y:{u:L // S ic.1 u} × ZMod t := (⟨x.1,hx⟩,toLevel a b ic.2 x)
    have Hy : fromLevel a b ic.2 y.1 y.2=x := from_to ha _ _
    rw [←Hy,translated_iter D ha] at H
    have H' : (step D ic.1)^[k] y=y := by
      apply Prod.ext
      · exact Subtype.ext (congrArg Prod.fst H)
      · have HL := congrArg (toLevel a b ic.2) H
        rwa [to_from ha,to_from ha] at HL
    exact (not_lt_of_ge (Nat.le_of_dvd hk ((step_period D ic.1 y k).1 H'))) hkt
  cover := by
    intro x y he
    obtain ⟨jc,hjc,huniq⟩:=solve_affine (a x.1) (b x.1) (a y.1) (b y.1) x.2 y.2 (hdet _ _ he)
    obtain ⟨i,hi,hu⟩:=D.cover jc.1.val (ZMod.val_lt _) x.1 y.1 he
    have hlev : toLevel a b jc.2 x=jc.1 := by
      have hxf : fromLevel a b jc.2 x.1 jc.1=x := Prod.ext rfl hjc.1.symm
      rw [←hxf,to_from ha]
    refine ⟨(i,jc.2),⟨hi.1,?_⟩,?_⟩
    · simp only [translatedNext,hlev]
      have h : D.p jc.1.val i x.1=y.1 := hi.2
      rw [h]
      apply Prod.ext
      · rfl
      · exact hjc.2.symm
    · rintro ⟨i',c'⟩ ⟨hs,hn⟩
      let j' := toLevel a b c' x
      have hstep : D.p j'.val i' x.1=y.1 := congrArg Prod.fst hn
      have hy : y.2=a y.1*(j'+1)+b y.1*c' := by
        have h := congrArg Prod.snd hn
        change a (D.p j'.val i' x.1)*(j'+1)+b (D.p j'.val i' x.1)*c'=y.2 at h
        rw [hstep] at h; exact h.symm
      have hx : x.2=a x.1*j'+b x.1*c' := (congrArg Prod.snd (from_to ha c' x)).symm
      have heq : (j',c')=jc := huniq _ ⟨hx,hy⟩
      have hj' : j'=jc.1 := congrArg Prod.fst heq
      have hc' : c'=jc.2 := congrArg Prod.snd heq
      apply Prod.ext
      · apply hu
        exact ⟨hs,by simpa [hj'] using hstep⟩
      · exact hc'

end Oberwolfach
