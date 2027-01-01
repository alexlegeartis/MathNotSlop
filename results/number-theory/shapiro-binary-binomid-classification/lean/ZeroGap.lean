import Base
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.Find

namespace SB
open Finset
open scoped BigOperators

def RecR {R:Type*} [Ring R] (P Q:R) (u:ℕ→R) : Prop :=
  ∀ n:ℕ,u (n+2)=P*u (n+1)-Q*u n

lemma rec_unique_forward {R:Type*} [Ring R] {P Q:R} {u v:ℕ→R}
    (hu:RecR P Q u) (hv:RecR P Q v) (h0:u 0=v 0) (h1:u 1=v 1) : u=v := by
  funext n
  exact Nat.twoStepInduction h0 h1 (fun k a b=>by rw [hu k,hv k,a,b]) n

lemma rec_unique_at {R:Type*} [CommRing R] [IsDomain R] {P Q:R} (hQ:Q≠0)
    {u v:ℕ→R} (hu:RecR P Q u) (hv:RecR P Q v) (n:ℕ)
    (h:u n=v n) (h':u (n+1)=v (n+1)) : u=v := by
  induction n with
  | zero=>exact rec_unique_forward hu hv h h'
  | succ n ih=>
    have H := hu n
    rw [h,h',hv n] at H
    have Hmul : Q*u n=Q*v n := by
      have H':=congrArg (fun z=>P*v (n+1)-z) H
      simpa using H'.symm
    exact ih (mul_left_cancel₀ hQ Hmul) h

lemma rec_shift_scale {R:Type*} [CommRing R] {P Q:R} {u:ℕ→R} (h:RecR P Q u)
    (d:ℕ) (c:R) : RecR P Q (fun n=>c*u (n+d)) := by
  intro n
  change c*u (n+2+d)=P*(c*u (n+1+d))-Q*(c*u (n+d))
  rw [show n+2+d=n+d+2 by omega,h (n+d),show n+d+1=n+1+d by omega]
  ring

lemma rec_consecutive_zero {R:Type*} [CommRing R] [IsDomain R] {P Q:R}
    (hQ:Q≠0) {u:ℕ→R} (h:RecR P Q u) (h0:u 0≠0)
    {a:ℕ} (ha:u a=0) : u (a+1)≠0 := by
  intro ha'
  have hz : RecR P Q (fun _=>0) := by intro n; simp
  have H := rec_unique_at hQ h hz a ha ha'
  exact h0 (congrFun H 0)

/-- If a is the first zero of a nonzero-initial invertible binary recurrence
    over a field/domain, there is no further zero among the next a terms.
    Two projectively equal zero states would propagate backwards. -/
theorem first_zero_gap {R:Type*} [CommRing R] [IsDomain R] {P Q:R} (hQ:Q≠0)
    {u:ℕ→R} (h:RecR P Q u) (h0:u 0≠0)
    {a:ℕ} (ha:u a=0) (hmin:∀k<a,u k≠0) :
    ∀ d:ℕ,0<d→d≤a→u (a+d)≠0 := by
  intro d hd hda hd0
  have hn := rec_consecutive_zero hQ h h0 hd0
  let ca := u (a+1)
  let cb := u (a+d+1)
  have H : (fun n=>ca*u (n+d))=(fun n=>cb*u n) :=
    rec_unique_at hQ (rec_shift_scale h d ca) (rec_shift_scale h 0 cb) a
      (by dsimp [ca,cb]; rw [ha,hd0,mul_zero,mul_zero])
      (by dsimp [ca,cb]; rw [show a+1+d=a+d+1 by omega]; ring)
  have H' := congrFun H (a-d)
  dsimp [ca,cb] at H'
  rw [Nat.sub_add_cancel hda,ha,mul_zero] at H'
  have hh : u (a-d)=0 := (mul_eq_zero.mp H'.symm).resolve_left hn
  exact hmin _ (by omega) hh

lemma block_intCast {p:ℕ} (f:Seq) (s h:ℕ) :
    ((block f s h:ℤ):ZMod p)=block (fun n=>(f n:ZMod p)) s h := by
  unfold block
  exact map_prod (Int.castRingHom (ZMod p)) _ _

/-- All prime factors of a binomid recurrence with an integral nonzero
    backward term and invertible determinant divide Q*F(0).
    The argument is a direct first-zero gap, no finite-projective orbit API. -/
theorem prime_obstruction {P Q:ℤ} {F:Seq} (rec:Rec P Q F) (bin:Binomid (pos F))
    {p:ℕ} (hp:Nat.Prime p) (hQ:¬(p:ℤ)∣Q) (h0:¬(p:ℤ)∣F 0) :
    ∀ n:ℕ,¬(p:ℤ)∣F n := by
  classical
  letI : Fact p.Prime:=⟨hp⟩
  let u:ℕ→ZMod p:=fun n=>F n
  have r : RecR (P:ZMod p) (Q:ZMod p) u := by
    intro n
    dsimp [u]
    rw [rec n]
    push_cast
    rfl
  have hQ' : (Q:ZMod p)≠0 := fun h=>hQ ((ZMod.intCast_zmod_eq_zero_iff_dvd Q p).mp h)
  have h0' : u 0≠0 := fun h=>h0 ((ZMod.intCast_zmod_eq_zero_iff_dvd (F 0) p).mp h)
  intro n hn
  have ex : ∃ k,u k=0 := ⟨n,(ZMod.intCast_zmod_eq_zero_iff_dvd (F n) p).mpr hn⟩
  let a:=Nat.find ex
  have ha : u a=0 := Nat.find_spec ex
  have hmin : ∀ k<a,u k≠0 := fun k hk=>Nat.find_min ex hk
  have ha0:0<a := by by_contra! h; exact h0' (by simpa [Nat.eq_zero_of_le_zero h] using ha)
  have hgap := first_zero_gap hQ' r h0' ha hmin
  have Hpre : ((block (pos F) 0 a:ℤ):ZMod p)=0 := by
    rw [block_intCast]
    unfold block
    apply Finset.prod_eq_zero (i:=a-1)
    · exact Finset.mem_range.mpr (by omega)
    · change u (0+(a-1)+1)=0
      simpa only [show 0+(a-1)+1=a by omega] using ha
  have Hgap : ((block (pos F) a a:ℤ):ZMod p)≠0 := by
    rw [block_intCast]
    unfold block
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    have hi' := Finset.mem_range.mp hi
    change u (a+i+1)≠0
    rw [show a+i+1=a+(i+1) by omega]
    exact hgap (i+1) (by omega) (by omega)
  obtain ⟨k,hk⟩:=bin a a
  apply Hgap
  rw [hk,Int.cast_mul,Hpre,zero_mul]

end SB
