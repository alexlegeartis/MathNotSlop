import Model
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.ChineseRemainder

set_option autoImplicit false
noncomputable section
open Set Function
namespace Solenoid

lemma bounded_mono_stable (f:ℕ→ℕ)(hm:Monotone f)(B:ℕ)(hB:∀ n,f n≤B):
    ∃ N:ℕ,∀ n≥N,f n=f N:=by
  induction B with
  | zero=>exact ⟨0,fun n _=>by have h:=hB n;have h0:=hB 0;omega⟩
  | succ B ih=>
    by_cases h:∃ n,f n=B+1
    · obtain ⟨N,hN⟩:=h
      exact ⟨N,fun n hn=>by have h1:=hm hn;have h2:=hB n;omega⟩
    · push_neg at h
      exact ih (fun n=>by have h1:=hB n;have h2:=h n;omega)

lemma quotient_dvd_later (D:Denoms){N m n:ℕ}(hm:N≤m)(hn:m≤n):
    D.d m/D.d N∣D.d n/D.d N:=by
  rw [quotient_trans D hm hn]
  exact dvd_mul_left _ _

lemma gcd_mono (D E:Denoms) : Monotone (fun n=>Nat.gcd (D.d n) (E.d n)):=by
  intro m n h
  have hd:Nat.gcd (D.d m) (E.d m) ∣ Nat.gcd (D.d n) (E.d n) :=
    Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (D.dvd h)) ((Nat.gcd_dvd_right _ _).trans (E.dvd h))
  exact Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (D.pos n)) hd

lemma coprime_after_gcd_stable (D E:Denoms){N n:ℕ}(hn:N≤n)
    (he:Nat.gcd (D.d n) (E.d n)=Nat.gcd (D.d N) (E.d N)):
    Nat.Coprime (D.d n/D.d N) (E.d n/E.d N):=by
  let g:=Nat.gcd (D.d N) (E.d N)
  let c:=Nat.gcd (D.d n/D.d N) (E.d n/E.d N)
  have hc:0<c:=Nat.gcd_pos_of_pos_left _ (quotient_pos D hn)
  have hg:0<g:=Nat.gcd_pos_of_pos_left _ (D.pos N)
  have hD:g*c∣D.d n:=by
    rw [←quotient_mul D hn,mul_comm (D.d n/D.d N)]
    exact Nat.mul_dvd_mul (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
  have hE:g*c∣E.d n:=by
    rw [←quotient_mul E hn,mul_comm (E.d n/E.d N)]
    exact Nat.mul_dvd_mul (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
  have hgc:=Nat.dvd_gcd hD hE
  rw [he] at hgc
  have hl:g*c≤g:=Nat.le_of_dvd hg hgc
  have h1:1≤c:=hc
  have h2: c≤1:=by
    by_contra! h
    have H:=Nat.mul_le_mul_left g (show 2≤c by omega)
    omega
  exact Nat.le_antisymm h2 h1

def BoundedGcd (D E:Denoms):Prop:=∃ B:ℕ,∀ n,Nat.gcd (D.d n) (E.d n)≤B

def PairTail (D E:Denoms):Prop:=
  ∃ N:ℕ,∀ n≥N,Nat.Coprime (D.d n/D.d N) (E.d n/E.d N)

theorem bounded_gcd_iff_tail (D E:Denoms):BoundedGcd D E↔PairTail D E:=by
  constructor
  · rintro ⟨B,hB⟩
    obtain ⟨N,hN⟩:=bounded_mono_stable _ (gcd_mono D E) B hB
    exact ⟨N,fun n hn=>coprime_after_gcd_stable D E hn (hN n hn)⟩
  · rintro ⟨N,hN⟩
    refine ⟨D.d N*E.d N,fun n=>?_⟩
    by_cases hn:N≤n
    · let A:=D.d N
      let B:=E.d N
      let a:=D.d n/D.d N
      let b:=E.d n/E.d N
      let g:=Nat.gcd (D.d n) (E.d n)
      have hd:g∣A*B*a:=by
        have heq : A*B*a=D.d n*B:=by
          calc
            _=(a*A)*B:=by ring
            _=D.d n*B:=by change ((D.d n/D.d N)*D.d N)*B=D.d n*B;rw [quotient_mul D hn]
        rw [heq]
        exact (Nat.gcd_dvd_left _ _).trans (dvd_mul_right _ _)
      have he:g∣A*B*b:=by
        have heq : A*B*b=E.d n*A:=by
          calc
            _=(b*B)*A:=by ring
            _=E.d n*A:=by change ((E.d n/E.d N)*E.d N)*A=E.d n*A;rw [quotient_mul E hn]
        rw [heq]
        exact (Nat.gcd_dvd_right _ _).trans (dvd_mul_right _ _)
      have H:=Nat.dvd_gcd hd he
      rw [Nat.gcd_mul_left,show Nat.gcd a b=1 from hN n hn,mul_one] at H
      exact Nat.le_of_dvd (Nat.mul_pos (D.pos N) (E.pos N)) H
    · have h:=gcd_mono D E (show n≤N by omega)
      exact h.trans ((Nat.le_of_dvd (D.pos N) (Nat.gcd_dvd_left _ _)).trans (Nat.le_mul_of_pos_right _ (E.pos N)))

def TailCoprime {I:Type*}(D:I→Denoms)(N:ℕ):Prop:=
  ∀ n≥N,∀ i j:I,i≠j→Nat.Coprime ((D i).d n/(D i).d N) ((D j).d n/(D j).d N)

theorem finite_tail {I:Type*}[Finite I](D:I→Denoms)
    (hb:∀ i j:I,i≠j→BoundedGcd (D i) (D j)):
    ∃ N:ℕ,TailCoprime D N:=by
  classical
  letI:=Fintype.ofFinite I
  have h:∀ p:I×I,∃ k:ℕ,∀ n≥k,p.1≠p.2→
      Nat.gcd ((D p.1).d n) ((D p.2).d n)=Nat.gcd ((D p.1).d k) ((D p.2).d k):=by
    intro p
    by_cases hp:p.1=p.2
    · exact ⟨0,fun _ _ h=>False.elim (h hp)⟩
    · obtain ⟨B,hB⟩:=hb p.1 p.2 hp
      obtain ⟨N,hN⟩:=bounded_mono_stable _ (gcd_mono (D p.1) (D p.2)) B hB
      exact ⟨N,fun n hn _=>hN n hn⟩
  choose k hk using h
  let N:=Finset.univ.sup k
  refine ⟨N,fun n hn i j hij=>?_⟩
  have hkN:k (i,j)≤N:=Finset.le_sup (f:=k) (Finset.mem_univ _)
  exact coprime_after_gcd_stable (D i) (D j) hn ((hk (i,j) n (hkN.trans hn) hij).trans (hk (i,j) N hkN hij).symm)

lemma tail_late {I:Type*}(D:I→Denoms){N L:ℕ}(hN:TailCoprime D N)(hNL:N≤L):TailCoprime D L:=by
  intro n hn i j hij
  have h:=hN n (hNL.trans hn) i j hij
  exact h.of_dvd (by rw [quotient_trans (D i) hNL hn];exact dvd_mul_right _ _)
    (by rw [quotient_trans (D j) hNL hn];exact dvd_mul_right _ _)

#print axioms bounded_gcd_iff_tail
#print axioms finite_tail
end Solenoid
