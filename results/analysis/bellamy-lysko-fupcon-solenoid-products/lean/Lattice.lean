import Arithmetic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Algebra.Group.Subgroup.ZPowers.Lemmas
import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.BigOperators.Ring.Finset

set_option autoImplicit false
noncomputable section
open Set Function
open scoped BigOperators
namespace Solenoid

def Satisfaction {I:Type*}(H:AddSubgroup (I→ℤ))(a:I→ℕ)(z:I→ℤ):Prop:=
  ∃ h∈H,∀ i,(a i:ℤ)∣z i-h i

/-- CRT separates coordinates of a subgroup modulo pairwise coprime
cyclic orders, without any restriction on the rank of the subgroup. -/
theorem coordinatewise_satisfaction {I:Type*}[Finite I](H:AddSubgroup (I→ℤ))
    (a:I→ℕ)(ha:∀ i,0<a i)(hc:∀ i j:I,i≠j→Nat.Coprime (a i) (a j))(z:I→ℤ):
    Satisfaction H a z↔∀ i:I,∃ h∈H,(a i:ℤ)∣z i-h i:=by
  constructor
  · rintro ⟨h,hh,hz⟩ i
    exact ⟨h,hh,hz i⟩
  · intro h
    classical
    letI:=Fintype.ofFinite I
    choose g hg hdiv using h
    let c : I→ℕ := fun i=>(Nat.chineseRemainderOfFinset
        (fun j:I=>if j=i then 1 else 0) a Finset.univ
        (fun j _=>(ha j).ne') (fun j _ k _ hjk=>hc j k hjk)).val
    have hcmod:∀ i j:I,Nat.ModEq (a j) (c i) (if j=i then 1 else 0):=by
      intro i j
      exact (Nat.chineseRemainderOfFinset (fun j:I=>if j=i then 1 else 0)
        a Finset.univ (fun j _=>(ha j).ne') (fun j _ k _ hjk=>hc j k hjk)).property j (Finset.mem_univ _)
    let w:I→ℤ:=∑ i:I,(c i:ℤ) • g i
    have hw:w∈H:=H.sum_mem fun i _=>H.zsmul_mem (hg i) _
    refine ⟨w,hw,fun k=>?_⟩
    have hwg:(a k:ℤ)∣w k-g k k:=by
      have hh:∀ i:I,(a k:ℤ)∣((c i:ℤ)*g i k-(if i=k then g k k else 0)):=by
        intro i
        have hmod:Int.ModEq (a k:ℤ) (c i:ℤ) (if k=i then 1 else 0):=by
          by_cases hki:k=i
          · simp only [hki,if_true] at ⊢
            exact Int.natCast_modEq_iff.mpr (by simpa [hki] using hcmod i k)
          · simp only [hki,if_false] at ⊢
            exact Int.natCast_modEq_iff.mpr (by simpa [hki] using hcmod i k)
        have hd:=hmod.symm.dvd
        by_cases hik:i=k
        · subst i
          simp only [if_true] at hd ⊢
          have hd':(a k:ℤ)∣((c k:ℤ)-1)*g k k:=dvd_mul_of_dvd_left hd _
          convert hd' using 1 <;> ring
        · have hki:k≠i:=Ne.symm hik
          simp only [hki,if_false,sub_zero] at hd
          simp only [hik,if_false,sub_zero]
          exact dvd_mul_of_dvd_left hd _
      have hsum:=Finset.dvd_sum (s:=Finset.univ) (fun i _=>hh i)
      rw [Finset.sum_sub_distrib] at hsum
      have hs:(∑ i:I,if i=k then g k k else 0)=g k k:=by simp
      rw [hs] at hsum
      simpa [w,Finset.sum_apply,zsmul_eq_mul] using hsum
    have hdiff:=dvd_sub (hdiv k) hwg
    change (a k:ℤ)∣z k-w k
    rw [show z k-w k=(z k-g k k)-(w k-g k k) by ring]
    exact hdiff

def evalZ {I:Type*}(i:I):(I→ℤ)→+ℤ where
  toFun h:=h i
  map_zero':=rfl
  map_add' _ _:=rfl

def projected {I:Type*}(H:AddSubgroup (I→ℤ))(i:I):AddSubgroup ℤ:=H.map (evalZ i)

theorem projection_generator {I:Type*}(H:AddSubgroup (I→ℤ))(i:I)
    (hw:∃ h∈H,h i≠0):∃ k:ℕ,0<k ∧ projected H i=AddSubgroup.zmultiples (k:ℤ):=by
  obtain ⟨v,hv⟩:=(AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq_top (projected H i)).mp inferInstance
  let k:=v.natAbs
  have he: projected H i=AddSubgroup.zmultiples (k:ℤ):=by
    rw [Int.zmultiples_natAbs]
    exact hv.symm
  have hk:0<k:=by
    obtain ⟨h,hh,hn⟩:=hw
    have hp:h i∈projected H i:=⟨h,hh,rfl⟩
    rw [he,Int.mem_zmultiples_iff] at hp
    by_contra! h0
    have hz:k=0:=by omega
    rw [hz,Nat.cast_zero,zero_dvd_iff] at hp
    exact hn hp
  exact ⟨k,hk,he⟩

lemma projection_criterion {I:Type*}(H:AddSubgroup (I→ℤ))(i:I){k a:ℕ}
    (hk:projected H i=AddSubgroup.zmultiples (k:ℤ))(z:ℤ):
    (∃ h∈H,(a:ℤ)∣z-h i)↔(Nat.gcd k a:ℤ)∣z:=by
  have he:(∃ h∈H,(a:ℤ)∣z-h i)↔z∈projected H i⊔AddSubgroup.zmultiples (a:ℤ):=by
    constructor
    · rintro ⟨h,hh,hd⟩
      exact AddSubgroup.mem_sup.mpr ⟨h i,⟨h,hh,rfl⟩,z-h i,Int.mem_zmultiples_iff.mpr hd,by ring⟩
    · intro hz
      obtain ⟨v,hv,w,hw,hvw⟩:=AddSubgroup.mem_sup.mp hz
      obtain ⟨h,hh,hhe⟩:=hv
      have hvi:h i=v:=hhe
      have hd:=Int.mem_zmultiples_iff.mp hw
      refine ⟨h,hh,?_⟩
      rw [hvi,←hvw,add_sub_cancel_left]
      exact hd
  rw [he,hk,Int.zmultiples_sup,Int.mem_zmultiples_iff,Int.gcd_def]
  simp

/-- For pairwise coprime growing denominator orders and nonzero
winding in every coordinate, the actual residue saturation is
eventually constant. This is the key finite-index monodromy step. -/
theorem satisfaction_stable {I:Type*}[Finite I](H:AddSubgroup (I→ℤ))(a:ℕ→I→ℕ)
    (ha:∀ n i,0<a n i)(hdiv:∀ {m n},m≤n→∀ i,a m i∣a n i)
    (hc:∀ n i j,i≠j→Nat.Coprime (a n i) (a n j))
    (hw:∀ i,∃ h∈H,h i≠0):
    ∃ L:ℕ,∀ n≥L,∀ z:I→ℤ,Satisfaction H (a L) z↔Satisfaction H (a n) z:=by
  classical
  letI:=Fintype.ofFinite I
  choose k hk hp using fun i=>projection_generator H i (hw i)
  have hstable:∀ i:I,∃ L:ℕ,∀ n≥L,Nat.gcd (k i) (a n i)=Nat.gcd (k i) (a L i):=by
    intro i
    refine bounded_mono_stable (fun n=>Nat.gcd (k i) (a n i)) ?_ (k i) ?_
    · intro m n hmn
      exact Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (hk i))
        (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans (hdiv hmn i)))
    · intro n
      exact Nat.le_of_dvd (hk i) (Nat.gcd_dvd_left _ _)
  choose L hL using hstable
  let N:=Finset.univ.sup L
  refine ⟨N,fun n hn z=>?_⟩
  rw [coordinatewise_satisfaction H _ (ha N) (hc N),
    coordinatewise_satisfaction H _ (ha n) (hc n)]
  constructor <;> intro H1 i
  · apply (projection_criterion H i (hp i) (z i)).mpr
    have h:= (projection_criterion H i (hp i) (z i)).mp (H1 i)
    have hLN:L i≤N:=Finset.le_sup (f:=L) (Finset.mem_univ _)
    rw [hL i n (hLN.trans hn),←hL i N hLN]
    exact h
  · apply (projection_criterion H i (hp i) (z i)).mpr
    have h:= (projection_criterion H i (hp i) (z i)).mp (H1 i)
    have hLN:L i≤N:=Finset.le_sup (f:=L) (Finset.mem_univ _)
    rw [hL i N hLN,←hL i n (hLN.trans hn)]
    exact h

#print axioms coordinatewise_satisfaction
#print axioms satisfaction_stable
end Solenoid
