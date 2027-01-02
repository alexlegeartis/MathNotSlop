import Glue
import Result
import CorePeriod
open Set Topology TopologicalSpace Function
namespace FGP
/-- Uniformly in any finite nonempty positive list, an actual Cantor homeomorphism
whose periods in the nonempty compact hyperspace are exactly the indicated divisors. -/
theorem periods_list (a : ℕ) (ps : List ℕ) (ha : 0<a) (hp : ∀ p∈ps,0<p) :
    ∃ (Z : Type) (t : TopologicalSpace Z) (g : @Homeomorph Z Z t t),
      letI : TopologicalSpace Z := t
      Cantor Z ∧ PeriodSet (⇑g) = {d|0<d ∧ ∃ p∈a::ps,d∣p} := by
  induction ps with
  | nil =>
    let C := PUnit × Bits264
    letI : PerfectSpace C := pad_perfect PUnit
    letI : NeZero a := ⟨ha.ne'⟩
    refine ⟨C × ZMod a,inferInstance,cycleRot C a,cycleRot_cantor C a,?_⟩
    rw [cycleRot_periods]
    ext d
    simp
  | cons r ps ih =>
    have hr : 0<r := hp r (by simp)
    obtain ⟨Z,t,g,hC,hP⟩ := ih (fun p h=>hp p (by simp [h]))
    letI : TopologicalSpace Z := t
    letI : Nonempty Z := hC.1
    letI : CompactSpace Z := hC.2.1
    letI : MetrizableSpace Z := hC.2.2.1
    letI : TotallyDisconnectedSpace Z := zd_iff_disconnected.mp hC.2.2.2.1
    obtain ⟨Y,tY,G,i,hY,hE⟩ := extend_homeo g
    letI : TopologicalSpace Y := tY
    letI : Nonempty Y := hY.1
    letI : CompactSpace Y := hY.2.1
    letI : MetrizableSpace Y := hY.2.2.1
    letI : TotallyDisconnectedSpace Y := zd_iff_disconnected.mp hY.2.2.2.1
    letI : PerfectSpace Y := hY.2.2.2.2
    letI : NeZero r := ⟨hr.ne'⟩
    obtain ⟨W,tW,H,hW,hQ⟩ := glue_periods g G i hE r
    refine ⟨W,tW,H,hW,?_⟩
    letI : TopologicalSpace W := tW
    rw [hQ,hP]
    ext d
    simp only [mem_union,mem_setOf_eq]
    constructor
    · rintro (⟨hd,p,hp',hdiv⟩|⟨hd,hdiv⟩)
      · refine ⟨hd,p,?_,hdiv⟩
        simp only [List.mem_cons] at hp' ⊢
        exact hp'.elim Or.inl (fun h => Or.inr (Or.inr h))
      · exact ⟨hd,r,by simp,hdiv⟩
    · rintro ⟨hd,p,hp',hdiv⟩
      simp only [List.mem_cons] at hp'
      rcases hp' with h|h|h
      · exact Or.inl ⟨hd,p,List.mem_cons.mpr (Or.inl h),hdiv⟩
      · exact Or.inr ⟨hd,h ▸ hdiv⟩
      · exact Or.inl ⟨hd,p,List.mem_cons.mpr (Or.inr h),hdiv⟩
def DivisorSet (P : Finset ℕ) : Set ℕ := {d | 0<d ∧ ∃ p∈P,d∣p}
theorem finite_periods (P : Finset ℕ) (hP : P.Nonempty) (hp : ∀ p∈P,0<p) :
    ∃ (Z : Type) (t : TopologicalSpace Z) (g : @Homeomorph Z Z t t),
      letI : TopologicalSpace Z := t
      Cantor Z ∧ PeriodSet (⇑g) = DivisorSet P := by
  classical
  cases e : P.toList with
  | nil => exact False.elim (hP.ne_empty (Finset.toList_eq_nil.mp e))
  | cons a ps =>
    have hmem (p:ℕ) : p∈a::ps ↔ p∈P := by rw [←e]; simp
    obtain ⟨Z,t,g,hC,hQ⟩ := periods_list a ps (hp a ((hmem a).mp (by simp)))
      (fun p h=>hp p ((hmem p).mp (by simp [h])))
    refine ⟨Z,t,g,hC,?_⟩
    letI : TopologicalSpace Z := t
    rw [hQ]
    ext d
    simp only [DivisorSet,mem_setOf_eq,hmem]
end FGP
