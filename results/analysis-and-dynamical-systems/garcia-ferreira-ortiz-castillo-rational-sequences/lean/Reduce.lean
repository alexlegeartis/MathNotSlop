import Core
import Marker
import Mathlib.Topology.Clopen
import Mathlib.Topology.GDelta.Basic
import Mathlib.Topology.Separation.PerfectlyNormal
import Mathlib.Logic.Denumerable
open Set Marker
namespace RationalSeq
variable {Y : Type*} [TopologicalSpace Y]
def Covering (Y : Type*) [TopologicalSpace Y] :=
  ∀ U : Set Y, IsOpen U → ∃ A : ℕ → Set Y, (∀ k, IsClopen (A k)) ∧
    ∀ y, y ∈ U ↔ ∃ k, y ∈ A k
noncomputable def pairE : ℕ ≃ ℕ × ℕ := Classical.choice inferInstance
lemma splitOpen (H : Covering Y) (U : Set Y) (h : IsOpen U) :
    ∃ A : ℕ → Set Y, (∀ k, IsClopen (A k)) ∧
      (∀ y, y ∈ U ↔ ∃ k, y ∈ A k) ∧
      ∀ y k l, y ∈ A k → y ∈ A l → k=l := by
  classical
  obtain ⟨A,hA,ha⟩ := H U h
  refine ⟨fun k => A k ∩ ⋂ j : Fin k, (A j.val)ᶜ,fun k =>
    (hA k).inter (isClopen_iInter_of_finite fun j => (hA j.val).compl),?_,?_⟩
  · intro y
    rw [ha]
    constructor
    · intro e
      exact ⟨Nat.find e,Nat.find_spec e,mem_iInter.mpr fun j => Nat.find_min e j.isLt⟩
    · rintro ⟨k,hk⟩
      exact ⟨k,hk.1⟩
  · intro y k l hk hl
    exact le_antisymm (le_of_not_gt fun t => mem_iInter.mp hk.2 ⟨l,t⟩ hl.1)
      (le_of_not_gt fun t => mem_iInter.mp hl.2 ⟨k,t⟩ hk.1)
lemma layers (H : Covering Y) {S : Set Y} (hS : IsGδ S) :
    ∃ U : ℕ → Set Y, (∀ n, IsOpen (U n)) ∧
      (∀ y, y ∈ S ↔ ∀ n, y ∈ U n) ∧
      ∀ y n, y ∉ U n → ∀ m, n < m → y ∉ U m := by
  obtain ⟨A,ha,rfl⟩ := hS.eq_iInter_nat
  refine ⟨fun n => ⋂ j : Fin (n+1), A j.val, fun n => isOpen_iInter_of_finite fun j => ha _,?_,?_⟩
  · intro y
    simp only [mem_iInter]
    exact ⟨fun h _ j => h _,fun h i => h i ⟨i,Nat.lt_succ_self i⟩⟩
  · intro y n hn m h hm
    exact hn (mem_iInter.mpr fun j => mem_iInter.mp hm ⟨j.val,by omega⟩)
lemma closedPieces (H : Covering Y) {S : Set Y} (hS : IsGδ S) :
    ∃ A : ℕ → Set Y, (∀ k, IsClosed (A k)) ∧ (∀ y, y ∉ S ↔ ∃ k, y ∈ A k) ∧
      ∀ y k l, y ∈ A k → y ∈ A l → k=l := by
  classical
  obtain ⟨U,hu,hs,hm⟩ := layers H hS
  choose A hA ha uniq using fun n => splitOpen H (⋂ j : Fin n, U j.val)
    (isOpen_iInter_of_finite fun j => hu _)
  refine ⟨fun k => (U (pairE k).1)ᶜ ∩ A (pairE k).1 (pairE k).2,
    fun k => (hu _).isClosed_compl.inter (hA _ _).isClosed,?_,?_⟩
  · intro y
    rw [hs,not_forall]
    constructor
    · intro e
      obtain ⟨k,hk⟩ := (ha (Nat.find e) y).mp (mem_iInter.mpr fun j =>
        not_not.mp (Nat.find_min e j.isLt))
      refine ⟨pairE.symm (Nat.find e,k),?_⟩
      simp only [Equiv.apply_symm_apply]
      exact ⟨Nat.find_spec e,hk⟩
    · rintro ⟨k,hk⟩
      exact ⟨_,hk.1⟩
  · intro y k l hk hl
    apply pairE.injective
    have e : (pairE k).1 = (pairE l).1 :=
      le_antisymm (le_of_not_gt fun t => hl.1 (mem_iInter.mp ((ha _ y).mpr ⟨_,hk.2⟩) ⟨_,t⟩))
        (le_of_not_gt fun t => hk.1 (mem_iInter.mp ((ha _ y).mpr ⟨_,hl.2⟩) ⟨_,t⟩))
    exact Prod.ext e (uniq _ y _ _ (e ▸ hk.2 : y ∈ A (pairE l).1 (pairE k).2) hl.2)
lemma finite_transfer {I : Type*} (e : ℕ ≃ I) (S : Set I) :
    (e ⁻¹' S).Finite ↔ S.Finite :=
  ⟨fun h => finite_of_finite_preimage h (fun i _ => e.surjective i),
   fun h => h.preimage e.injective.injOn⟩
lemma control (H : Covering Y) {S : Set Y} (hS : IsGδ S) :
    ∃ z : Y → C, Continuous z ∧ ∀ y, ¬FiniteBits (z y) ↔ y ∈ S := by
  classical
  obtain ⟨U,hu,hs,hm⟩ := layers H hS
  choose A hA ha uniq using fun n => splitOpen H (U n) (hu n)
  refine ⟨fun y j => (A (pairE j).1 (pairE j).2).boolIndicator y,
    continuous_pi fun j => (continuous_boolIndicator_iff_isClopen _).mpr (hA _ _),?_⟩
  intro y
  let W := {p : ℕ × ℕ | y ∈ A p.1 p.2}
  have he : {j | (A (pairE j).1 (pairE j).2).boolIndicator y = true} = pairE ⁻¹' W := by
    ext j
    exact (Set.mem_iff_boolIndicator _ _).symm
  unfold FiniteBits
  dsimp only
  rw [he,finite_transfer,hs]
  constructor
  · intro hn n
    by_contra h
    apply hn
    have hin : InjOn Prod.fst W := by
      rintro ⟨i,k⟩ hk ⟨j,l⟩ hl (e : i = j)
      subst j
      exact Prod.ext rfl (uniq i y k l hk hl)
    apply Set.Finite.of_finite_image _ hin
    apply (Set.finite_Iic n).subset
    rintro _ ⟨⟨m,k⟩,hk,rfl⟩
    exact le_of_not_gt fun t => hm y n h m t ((ha m y).mpr ⟨k,hk⟩)
  · intro h hf
    apply Set.infinite_univ (α := ℕ)
    apply (hf.image Prod.fst).subset
    intro n _
    obtain ⟨k,hk⟩ := (ha n y).mp (h n)
    exact ⟨(n,k),hk,rfl⟩
lemma emptyRows_reduction (H : Covering Y) (G : ℕ → Set Y) (hg : ∀ i, IsGδ (G i))
    (e : ℕ ≃ Marker.Row) :
    ∃ f : Y → Arr, Continuous f ∧ ∀ y, EmptyRows (f y) ↔ ∃ i, y ∈ G i := by
  classical
  choose A hA ha uniq using fun i => closedPieces H (hg i)
  have hc (r : Marker.Row) : IsClosed (miss A r) := isClosed_iInter fun i => hA _ _
  choose B hB hb using fun j => H _ (hc (e j)).isOpen_compl
  refine ⟨fun y j k => (B j k).boolIndicator y,
    continuous_pi fun j => continuous_pi fun k =>
      (continuous_boolIndicator_iff_isClopen _).mpr (hB _ _),?_⟩
  intro y
  have he : {j | ∀ k, (B j k).boolIndicator y = false} = e ⁻¹' {r | y ∈ miss A r} := by
    ext j
    change (∀ k, (B j k).boolIndicator y = false) ↔ y ∈ miss A (e j)
    have ht := hb j y
    have hh (k : ℕ) := Set.mem_iff_boolIndicator (B j k) y
    simp only [mem_compl_iff,hh] at ht
    exact (by simpa using not_congr ht.symm)
  unfold EmptyRows
  dsimp only
  rw [he,finite_transfer]
  exact Marker.finite_iff G A ha uniq y
lemma controls_reduce [PerfectlyNormalSpace Y] (H : Covering Y)
    (G : ℕ → Set Y) (hg : ∀ i, IsGδ (G i)) (e : ℕ ≃ Marker.Row) :
    ∃ z : ℕ → Y → C, (∀ j, Continuous (z j)) ∧
      (∀ y, (∃ j, ¬FiniteBits (z j y)) ↔ ∃ i, y ∈ G i) ∧
      ∀ y j k, ¬FiniteBits (z j y) → ¬FiniteBits (z k y) → j=k := by
  classical
  choose A hA ha uniq using fun i => closedPieces H (hg i)
  have hc (r : Marker.Row) : IsClosed (miss A r) := isClosed_iInter fun i => hA _ _
  choose z hz hs using fun j => control H ((hc (e j)).isGδ.inter (hg (e j).1))
  refine ⟨z,hz,?_,?_⟩
  · intro y
    constructor
    · rintro ⟨j,hj⟩
      exact ⟨_,((hs j y).mp hj).2⟩
    · intro hy
      let m := Nat.find hy
      have h (i : Fin m) : ∃ k, y ∈ A i.val k := (ha _ y).mp (Nat.find_min hy i.isLt)
      choose k hk using h
      refine ⟨e.symm ⟨m,k⟩,(hs _ _).mpr ?_⟩
      rw [Equiv.apply_symm_apply]
      exact ⟨mem_iInter.mpr hk,Nat.find_spec hy⟩
  · intro y j k hj hk
    obtain ⟨a,b⟩ := (hs j y).mp hj
    obtain ⟨c,d⟩ := (hs k y).mp hk
    apply e.injective
    apply Marker.inj A uniq y a c
    exact le_antisymm (le_of_not_gt fun t => fails G A ha a _ t d)
      (le_of_not_gt fun t => fails G A ha c _ t b)
end RationalSeq
