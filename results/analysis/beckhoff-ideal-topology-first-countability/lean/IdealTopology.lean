import Algebra
open scoped ENNReal NNReal Topology ComplexConjugate BigOperators
open Filter Set
namespace Beckhoff
noncomputable section
variable {B : Type} [NormedRing B] [NormedAlgebra ℂ B]
/-- Closed two-sided complex ideals of the actual Banach algebra. -/
structure IsIdeal (I : Set B) : Prop where
  closed : IsClosed I
  zero : (0:B) ∈ I
  add : ∀ {a b : B}, a ∈ I → b ∈ I → a+b ∈ I
  smul : ∀ (c : ℂ) {a : B}, a ∈ I → c • a ∈ I
  mulLeft : ∀ (b : B) {a : B}, a ∈ I → b*a ∈ I
  mulRight : ∀ (b : B) {a : B}, a ∈ I → a*b ∈ I
abbrev Id (B : Type) [NormedRing B] [NormedAlgebra ℂ B] := {I : Set B // IsIdeal I}
def zeroId (B : Type) [NormedRing B] [NormedAlgebra ℂ B] : Id B :=
  ⟨{0},⟨isClosed_singleton,by simp,
    by intro a b ha hb; simp_all,by intro c a ha; simp_all,
    by intro b a ha; simp_all,by intro b a ha; simp_all⟩⟩
theorem zeroId_mem (x : B) : x ∈ (zeroId B).val ↔ x=0 := by rfl
/-- Complex homogeneous submultiplicative seminorm with no normalization at 1. -/
structure IsSP (p : B→ℝ) : Prop where
  nonneg : ∀ a, 0 ≤ p a
  zero : p 0 = 0
  add : ∀ a b, p (a+b) ≤ p a+p b
  smul : ∀ (c : ℂ) a, p (c • a)=‖c‖*p a
  mul : ∀ a b, p (a*b)≤p a*p b
/-- Index k represents the source's positive integer k+1. -/
abbrev S (B : Type) [NormedRing B] [NormedAlgebra ℂ B] (k : ℕ) :=
  {p : B→ℝ // IsSP p ∧ ∀ a, p a≤((k:ℝ)+1)*‖a‖}
theorem sp_lipschitz_bound {k : ℕ} (p : S B k) (a b : B) :
    |p.val a-p.val b|≤((k:ℝ)+1)*‖a-b‖ := by
  have h1 : p.val a ≤ p.val (a-b)+p.val b := by
    simpa only [sub_add_cancel] using p.2.1.add (a-b) b
  have h2 : p.val b ≤ p.val (b-a)+p.val a := by
    simpa only [sub_add_cancel] using p.2.1.add (b-a) a
  have hb := p.2.2 (a-b)
  have hc := p.2.2 (b-a)
  rw [norm_sub_rev] at hc
  exact abs_le.mpr ⟨by linarith only [h2,hc],by linarith only [h1,hb]⟩
theorem sp_continuous {k : ℕ} (p : S B k) : Continuous p.val := by
  apply (show LipschitzWith ((k:ℝ≥0)+1) p.val from LipschitzWith.of_dist_le_mul fun a b => by
    simpa only [dist_eq_norm,Real.norm_eq_abs,NNReal.coe_add,NNReal.coe_natCast,NNReal.coe_one] using
      sp_lipschitz_bound p a b).continuous
def kerS {k : ℕ} (p : S B k) : Id B :=
  ⟨{a | p.val a=0},⟨isClosed_eq (sp_continuous p) continuous_const,p.2.1.zero,
    by intro a b ha hb
       change p.val a=0 at ha; change p.val b=0 at hb
       exact le_antisymm (by simpa [ha,hb] using p.2.1.add a b) (p.2.1.nonneg _),
    by intro c a ha; simp only [mem_setOf_eq] at ha ⊢; rw [p.2.1.smul,ha,mul_zero],
    by intro b a ha
       change p.val a=0 at ha
       exact le_antisymm (by simpa [ha] using p.2.1.mul b a) (p.2.1.nonneg _),
    by intro b a ha
       change p.val a=0 at ha
       exact le_antisymm (by simpa [ha] using p.2.1.mul a b) (p.2.1.nonneg _)⟩⟩
theorem kerS_mem {k : ℕ} (p : S B k) (x : B) : x ∈ (kerS p).val ↔ p.val x=0 := Iff.rfl
/-- Quotient topology of the kernel map, source positive integer k+1. -/
def tauK (B : Type) [NormedRing B] [NormedAlgebra ℂ B] (k : ℕ) : TopologicalSpace (Id B) :=
  TopologicalSpace.coinduced (@kerS B _ _ k) inferInstance
/-- Open-set intersection of all quotient topologies (not their open-set join). -/
def tauInf (B : Type) [NormedRing B] [NormedAlgebra ℂ B] : TopologicalSpace (Id B) where
  IsOpen U := ∀ k : ℕ, IsOpen ((@kerS B _ _ k) ⁻¹' U)
  isOpen_univ := by intro k; simp
  isOpen_inter := by intro s t hs ht k; rw [preimage_inter]; exact (hs k).inter (ht k)
  isOpen_sUnion := by intro s hs k; rw [preimage_sUnion]; exact isOpen_iUnion fun u => isOpen_iUnion fun hu => hs u hu k
theorem tauInf_intersection (U : Set (Id B)) :
    @IsOpen (Id B) (tauInf B) U ↔ ∀ k, @IsOpen (Id B) (tauK B k) U := Iff.rfl
theorem kerS_continuous {k : ℕ} :
    @Continuous (S B k) (Id B) inferInstance (tauInf B) kerS := by
  rw [continuous_def]
  intro U hU
  exact hU k
/-- Basic compact avoidance set, source tau_c. -/
def avoid (C : Set B) : Set (Id B) := {I | Disjoint I.val C}
def tauC (B : Type) [NormedRing B] [NormedAlgebra ℂ B] : TopologicalSpace (Id B) where
  IsOpen U := ∀ I ∈ U, ∃ C : Set B, IsCompact C ∧ I∈avoid C ∧ avoid C ⊆ U
  isOpen_univ := by intro I hI; exact ⟨∅,isCompact_empty,by simp [avoid],subset_univ _⟩
  isOpen_inter := by
    intro s t hs ht I hI
    obtain ⟨C,hC,hIC,hCs⟩ := hs I hI.1
    obtain ⟨D,hD,hID,hDt⟩ := ht I hI.2
    exact ⟨C∪D,hC.union hD,disjoint_union_right.mpr ⟨hIC,hID⟩,
      fun J hJ => ⟨hCs (disjoint_union_right.mp hJ).1,hDt (disjoint_union_right.mp hJ).2⟩⟩
  isOpen_sUnion := by
    intro S hS I hI
    obtain ⟨s,hs,hIs⟩ := mem_sUnion.mp hI
    obtain ⟨C,hC,hIC,hCs⟩ := hS s hs I hIs
    exact ⟨C,hC,hIC,hCs.trans (subset_sUnion_of_mem hs)⟩
theorem avoid_openC {C : Set B} (hC : IsCompact C) : @IsOpen (Id B) (tauC B) (avoid C) :=
  fun I hI => ⟨C,hC,hI,subset_rfl⟩
theorem avoid_inter (C D : Set B) : avoid (C∪D)=avoid C ∩ avoid D := by
  ext I; simp [avoid,disjoint_union_right]
end
end Beckhoff
