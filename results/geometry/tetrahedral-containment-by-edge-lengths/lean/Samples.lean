module
public import Projection
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Topology.Algebra.Polynomial
@[expose] public section
open scoped BigOperators
open Finset Polynomial Set
namespace TetraGeom

def SameSign (a b : ℝ) : Prop := (a≤0 ↔ b≤0) ∧ (0≤a ↔ 0≤b)
theorem sameSign_refl (a : ℝ) : SameSign a a := ⟨Iff.rfl,Iff.rfl⟩
theorem sameSign_symm {a b : ℝ} (h : SameSign a b) : SameSign b a := ⟨h.1.symm,h.2.symm⟩
theorem sameSign_trans {a b c : ℝ} (h : SameSign a b) (g : SameSign b c) :
    SameSign a c := ⟨h.1.trans g.1,h.2.trans g.2⟩
theorem sameSign_mul {a b c d : ℝ} (h : SameSign a b) (g : SameSign c d) :
    SameSign (a*c) (b*d) := by
  constructor
  · rw [mul_nonpos_iff,mul_nonpos_iff,h.1,h.2,g.1,g.2]
  · rw [mul_nonneg_iff,mul_nonneg_iff,h.1,h.2,g.1,g.2]
theorem sameSign_pow {a b : ℝ} (h : SameSign a b) (k : ℕ) :
    SameSign (a^k) (b^k) := by
  induction k with
  | zero => simp [sameSign_refl]
  | succ k ih => simpa only [pow_succ] using sameSign_mul ih h
theorem sameSign_prod {ι : Type*} (F : Finset ι) (a b : ι→ℝ)
    (h : ∀ i∈F,SameSign (a i) (b i)) :
    SameSign (∏ i∈F,a i) (∏ i∈F,b i) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp [sameSign_refl]
  | @insert i F hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi]
    exact sameSign_mul (h i (mem_insert_self _ _)) (ih fun j hj=>h j (mem_insert_of_mem hj))

theorem sameSign_nozero {S : Set ℝ} (hS : IsPreconnected S)
    {f : ℝ→ℝ} (hf : ContinuousOn f S) (hn : ∀ x∈S,f x≠0)
    {x y : ℝ} (hx : x∈S) (hy : y∈S) : SameSign (f x) (f y) := by
  have hxy : ¬(f x≤0 ∧ 0≤f y) := by
    rintro ⟨h1,h2⟩
    obtain ⟨z,hz,h0⟩ := hS.intermediate_value hx hy hf (show (0:ℝ)∈Icc (f x) (f y) from ⟨h1,h2⟩)
    exact hn z hz h0
  have hyx : ¬(f y≤0 ∧ 0≤f x) := by
    rintro ⟨h1,h2⟩
    obtain ⟨z,hz,h0⟩ := hS.intermediate_value hy hx hf (show (0:ℝ)∈Icc (f y) (f x) from ⟨h1,h2⟩)
    exact hn z hz h0
  unfold SameSign
  constructor <;> constructor <;> intro hh
  · by_contra! h
    exact hxy ⟨hh,h.le⟩
  · by_contra! h
    exact hyx ⟨hh,h.le⟩
  · by_contra! h
    exact hyx ⟨h.le,hh⟩
  · by_contra! h
    exact hxy ⟨h.le,hh⟩

noncomputable def events (F : Finset RP) : Finset ℝ := by
  classical
  exact {-1,1} ∪ (F.biUnion (fun p=>p.roots.toFinset)).filter (fun x=>-1≤x ∧ x≤1)

theorem endpoints_mem (F : Finset RP) : (-1:ℝ)∈events F ∧ (1:ℝ)∈events F := by
  classical
  simp [events]
theorem events_bounds (F : Finset RP) {x : ℝ} (hx : x∈events F) : x∈Icc (-1:ℝ) 1 := by
  classical
  simp only [events,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,
    Finset.mem_filter] at hx
  rcases hx with (rfl|rfl)|⟨_,h⟩
  · norm_num
  · norm_num
  · exact h

theorem root_mem (F : Finset RP) {p : RP} (hp : p∈F) (hn : p≠0)
    {x : ℝ} (hx : x∈Icc (-1:ℝ) 1) (hz : p.eval x=0) : x∈events F := by
  classical
  unfold events
  apply Finset.mem_union_right
  rw [Finset.mem_filter,Finset.mem_biUnion]
  exact ⟨⟨p,hp,Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hn).mpr hz)⟩,hx⟩

def consecutive (S : Finset ℝ) (a b : ℝ) : Prop :=
  a<b ∧ ∀ z∈S, ¬(a<z ∧ z<b)

noncomputable def samples (S : Finset ℝ) : Finset ℝ := by
  classical
  exact S ∪ ((S ×ˢ S).filter (fun ab=>consecutive S ab.1 ab.2)).image
    (fun ab=>(ab.1+ab.2)/2)

theorem event_sample (S : Finset ℝ) {x : ℝ} (hx : x∈S) : x∈samples S := by
  classical
  exact Finset.mem_union_left _ hx

theorem midpoint_sample (S : Finset ℝ) {a b : ℝ} (ha : a∈S) (hb : b∈S)
    (h : consecutive S a b) : (a+b)/2∈samples S := by
  classical
  apply Finset.mem_union_right
  exact Finset.mem_image.mpr ⟨(a,b),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha,hb⟩,h⟩,rfl⟩

theorem samples_bounds (F : Finset RP) {x : ℝ} (hx : x∈samples (events F)) :
    x∈Icc (-1:ℝ) 1 := by
  classical
  unfold samples at hx
  rcases Finset.mem_union.mp hx with hx|hx
  · exact events_bounds F hx
  · obtain ⟨ab,hab,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hab).1
    have ha' := events_bounds F ha
    have hb' := events_bounds F hb
    exact ⟨by linarith [ha'.1,hb'.1],by linarith [ha'.2,hb'.2]⟩

theorem bracket (F : Finset RP) {x : ℝ} (hx : x∈Icc (-1:ℝ) 1)
    (hn : x∉events F) :
    ∃ a b, a∈events F ∧ b∈events F ∧ x∈Ioo a b ∧ consecutive (events F) a b := by
  classical
  let L := (events F).filter (·<x)
  let R := (events F).filter (x<·)
  have hl : (-1:ℝ)<x := lt_of_le_of_ne hx.1 (fun h=>hn (h ▸ (endpoints_mem F).1))
  have hr : x<1 := lt_of_le_of_ne hx.2 (fun h=>hn (h.symm ▸ (endpoints_mem F).2))
  have hL : L.Nonempty := ⟨-1,Finset.mem_filter.mpr ⟨(endpoints_mem F).1,hl⟩⟩
  have hR : R.Nonempty := ⟨1,Finset.mem_filter.mpr ⟨(endpoints_mem F).2,hr⟩⟩
  let a := L.max' hL
  let b := R.min' hR
  have ha := Finset.mem_filter.mp (L.max'_mem hL)
  have hb := Finset.mem_filter.mp (R.min'_mem hR)
  refine ⟨a,b,ha.1,hb.1,⟨ha.2,hb.2⟩,lt_trans ha.2 hb.2,?_⟩
  intro z hz h
  rcases lt_trichotomy z x with hlt|heq|hgt
  · have hh := L.le_max' z (Finset.mem_filter.mpr ⟨hz,hlt⟩)
    exact (not_lt_of_ge hh) h.1
  · exact hn (heq ▸ hz)
  · have hh := R.min'_le z (Finset.mem_filter.mpr ⟨hz,hgt⟩)
    exact (not_lt_of_ge hh) h.2

theorem no_event_root (F : Finset RP) {a b : ℝ} (ha : a∈events F)
    (hb : b∈events F) (hc : consecutive (events F) a b)
    {p : RP} (hp : p∈F) (hn : p≠0) {z : ℝ} (hz : z∈Ioo a b) : p.eval z≠0 := by
  intro h
  have ha' := events_bounds F ha
  have hb' := events_bounds F hb
  have hzb : z∈Icc (-1:ℝ) 1 := ⟨ha'.1.trans hz.1.le,hz.2.le.trans hb'.2⟩
  exact hc.2 z (root_mem F hp hn hzb h) hz

theorem sample_univariate (F : Finset RP) {x : ℝ} (hx : x∈Icc (-1:ℝ) 1) :
    ∃ y∈samples (events F),∀ p∈F,SameSign (p.eval x) (p.eval y) := by
  classical
  by_cases hn : x∈events F
  · exact ⟨x,event_sample _ hn,fun p _=>sameSign_refl _⟩
  · obtain ⟨a,b,ha,hb,hx',hc⟩ := bracket F hx hn
    let y:ℝ := (a+b)/2
    have hy : y∈Ioo a b := ⟨by dsimp [y]; linarith [hc.1],by dsimp [y]; linarith [hc.1]⟩
    refine ⟨y,midpoint_sample _ ha hb hc,?_⟩
    intro p hp
    by_cases h0 : p=0
    · simp [h0,sameSign_refl]
    · exact sameSign_nozero isPreconnected_Ioo p.continuousOn
        (fun z hz=>no_event_root F ha hb hc hp h0 hz) hx' hy

#print axioms TetraGeom.sample_univariate
#print axioms TetraGeom.bracket
end TetraGeom
