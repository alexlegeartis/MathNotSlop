import Lower
import PrefixBridge
import UpperBridge
namespace TriangleArea
open Set Filter Topology
noncomputable section
theorem log_extremal (H:HeilbronnInput) {e:ℝ} (he:0<e) (ht:e<1/2) :
    ∃ c:ℝ,0<c ∧ ∀ᶠ N:ℝ in atTop,c*Real.log N≤(extremal e N:ℝ) := by
  obtain ⟨c,hc,h⟩ := log_witness ht
  refine ⟨c,hc,?_⟩
  filter_upwards [h,eventually_ge_atTop (1:ℝ)] with N hN h1
  obtain ⟨n,hw,hn⟩ := hN
  exact hn.trans (by exact_mod_cast witness_le_extremal H he h1 hw)
theorem superlog_extremal (H:HeilbronnInput) {e:ℝ} (he:0<e) (ht:e<1/2) :
    ∃ γ c:ℝ,1<γ ∧ 0<c ∧ ∀ᶠ N:ℝ in atTop,
      c*(Real.log N/Real.log (Real.log N))^γ≤(extremal e N:ℝ) := by
  obtain ⟨γ,c,hγ,hc,h⟩ := superlog_witness he ht
  refine ⟨γ,c,hγ,hc,?_⟩
  filter_upwards [h,eventually_ge_atTop (1:ℝ)] with N hN h1
  obtain ⟨n,hw,hn⟩ := hN
  exact hn.trans (by exact_mod_cast witness_le_extremal H he h1 hw)
theorem seven_extremal (H:HeilbronnInput) {e:ℝ} (he:0<e) (ht:e<2/7) :
    ∃ c:ℝ,0<c ∧ ∀ᶠ N:ℝ in atTop,
      c*(Real.log N/Real.log (Real.log N))^(Real.log 7/Real.log 4)≤(extremal e N:ℝ) := by
  obtain ⟨c,hc,h⟩ := seven_witness he ht
  refine ⟨c,hc,?_⟩
  filter_upwards [h,eventually_ge_atTop (1:ℝ)] with N hN h1
  obtain ⟨n,hw,hn⟩ := hN
  exact hn.trans (by exact_mod_cast witness_le_extremal H he h1 hw)
theorem infinite_possible (e : ℝ) :
    (∃ P : ℕ→Pt, Function.Injective P ∧ Good e P) ↔ e<1/2 := by
  constructor
  · rintro ⟨P,hi,h⟩
    exact away_lt_half (h 0 1 2 (by decide) (by decide) (by decide))
  · exact infinite_answer
lemma witness_half_bound {e N : ℝ} {n : ℕ} (he : 1/2≤e) (hw : Witness e N n) : n≤2 := by
  obtain ⟨P,_,_,hg⟩ := hw
  by_contra hn
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  let k : Fin n := ⟨2,by omega⟩
  exact (not_lt_of_ge he) (away_lt_half (hg i j k (by simp [i,j]) (by simp [j,k]) (by simp [k,i])))
lemma witness_two (e : ℝ) {N : ℝ} (hN:1≤N) : Witness e N 2 := by
  let P : Fin 2→Pt := fun i=>((i.val:ℝ),0)
  refine ⟨P,?_,?_,?_⟩
  · intro i j h
    apply Fin.ext
    have H : (i.val:ℝ)=(j.val:ℝ) := congrArg Prod.fst h
    exact_mod_cast H
  · intro i
    apply (radius_le _).trans
    change |(i.val:ℝ)|+|(0:ℝ)|≤N
    rw [abs_of_nonneg (by positivity),abs_zero,add_zero]
    have H : (i.val:ℝ)≤1 := by exact_mod_cast (show i.val≤1 by omega)
    exact H.trans hN
  · intro i j k hij hjk hki
    have h1 : i.val≠j.val := fun h=>hij (Fin.ext h)
    have h2 : j.val≠k.val := fun h=>hjk (Fin.ext h)
    have h3 : k.val≠i.val := fun h=>hki (Fin.ext h)
    omega
theorem extremal_half {e N : ℝ} (he : 1/2≤e) (hN:1≤N) : extremal e N=2 := by
  have H (n : ℕ) (hn : n∈{k | Witness e N k}) : n≤2 := witness_half_bound he hn
  have Hb : BddAbove {k | Witness e N k} := ⟨2,H⟩
  exact le_antisymm (csSup_le ⟨2,witness_two e hN⟩ H) (le_csSup Hb (witness_two e hN))
/-- The original infinite existence question (unconditional); the finite
    lower construction itself is unconditional. CPZ supplies the stated
    independent upper bound and boundedness of the extremal cardinalities. -/
theorem source_answer (H:HeilbronnInput) {e:ℝ} (he:0<e) (ht:e<1/2) :
    (∃ P : ℕ→Pt,Function.Injective P ∧ Good e P) ∧
    (∃ γ c:ℝ,1<γ ∧ 0<c ∧ ∀ᶠ N:ℝ in atTop,
      c*(Real.log N/Real.log (Real.log N))^γ≤(extremal e N:ℝ)) ∧
    (∀ δ:ℝ,0<δ → ∃ K:ℝ,0<K ∧ ∀ N≥1,(extremal e N:ℝ)≤K*N^(12/7+δ)) ∧
    (∀ N≥1,Witness e N (extremal e N)) :=
  ⟨infinite_answer ht,superlog_extremal H he ht,
   fun δ hd=>extremal_upper H he hd,fun N hN=>extremal_mem H he hN⟩
end
end TriangleArea
#print axioms TriangleArea.nearest_iff
#print axioms TriangleArea.log_witness
#print axioms TriangleArea.log_extremal
#print axioms TriangleArea.extremal_half
#print axioms TriangleArea.infinite_answer
#print axioms TriangleArea.infinite_possible
#print axioms TriangleArea.good_sorted
#print axioms AreaScale.factor
#print axioms AreaScale.paleyRank
#print axioms AreaScale.paley_factors
#print axioms AreaScale.scalar_sep
#print axioms TriangleArea.encoded_pair
#print axioms TriangleArea.finite_at_radius
#print axioms TriangleArea.lower_witness_fixed
#print axioms TriangleArea.superlog_witness
#print axioms TriangleArea.seven_witness
#print axioms TriangleArea.gamma_seven_gt
#print axioms TriangleArea.extremal_upper
#print axioms TriangleArea.extremal_mem
#print axioms TriangleArea.source_answer
#print axioms TriangleArea.seven_extremal
