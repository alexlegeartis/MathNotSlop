import Asymptotic
import Normalize
import Realize
noncomputable section
open Filter Topology Set
open scoped Classical
namespace DS
universe u

def LatticeUniversal (c : ℝ) : Prop :=
  ∀ (L : Type) [Fintype L] [DistribLattice L] [OrderBot L],latGood L c

theorem universal_iff_poset {c : ℝ} (hc : 0<c) :
    LatticeUniversal c ↔ PosetUniversal (Real.sqrt c) := by
  constructor
  · intro H α _ _
    let L := LowerSet α
    letI : Fintype L := Fintype.ofEquiv ↥(ideals α) (lowerEquiv α).symm
    have E : α ≃o JI L := OrderIso.supIrredLowerSet
    have h := (lat_good_iff L hc).mp (H L)
    rwa [←score_equiv (Real.sqrt c) E,←Fintype.card_congr E.toEquiv] at h
  · intro H L _ _ _
    exact (lat_good_iff L hc).mpr (H (JI L))

theorem duffus_sands_sharp : ∃ q : ℝ, 1<q ∧ pol q=0 ∧
    (∀ p : ℝ,1<p → pol p=0 → p=q) ∧
    ∀ c : ℝ,1<c → (LatticeUniversal c ↔ q^2≤c) := by
  obtain ⟨q,hq,hroot⟩ := root_exists
  have hq1 : 1<q := by unfold p1 at hq; linarith
  refine ⟨q,hq1,hroot,fun p hp he=>root_unique hp hq1 he hroot,?_⟩
  intro c hc
  rw [universal_iff_poset (by linarith : 0<c),poset_optimal hq hroot (sqrt_gt_one hc)]
  exact Real.le_sqrt (by linarith : 0≤q) (by linarith : 0≤c)

theorem duffus_sands_sufficient (L : Type u) [Fintype L] [DistribLattice L] [OrderBot L]
    {q c : ℝ} (hq : p1<q) (hr : pol q=0) (hc : q^2≤c) : latGood L c := by
  have hq1 : 1<q := by unfold p1 at hq; linarith
  have hc0 : 0<c := by nlinarith
  apply (lat_good_iff L hc0).mpr
  exact score_transfer hq1 ((Real.le_sqrt (by linarith : 0≤q) hc0.le).mpr hc)
    (sharp_at_root q hq hr (JI L)).1

theorem duffus_sands_equality (L : Type u) [Fintype L] [DistribLattice L] [OrderBot L]
    {q : ℝ} (hq : p1<q) (hr : pol q=0) :
    latRaw L (q^2)=(Fintype.card (JI L):ℝ)*(q^2)^((Fintype.card L:ℝ)/2) ↔
    Anti (JI L) ∨ Star (JI L) := by
  have hp : 0<q := by unfold p1 at hq; linarith
  rw [lat_eq_iff L (pow_pos hp _),Real.sqrt_sq hp.le]
  exact (sharp_at_root q hq hr (JI L)).2

def antiPowerset {α : Type*} [PartialOrder α] (h : Anti α) :
    LowerSet α ≃o Set α where
  toFun s := (s : Set α)
  invFun s := ⟨s, by
    intro x y hxy hy
    rw [h y x hxy]
    exact hy⟩
  left_inv s := by apply SetLike.ext; intro x; rfl
  right_inv s := rfl
  map_rel_iff' := by intro s t; rfl

def booleanOfAnti {L : Type*} [DistribLattice L] [Fintype L] [OrderBot L]
    (h : Anti (JI L)) : L ≃o Set (JI L) :=
  OrderIso.lowerSetSupIrred.trans (antiPowerset h)

theorem boolean_anti (L : Type u) [BooleanAlgebra L] : Anti (JI L) := by
  intro a b hab
  change a.val≤b.val at hab
  have H := sup_inf_inf_compl (x:=b.val) (y:=a.val)
  rw [inf_eq_right.mpr hab] at H
  rcases b.property.2 H with he|he
  · exact Subtype.ext he
  · have hbcomp : b.val≤a.valᶜ := by rw [←he]; exact inf_le_right
    have H' := inf_eq_left.mpr (hab.trans hbcomp)
    rw [inf_compl_eq_bot'] at H'
    exact (a.property.ne_bot H'.symm).elim

theorem star_lattice_nine (L : Type u) [Fintype L] [DistribLattice L] [OrderBot L]
    (h : Star (JI L)) : Fintype.card L=9 := by
  rw [lat_count,full_N (star_chain h) (star_full h),h.1,h.2.1]
  norm_num

theorem duffus_sands_eventual (c : ℝ) (hc : 1<c) :
    ∃ C : ℕ,∀ (L : Type u) [Fintype L] [DistribLattice L] [OrderBot L],
      C≤Fintype.card L → latGood L c := by
  obtain ⟨C,h⟩ := eventual_poset (Real.sqrt c) (sqrt_gt_one hc)
  refine ⟨C,?_⟩
  intro L _ _ _ hN
  apply (lat_good_iff L (zero_lt_one.trans hc)).mpr
  exact h (JI L) (lat_count (L:=L) ▸ hN)

def latBases (n : ℕ) : Set ℝ :=
  {c | 1<c ∧ ∀ (L : Type) [Fintype L] [DistribLattice L] [OrderBot L], Fintype.card (JI L)=n → latGood L c}

theorem latBases_eq (n : ℕ) : latBases n=bases n := by
  ext c
  change (1<c ∧ _) ↔ (1<c ∧ _)
  constructor
  · rintro ⟨hc,h⟩
    refine ⟨hc,?_⟩
    intro α _ _ hn
    let L := LowerSet α
    letI : Fintype L := Fintype.ofEquiv ↥(ideals α) (lowerEquiv α).symm
    have E : α ≃o JI L := OrderIso.supIrredLowerSet
    have hcard := Fintype.card_congr E.toEquiv
    have h' := (lat_good_iff L (zero_lt_one.trans hc)).mp (h L (hcard.symm.trans hn))
    rw [←score_equiv (Real.sqrt c) E,←hcard,hn] at h'
    exact h'
  · rintro ⟨hc,h⟩
    refine ⟨hc,?_⟩
    intro L _ _ _ hn
    apply (lat_good_iff L (zero_lt_one.trans hc)).mpr
    rw [hn]; exact h (JI L) hn

def latBest (n : ℕ) : ℝ := sInf (latBases n)

theorem latBest_eq (n : ℕ) : latBest n=cBest n := by unfold latBest cBest; rw [latBases_eq]
theorem duffus_sands_size_upper {n : ℕ} (hn : 2≤n) :
    latBest n≤(n:ℝ)^(2/((n:ℝ)-1)) := by rw [latBest_eq]; exact best_upper hn
theorem duffus_sands_best_asymptotic :
    Tendsto (fun n : ℕ=>Real.log (latBest n)/(2*Real.log n/n)) atTop (𝓝 1) := by
  simpa only [latBest_eq] using best_log_asymptotic

#print axioms duffus_sands_sharp
#print axioms duffus_sands_equality
#print axioms duffus_sands_sufficient
#print axioms booleanOfAnti
#print axioms boolean_anti
#print axioms star_lattice_nine
#print axioms duffus_sands_eventual
#print axioms duffus_sands_size_upper
#print axioms duffus_sands_best_asymptotic
#print axioms latBases_eq
#print axioms universal_iff_poset
#print axioms sharp_at_root
#print axioms poset_optimal
#print axioms size_conditional
#print axioms root_unique
#print axioms best_lower_eventual
#print axioms best_log_asymptotic
end DS
