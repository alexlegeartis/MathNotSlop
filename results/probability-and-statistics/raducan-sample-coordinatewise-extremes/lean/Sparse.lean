import SourceScope
import Mathlib.Analysis.SpecialFunctions.Sqrt
namespace RRRZ
noncomputable section
open MeasureTheory Set Function Filter
open scoped ENNReal Topology
local instance (p : Prop) : Decidable p := Classical.propDecidable p
def rawMass (k : ℕ) : ℝ≥0∞ := half^(3^(k+1))
def normalizer := ∑' k : ℕ, rawMass k
def sparseWeight (k : ℕ) := normalizer⁻¹*rawMass k
def sparseLaw : Measure ℝ := Measure.sum (fun k : ℕ => sparseWeight k • Measure.dirac ((k:ℝ)+1))
lemma exp3_ge (k : ℕ) : k+1≤3^k := by
  induction k with
  | zero => norm_num
  | succ k ih => rw [pow_succ]; omega
lemma raw_pos (k : ℕ) : 0<rawMass k := ENNReal.pow_pos half_pos _
lemma raw_le (k : ℕ) : rawMass k≤half^(k+1) :=
  pow_le_pow_of_le_one bot_le (by norm_num [half]) (show k+1≤3^(k+1) by have h:=exp3_ge (k+1); omega)
lemma normalizer_bounds : half^3≤normalizer ∧ normalizer≤1 := by
  constructor
  · have H := ENNReal.le_tsum (f:=rawMass) 0
    simpa [rawMass,normalizer] using H
  · unfold normalizer
    apply (ENNReal.tsum_le_tsum raw_le).trans
    simp_rw [pow_succ]
    rw [ENNReal.tsum_mul_right]
    unfold half
    rw [ENNReal.tsum_geometric_two]
    norm_num
lemma norm_pos : 0<normalizer := (ENNReal.pow_pos half_pos 3).trans_le normalizer_bounds.1
lemma norm_fin : normalizer≠∞ := ne_of_lt (normalizer_bounds.2.trans_lt ENNReal.one_lt_top)
lemma sparseWeight_pos (k : ℕ) : 0<sparseWeight k :=
  ENNReal.mul_pos (ne_of_gt (ENNReal.inv_pos.mpr norm_fin)) (ne_of_gt (raw_pos k))
instance sparseProb : IsProbabilityMeasure sparseLaw where
  measure_univ := by
    unfold sparseLaw
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [Measure.smul_apply,Measure.dirac_apply_of_mem (mem_univ _),smul_eq_mul,mul_one,sparseWeight]
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.inv_mul_cancel (ne_of_gt norm_pos) norm_fin

lemma sparse_atom_mass (k : ℕ) : sparseLaw {(k:ℝ)+1}=sparseWeight k := by
  unfold sparseLaw
  rw [Measure.sum_apply _ (measurableSet_singleton _)]
  rw [tsum_eq_single k]
  · simp
  · intro j hj
    have H : (j:ℝ)+1≠(k:ℝ)+1 := by
      intro he
      apply hj
      have E : (j:ℝ)=(k:ℝ) := by linarith
      exact_mod_cast E
    simp [Measure.smul_apply,Measure.dirac_apply' _ (measurableSet_singleton _),H]
lemma raw_geometric_step (k : ℕ) : rawMass (k+1) = rawMass k^3 := by
  simp [rawMass,pow_succ (3:ℕ),pow_mul]
lemma raw_le_half (k : ℕ) : rawMass k≤half := by
  apply (raw_le k).trans
  simpa only [pow_one] using (pow_le_pow_of_le_one (a:=half) bot_le (by norm_num [half]) (show 1≤k+1 by omega))
lemma raw_half_step (k : ℕ) : rawMass (k+1)≤rawMass k*half := by
  rw [raw_geometric_step,pow_succ',show (rawMass k)^2 = rawMass k*rawMass k by ring]
  have H : rawMass k*rawMass k ≤ half := by
    calc
      _ ≤ half*half := by gcongr; exact raw_le_half k; exact raw_le_half k
      _ ≤ _ := by
        calc
          _ ≤ half*1 := by gcongr; norm_num [half]
          _ = _ := mul_one _
  gcongr
lemma raw_tail_term (k j : ℕ) : rawMass (k+1+j) ≤ rawMass (k+1)*half^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show k+1+(j+1)=k+1+j+1 by omega,pow_succ]
    exact (raw_half_step (k+1+j)).trans (by rw [←mul_assoc]; gcongr)

lemma tail_bound_sparse (k : ℕ) :
    sparseLaw (Ioi ((k:ℝ)+1)) ≤ normalizer⁻¹*(rawMass k^3*2) := by
  unfold sparseLaw
  rw [Measure.sum_apply _ measurableSet_Ioi]
  have E (j : ℕ) : (sparseWeight j • Measure.dirac ((j:ℝ)+1)) (Ioi ((k:ℝ)+1)) =
      if k<j then sparseWeight j else 0 := by
    by_cases h : k<j
    · have h' : (k:ℝ)+1<(j:ℝ)+1 := by
        have H : (k:ℝ)<(j:ℝ) := by exact_mod_cast h
        linarith
      rw [if_pos h,Measure.smul_apply,Measure.dirac_apply_of_mem (show (j:ℝ)+1∈Ioi ((k:ℝ)+1) from h')]; simp
    · have h' : ¬(k:ℝ)+1<(j:ℝ)+1 := by
        intro H
        apply h
        have E : (k:ℝ)<(j:ℝ) := by linarith
        exact_mod_cast E
      rw [if_neg h,Measure.smul_apply,Measure.dirac_apply' _ measurableSet_Ioi]
      simp [h']
  simp_rw [E]
  let e : ℕ ≃ {j : ℕ // k<j} := {
    toFun := fun j=>⟨k+1+j,by omega⟩
    invFun := fun j=>j.val-(k+1)
    left_inv := fun j=>by simp
    right_inv := fun j=>by apply Subtype.ext; have H:=j.property; dsimp; omega }
  have H : (∑' j : ℕ, if k<j then sparseWeight j else 0) = ∑' j : {j : ℕ // k<j}, sparseWeight j := by
    calc
      _ = ∑' j : ℕ, ({j : ℕ | k<j}:Set ℕ).indicator sparseWeight j := by
        apply tsum_congr; intro j; by_cases hj : k<j <;> simp [hj,Set.indicator]
      _ = _ := (tsum_subtype ({j : ℕ | k<j}) sparseWeight).symm
  rw [H,← e.tsum_eq]
  change (∑' j : ℕ, sparseWeight (k+1+j)) ≤ _
  simp_rw [sparseWeight]
  rw [ENNReal.tsum_mul_left]
  gcongr
  calc
    _ ≤ ∑' j : ℕ,rawMass (k+1)*half^j := ENNReal.tsum_le_tsum (raw_tail_term k)
    _ = _ := by
      rw [ENNReal.tsum_mul_left,raw_geometric_step]
      unfold half; rw [ENNReal.tsum_geometric_two]

lemma real_norm_bounds : 1≤normalizer⁻¹.toReal ∧ normalizer⁻¹.toReal≤8 := by
  have H1 := ENNReal.toReal_mono norm_fin normalizer_bounds.1
  have H2 := ENNReal.toReal_mono ENNReal.one_ne_top normalizer_bounds.2
  have hc : 0<normalizer.toReal := ENNReal.toReal_pos (ne_of_gt norm_pos) norm_fin
  have he : (half^3).toReal=(1/8:ℝ) := by norm_num [half,ENNReal.toReal_inv,ENNReal.toReal_pow]
  rw [he] at H1
  rw [ENNReal.toReal_one] at H2
  rw [ENNReal.toReal_inv]
  constructor
  · exact (one_le_inv₀ hc).2 H2
  · rw [←one_div]; exact (div_le_iff₀ hc).2 (by linarith)
def realRaw (k : ℕ) : ℝ := ((1:ℝ)/2)^(3^(k+1))
lemma real_raw_eq (k : ℕ) : (rawMass k).toReal=realRaw k := by
  simp [rawMass,half,realRaw,ENNReal.toReal_pow,ENNReal.toReal_inv,one_div]
lemma sparse_mass_lower (k : ℕ) : realRaw k ≤ sparseLaw.real {(k:ℝ)+1} := by
  rw [Measure.real,sparse_atom_mass,sparseWeight,ENNReal.toReal_mul,real_raw_eq]
  exact le_mul_of_one_le_left (by unfold realRaw; positivity) real_norm_bounds.1
lemma sparse_tail_real (k : ℕ) : exceed sparseLaw ((k:ℝ)+1)≤16*(realRaw k)^3 := by
  unfold exceed Measure.real
  have hfin : normalizer⁻¹*(rawMass k^3*2)≠∞ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (ne_of_gt norm_pos))
      (ENNReal.mul_ne_top (ENNReal.pow_ne_top (show rawMass k≠∞ from ENNReal.pow_ne_top half_top)) (by norm_num))
  apply (ENNReal.toReal_mono hfin (tail_bound_sparse k)).trans
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_pow,real_raw_eq,ENNReal.toReal_ofNat]
  nlinarith [mul_le_mul_of_nonneg_right real_norm_bounds.2 (show 0≤(realRaw k)^3*2 by unfold realRaw; positivity)]
lemma sparse_no_endpoint : ¬ endpointAtom sparseLaw := by
  rintro ⟨a,ha,_⟩
  obtain ⟨k,hk⟩ := exists_nat_gt a
  have H : 0<sparseLaw {(k:ℝ)+1} := by rw [sparse_atom_mass]; exact sparseWeight_pos k
  have H' : sparseLaw (Ioi a)=0 := (tail_zero_iff_cdf_one sparseLaw a).2 ha
  exact (not_lt_of_ge ((measure_mono (singleton_subset_iff.mpr (show a<(k:ℝ)+1 by linarith))).trans H'.le)) H

variable (m : Measure ℝ) [IsProbabilityMeasure m]
def pairLeader (n : ℕ) := (iid (m.prod m) n).real (win (prodRel (fun x y : ℝ=>x≤y) (fun x y : ℝ=>x≤y)) n)
lemma point_sample_lower (a : ℝ) (n : ℕ) :
    1-2*(n:ℝ)*exceed m a - Real.exp (-(n:ℝ)*(m.real {a})^2) ≤ pairLeader m n := by
  let A : Set (Fin n→ℝ×ℝ) := Set.pi univ (fun _=>Iic a ×ˢ Iic a)
  let B : Set (Fin n→ℝ×ℝ) := (Set.pi univ (fun _=>({(a,a)}:Set (ℝ×ℝ))ᶜ))ᶜ
  have hA : MeasurableSet A := MeasurableSet.univ_pi (fun _=>measurableSet_Iic.prod measurableSet_Iic)
  have hB : MeasurableSet B := (MeasurableSet.univ_pi (fun _=>(measurableSet_singleton (a,a)).compl)).compl
  have hAB : A∩B ⊆ win (prodRel (fun x y : ℝ=>x≤y) (fun x y : ℝ=>x≤y)) n := by
    intro z hz
    have h : ∃ i,z i=(a,a) := by
      by_contra hn
      push_neg at hn
      exact hz.2 (fun i _=>hn i)
    obtain ⟨i,hi⟩ := h
    exact mem_iUnion.mpr ⟨i,fun j _=>by rw [hi]; exact hz.1 j (mem_univ j)⟩
  have MA : (iid (m.prod m) n).real A = ((1-exceed m a)^2)^n := by
    unfold A iid Measure.real
    rw [Measure.pi_pi]
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,ENNReal.toReal_pow]
    rw [← Measure.real,measureReal_prod_prod,← scalarCdf,exceed_cdf,pow_two]
  have MB : (iid (m.prod m) n).real B = 1-(1-(m.real {a})^2)^n := by
    unfold B
    rw [measureReal_compl (MeasurableSet.univ_pi (fun _=>(measurableSet_singleton (a,a)).compl)),probReal_univ]
    congr 1
    unfold iid Measure.real
    rw [Measure.pi_pi]
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,ENNReal.toReal_pow]
    rw [←Measure.real,measureReal_compl (measurableSet_singleton (a,a)),probReal_univ]
    rw [show ({(a,a)}:Set (ℝ×ℝ))=({a}:Set ℝ)×ˢ{a} by ext z; simp,measureReal_prod_prod,pow_two]
    rfl
  have H := measureReal_union_add_inter (μ:=iid (m.prod m) n) (s:=A) (t:=B) hB
  have H1 : (iid (m.prod m) n).real (A∪B) ≤ 1 := measureReal_le_one
  have H2 := measureReal_mono (μ:=iid (m.prod m) n) hAB
  rw [MA,MB] at H
  have HLB : 1-2*(n:ℝ)*exceed m a ≤ ((1-exceed m a)^2)^n := by
    have HB := one_add_mul_sub_le_pow (a:=(1-exceed m a)^2) (by nlinarith [sq_nonneg (1-exceed m a)]) n
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (sq_nonneg (exceed m a))]
  have Hatom : (m.real {a})^2≤1 := pow_le_one₀ measureReal_nonneg measureReal_le_one
  have HU := pow_exp Hatom n
  unfold pairLeader
  linarith

def pmass (k : ℕ) : ℝ := sparseLaw.real {(k:ℝ)+1}
def sparseN (k : ℕ) : ℕ := ⌊1/((pmass k)^2*Real.sqrt (pmass k))⌋₊
lemma pmass_pos (k : ℕ) : 0<pmass k :=
  (show 0<realRaw k by unfold realRaw; positivity).trans_le (sparse_mass_lower k)
lemma pmass_le_one (k : ℕ) : pmass k≤1 := measureReal_le_one
lemma pmass_upper (k : ℕ) : pmass k≤8*realRaw k := by
  rw [pmass,Measure.real,sparse_atom_mass,sparseWeight,ENNReal.toReal_mul,real_raw_eq]
  exact mul_le_mul_of_nonneg_right real_norm_bounds.2 (by unfold realRaw; positivity)
lemma pmass_tend : Tendsto pmass atTop (𝓝 0) := by
  have he : Tendsto (fun k : ℕ=>3^(k+1)) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    exact eventually_atTop.2 ⟨b,fun k hk=>by have H:=exp3_ge (k+1); omega⟩
  have H := (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0≤(1:ℝ)/2 by norm_num) (by norm_num : (1:ℝ)/2<1)).comp he
  have H' : Tendsto (fun k=>8*realRaw k) atTop (𝓝 0) := by simpa [realRaw] using H.const_mul 8
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds H'
    (fun k=>(pmass_pos k).le) pmass_upper
lemma sqrt_p_tend : Tendsto (fun k=>Real.sqrt (pmass k)) atTop (𝓝 0) := by
  simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp pmass_tend
lemma sparseN_prod_bounds (k : ℕ) :
    1/Real.sqrt (pmass k)-1 ≤ (sparseN k:ℝ)*(pmass k)^2 ∧
      (sparseN k:ℝ)*(pmass k)^3 ≤ Real.sqrt (pmass k) := by
  let p:=pmass k
  let s:=Real.sqrt p
  let x:=1/(p^2*s)
  have hp : 0<p := pmass_pos k
  have hp1 : p≤1 := pmass_le_one k
  have hs : 0<s := Real.sqrt_pos.2 hp
  have hsq : s^2=p := Real.sq_sqrt hp.le
  have hx : 0<x := by dsimp [x]; positivity
  have hfloor : (sparseN k:ℝ)≤x := Nat.floor_le hx.le
  have hfloor' : x<(sparseN k:ℝ)+1 := Nat.lt_floor_add_one _
  have E1 : x*p^2=1/s := by dsimp [x]; field_simp
  have E2 : x*p^3=s := by
    dsimp [x]
    field_simp
    nlinarith [hsq]
  have H1 := mul_le_mul_of_nonneg_right hfloor'.le (sq_nonneg p)
  rw [E1,add_mul,one_mul] at H1
  have H2 : p^2≤1 := pow_le_one₀ hp.le hp1
  have H3 := mul_le_mul_of_nonneg_right hfloor (pow_nonneg hp.le 3)
  rw [E2] at H3
  exact ⟨by linarith,H3⟩
lemma sparseN_sq_tend : Tendsto (fun k => (sparseN k:ℝ)*(pmass k)^2) atTop atTop := by
  have Hs : Tendsto (fun k=>Real.sqrt (pmass k)) atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.2 ⟨sqrt_p_tend,Eventually.of_forall (fun k=>Real.sqrt_pos.2 (pmass_pos k))⟩
  have Hinv := tendsto_inv_nhdsGT_zero.comp Hs
  apply tendsto_atTop.2
  intro b
  have H := (tendsto_atTop.1 Hinv) (b+1)
  filter_upwards [H] with k hk
  have HH := (sparseN_prod_bounds k).1
  rw [one_div] at HH
  change b+1≤(Real.sqrt (pmass k))⁻¹ at hk
  linarith
lemma sparseN_tend : Tendsto sparseN atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [(tendsto_atTop.1 sparseN_sq_tend) (b:ℝ)] with k hk
  have H : (pmass k)^2≤1 := pow_le_one₀ (pmass_pos k).le (pmass_le_one k)
  have h : (b:ℝ)≤(sparseN k:ℝ) := hk.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) H)
  exact_mod_cast h
theorem sparse_limsup : Tendsto (fun k => pairLeader sparseLaw (sparseN k)) atTop (𝓝 1) := by
  have h3 := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp sparseN_sq_tend)
  have hL : Tendsto (fun k : ℕ => 1-32*Real.sqrt (pmass k)-Real.exp (-(sparseN k:ℝ)*(pmass k)^2)) atTop (𝓝 1) := by
    simpa [Function.comp_def,neg_mul] using ((show Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) from tendsto_const_nhds).sub (sqrt_p_tend.const_mul 32)).sub h3
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hL tendsto_const_nhds
  · intro k
    have H := point_sample_lower sparseLaw ((k:ℝ)+1) (sparseN k)
    have h := sparse_tail_real k
    have hp := sparse_mass_lower k
    have hnn : 0≤(sparseN k:ℝ) := by positivity
    have Hcube : (realRaw k)^3≤(pmass k)^3 :=
      pow_le_pow_left₀ (show 0≤realRaw k by unfold realRaw; positivity) hp 3
    have h' : exceed sparseLaw ((k:ℝ)+1)≤16*(pmass k)^3 := h.trans (by linarith)
    have H1 : 2*(sparseN k:ℝ)*exceed sparseLaw ((k:ℝ)+1) ≤ 32*Real.sqrt (pmass k) := by
      nlinarith [mul_le_mul_of_nonneg_left h' hnn,(sparseN_prod_bounds k).2]
    change 1-2*(sparseN k:ℝ)*exceed sparseLaw ((k:ℝ)+1)-Real.exp (-(sparseN k:ℝ)*(pmass k)^2) ≤ _ at H
    linarith
  · intro k; exact measureReal_le_one
theorem sparse_lower_zero : ¬PositiveLower (pairLeader sparseLaw) :=
  two_no_leader sparseLaw sparseLaw sparse_no_endpoint sparse_no_endpoint
end
end RRRZ
#print axioms RRRZ.sparse_limsup
#print axioms RRRZ.sparse_lower_zero
