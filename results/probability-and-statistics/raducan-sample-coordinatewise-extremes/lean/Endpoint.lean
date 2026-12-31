import ProdSample
import Mathlib.MeasureTheory.Integral.DominatedConvergence
namespace RRRZ
noncomputable section
open MeasureTheory Set Function Filter
open scoped ENNReal Topology
local instance (p : Prop) : Decidable p := Classical.propDecidable p
variable (m : Measure ℝ) [IsProbabilityMeasure m]
def zeroTail := {a : ℝ | m (Ioi a)=0}
lemma zeroTail_up {a b : ℝ} (ha : a∈zeroTail m) (hab : a≤b) : b∈zeroTail m :=
  measure_mono_null (fun x hx => hab.trans_lt hx) ha
lemma zeroTail_bddBelow : BddBelow (zeroTail m) := by
  have H : ∃ b : ℝ, m (Ioi b)≠0 := by
    by_contra hn
    push_neg at hn
    have Hs : (⋃ q : ℚ, Ioi (q:ℝ)) = univ := by
      ext x; simp only [mem_iUnion,mem_Ioi,mem_univ,iff_true]
      obtain ⟨q,_,hq⟩ := exists_rat_btwn (show x-1<x by linarith)
      exact ⟨q,hq⟩
    have H0 : m (⋃ q : ℚ, Ioi (q:ℝ)) = 0 := measure_iUnion_null (fun q => hn q)
    rw [Hs,measure_univ] at H0
    exact one_ne_zero H0
  obtain ⟨b,hb⟩ := H
  refine ⟨b,?_⟩
  intro a ha
  by_contra h
  exact hb (zeroTail_up m ha (le_of_not_ge h))

lemma zeroTail_inf (h : (zeroTail m).Nonempty) :
    let a := sInf (zeroTail m)
    a∈zeroTail m ∧ ∀ x<a,x∉zeroTail m := by
  let a := sInf (zeroTail m)
  have hB := zeroTail_bddBelow m
  have hx (x : ℝ) (hx : a<x) : x∈zeroTail m := by
    obtain ⟨y,hy,hyx⟩ := exists_lt_of_csInf_lt h hx
    exact zeroTail_up m hy hyx.le
  have h0 : m (Ioi a)=0 := by
    have E : Ioi a = ⋃ q : ℚ, if a<(q:ℝ) then Ioi (q:ℝ) else ∅ := by
      ext x
      simp only [mem_Ioi,mem_iUnion]
      constructor
      · intro hh
        obtain ⟨q,hq1,hq2⟩ := exists_rat_btwn hh
        exact ⟨q,by simp [hq1,hq2]⟩
      · rintro ⟨q,hq⟩
        split_ifs at hq with h'
        · exact h'.trans hq
        · exact False.elim hq
    rw [E]
    apply measure_iUnion_null
    intro q; split_ifs with hq
    · exact hx _ hq
    · exact measure_empty
  exact ⟨h0,fun x hx' hmem => not_lt_of_ge (csInf_le hB hmem) hx'⟩

lemma tail_zero_iff_cdf_one (x : ℝ) : x∈zeroTail m ↔ m (Iic x)=1 := by
  have H := measure_add_measure_compl (μ:=m) (s:=Iic x) measurableSet_Iic
  rw [compl_Iic,measure_univ] at H
  change m (Ioi x)=0 ↔ m (Iic x)=1
  constructor
  · intro h; simpa [h] using H
  · intro h; rw [h] at H
    exact (ENNReal.add_right_inj (by norm_num : (1:ℝ≥0∞)≠∞)).mp (by simpa only [add_zero] using H)

lemma cdf_lt_ae (h : ¬ endpointAtom m) : ∀ᵐ x ∂m, scalarCdf m x < 1 := by
  have h0 (x : ℝ) (hx : x∉zeroTail m) : scalarCdf m x < 1 := by
    have H : 0<exceed m x := lt_of_le_of_ne measureReal_nonneg
      (Ne.symm (fun he => hx ((measureReal_eq_zero_iff).1 he)))
    rw [exceed_cdf]; linarith
  by_cases hA : (zeroTail m).Nonempty
  · let a := sInf (zeroTail m)
    obtain ⟨ha,hbelow⟩ := zeroTail_inf m hA
    have hsingle : m {a}=0 := by
      apply (measureReal_eq_zero_iff).1
      by_contra hn
      exact h ⟨a,(tail_zero_iff_cdf_one m a).1 ha,lt_of_le_of_ne measureReal_nonneg (Ne.symm hn)⟩
    have hIci : m (Ici a)=0 := by
      have E : Ici a = {a} ∪ Ioi a := by ext x; simp [le_iff_eq_or_lt,eq_comm]
      rw [E,measure_union_null_iff]
      exact ⟨hsingle,ha⟩
    have ae_lt : ∀ᵐ x ∂m,x<a := by rw [ae_iff]; simpa only [not_lt] using (show m {x | a≤x}=0 from hIci)
    exact ae_lt.mono (fun x hx => h0 x (hbelow x hx))
  · exact Eventually.of_forall (fun x => h0 x (fun hx => hA ⟨x,hx⟩))

lemma tail_small (h : ¬ endpointAtom m) {ε : ℝ} (hε : 0<ε) :
    ∃ x, 0<exceed m x ∧ exceed m x<ε := by
  have pos (x : ℝ) (hx : x∉zeroTail m) : 0<exceed m x :=
    lt_of_le_of_ne measureReal_nonneg (Ne.symm (fun he => hx ((measureReal_eq_zero_iff).1 he)))
  by_cases hA : (zeroTail m).Nonempty
  · let a := sInf (zeroTail m)
    obtain ⟨ha,hbelow⟩ := zeroTail_inf m hA
    have hsingle : m {a}=0 := by
      apply (measureReal_eq_zero_iff).1
      by_contra hn
      exact h ⟨a,(tail_zero_iff_cdf_one m a).1 ha,lt_of_le_of_ne measureReal_nonneg (Ne.symm hn)⟩
    have hIci : m (Ici a)=0 := by
      have E : Ici a = {a} ∪ Ioi a := by ext x; simp [le_iff_eq_or_lt,eq_comm]
      rw [E,measure_union_null_iff]; exact ⟨hsingle,ha⟩
    let x (n : ℕ) := a-1/((n:ℝ)+1)
    have hx (n : ℕ) : x n<a := by
      dsimp [x]
      exact sub_lt_self _ (by positivity)
    have hanti : Antitone (fun n => Ioi (x n)) := by
      intro i j hij
      have hxy : x i ≤ x j := by
        dsimp [x]
        have h : (i:ℝ)≤(j:ℝ) := by exact_mod_cast hij
        have H := (div_le_div_iff₀ (show 0<(j:ℝ)+1 by positivity) (show 0<(i:ℝ)+1 by positivity)).2 (by linarith : 1*((i:ℝ)+1)≤1*((j:ℝ)+1))
        linarith
      exact fun z hz => hxy.trans_lt hz
    have hInt : (⋂ n, Ioi (x n)) = Ici a := by
      ext y; simp only [mem_iInter,mem_Ioi,mem_Ici]
      constructor
      · intro H
        by_contra hn
        have hgap : 0<a-y := sub_pos.mpr (lt_of_not_ge hn)
        obtain ⟨n,hn'⟩ := exists_nat_gt (1/(a-y))
        have hh := (div_lt_iff₀ hgap).1 hn'
        have hh2 : 1/((n:ℝ)+1)<a-y := (div_lt_iff₀ (by positivity)).2 (by nlinarith)
        have Hn := H n
        dsimp [x] at Hn
        linarith
      · intro hy n
        exact (hx n).trans_le hy
    have ht := tendsto_measure_iInter_atTop (μ:=m) (s:=fun n => Ioi (x n))
      (fun _=>measurableSet_Ioi.nullMeasurableSet) hanti ⟨0,measure_ne_top _ _⟩
    rw [hInt,hIci] at ht
    have Hreal : Tendsto (fun n=>exceed m (x n)) atTop (𝓝 0) := by
      exact (ENNReal.tendsto_toReal (by norm_num : (0:ℝ≥0∞)≠∞)).comp ht
    obtain ⟨N,hN⟩ := eventually_atTop.1 ((tendsto_order.1 Hreal).2 ε hε)
    exact ⟨x N,pos _ (hbelow _ (hx N)),hN N le_rfl⟩
  · have H := tendsto_measure_Iic_atTop (α:=ℝ) m
    rw [measure_univ] at H
    have Hreal := (ENNReal.tendsto_toReal (by norm_num : (1:ℝ≥0∞)≠∞)).comp H
    have HT : Tendsto (exceed m) atTop (𝓝 0) := by
      have E : exceed m = fun x => 1-scalarCdf m x := by funext x; rw [exceed_cdf]; ring
      rw [E]
      simpa [Measure.real,scalarCdf] using (show Tendsto (fun _ : ℝ => (1:ℝ)) atTop (𝓝 1) from tendsto_const_nhds).sub Hreal
    obtain ⟨N,hN⟩ := eventually_atTop.1 ((tendsto_order.1 HT).2 ε hε)
    exact ⟨N,pos N (fun hx => hA ⟨_,hx⟩),hN N le_rfl⟩

lemma cdf_integral_zero (h : ¬ endpointAtom m) :
    Tendsto (fun n : ℕ => ∫ x, (scalarCdf m x)^n ∂m) atTop (𝓝 0) := by
  have hm : Measurable (scalarCdf m) := section_mass_real m (fun x y : ℝ=>x≤y) scalar_le_meas
  have H := tendsto_integral_of_dominated_convergence (μ:=m) (F:=fun n : ℕ => fun x => (scalarCdf m x)^n)
      (f:=fun _ => (0:ℝ)) (fun _=>1)
      (fun n => (hm.pow_const n).aestronglyMeasurable) (integrable_const 1)
      (fun n => Eventually.of_forall (fun x => by
        rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (show 0≤scalarCdf m x from measureReal_nonneg) _)]
        exact pow_le_one₀ measureReal_nonneg measureReal_le_one))
      ((cdf_lt_ae m h).mono (fun x hx => tendsto_pow_atTop_nhds_zero_of_lt_one measureReal_nonneg hx))
  simpa using H

theorem two_no_leader (v : Measure ℝ) [IsProbabilityMeasure v]
    (hm : ¬ endpointAtom m) (hv : ¬ endpointAtom v) :
    ¬ PositiveLower (fun n => (iid (m.prod v) n).real (win (prodRel (fun x y : ℝ=>x≤y) (fun x y : ℝ=>x≤y)) n)) := by
  rintro ⟨ε,hε,N,hN⟩
  let C : ℝ := max 2 (4/ε)
  have hC : 0<C := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hCe : 4≤C*ε := (div_le_iff₀ hε).1 (le_max_right _ _)
  let η := ε/(4*(C+1))
  have hη : 0<η := by positivity
  obtain ⟨M,hM⟩ := eventually_atTop.1 ((tendsto_order.1 (cdf_integral_zero v hv)).2 η hη)
  let K := max N M+2
  obtain ⟨s,hu,hus⟩ := tail_small m hm (show 0 < min 1 (C/(K:ℝ)) by positivity)
  let u := exceed m s
  have hu1 : u≤1 := (lt_min_iff.mp hus).1.le
  have huK : u<C/(K:ℝ) := (lt_min_iff.mp hus).2
  let n := ⌈C/u⌉₊
  have hc : C/u ≤ (n:ℝ) := Nat.le_ceil _
  have hnupper : (n:ℝ)<C/u+1 := Nat.ceil_lt_add_one (div_nonneg hC.le hu.le)
  have hnu : C≤(n:ℝ)*u := (div_le_iff₀ hu).1 hc
  have hnu' : (n:ℝ)*u<C+1 := by
    have H := (lt_div_iff₀ hu).1 (show (n:ℝ)<(C+u)/u by rwa [add_div,div_self hu.ne'])
    linarith
  have hK : K≤n := by
    have H := (lt_div_iff₀ (show 0<(K:ℝ) by dsimp [K]; positivity)).1 huK
    have H' : (K:ℝ)<(n:ℝ) := by nlinarith
    exact_mod_cast H'.le
  have hn1 : 1≤n := by dsimp [K] at hK; omega
  let k := n-1
  have hk : n=k+1 := by dsimp [k]; omega
  rw [hk] at hnu hnu' hK
  have hnk : N≤k+1 := by dsimp [K] at hK; omega
  have hmk : M≤k := by dsimp [K] at hK; omega
  have Hup := two_upper m v s k
  have Hlow := hN (k+1) hnk
  have htail : (1-u)^(k+1) ≤ ε/4 := by
    apply (pow_exp hu1 _).trans
    have H := Real.exp_le_exp.mpr (show -((k+1:ℕ):ℝ)*u≤-C by linarith)
    apply H.trans
    rw [Real.exp_neg,←one_div]
    apply (div_le_iff₀ (Real.exp_pos _)).2
    nlinarith [mul_le_mul_of_nonneg_right (Real.add_one_le_exp C) hε.le]
  have hI := hM k hmk
  have hI0 : 0 ≤ ∫ y, (scalarCdf v y)^k ∂v := integral_nonneg (fun _=>pow_nonneg measureReal_nonneg _)
  have hsmall : ((k+1:ℕ):ℝ)*u*(∫ y, (scalarCdf v y)^k ∂v) ≤ ε/4 := by
    have H := mul_le_mul hnu'.le hI.le hI0 (by linarith : 0≤C+1)
    have heq : (C+1)*η=ε/4 := by dsimp [η]; field_simp
    linarith
  change _ ≤ (1-u)^(k+1) + ((k+1:ℕ):ℝ)*u*(∫ y, (scalarCdf v y)^k ∂v) at Hup
  linarith
end
end RRRZ
#print axioms RRRZ.cdf_lt_ae
#print axioms RRRZ.tail_small
#print axioms RRRZ.two_no_leader
