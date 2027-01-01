import Kernel
open Set Filter Topology MeasureTheory
open scoped BigOperators
namespace BKV
noncomputable section
variable {k : ℕ} (μ : Measure (Sample k)) [IsProbabilityMeasure μ]
lemma prod_int (f : Fin k→ℝ→ℝ) (hf : ∀ i, Measurable (f i)) {C : ℝ} (hC : 0≤C)
    (hn : ∀ i t,0≤f i t) (hb : ∀ i t,f i t≤C) :
    Integrable (fun z : Sample k => ∏ i,f i (z i)) μ := by
  apply (integrable_const (C^k)).mono'
  · exact (Finset.measurable_fun_prod _ (fun i _ => (hf i).comp (measurable_pi_apply i))).aestronglyMeasurable
  · apply Eventually.of_forall
    intro z
    rw [Real.norm_eq_abs,abs_of_nonneg (Finset.prod_nonneg (fun i _ => hn i _))]
    calc
      _ ≤ ∏ i : Fin k,C := Finset.prod_le_prod (fun i _ => hn i _) (fun i _ => hb i _)
      _ = _ := by simp
lemma upper_point {p : Param k} (hp : Good p) {x : ℝ} (z : Sample k) (hz : ∀ i,0≤z i) :
    cut p.1 x (waiting p.2 z)≤∏ i,cut p.1 x (p.2 i*z i) := by
  by_cases h : waiting p.2 z≤x
  · have H (i : Fin k) : p.2 i*z i≤x := by
      exact (Finset.single_le_sum (fun j _ => mul_nonneg (hp.2.2 j).1 (hz j)) (Finset.mem_univ i)).trans h
    rw [cut,if_pos h]
    apply le_of_eq
    calc
      _ = ∏ i,Real.exp (p.1*(p.2 i*z i)) := by
        rw [←Real.exp_sum]
        congr 1
        simp [waiting,Finset.mul_sum,mul_assoc]
      _ = _ := Finset.prod_congr rfl (fun i _ => by simp [cut,H i])
  · rw [cut,if_neg h]
    exact Finset.prod_nonneg (fun i _ => cut_nonneg _ _ _)
lemma density_upper (hμ : UnitExpLaw μ) {p : Param k} (hp : Good p) {x : ℝ} (hx : 0<x) :
    density μ p x≤p.1*Real.exp (-p.1*x)*(1+p.1*x)^k := by
  unfold density
  rw [if_pos hx]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hp.1.le (Real.exp_pos _).le)
  let f : Fin k→ℝ→ℝ := fun i t => cut p.1 x (p.2 i*t)
  have hfm (i : Fin k) : Measurable (f i) := (cut_meas p.1 x).comp (by fun_prop)
  have hI := integral_mono_ae (cut_int μ hp.1.le (waiting_cont _).measurable)
    (prod_int μ f hfm (Real.exp_pos _).le (fun i t => cut_nonneg _ _ _) (fun i t => cut_le hp.1.le))
    (hμ.nn.mono fun z hz => upper_point hp z hz)
  calc
    _ ≤ ∫ z,∏ i,f i (z i) ∂μ := hI
    _ = ∏ i,∫ z,f i (z i) ∂μ := hμ.independent f hfm (fun i => ⟨_,fun t => cut_abs_le hp.1.le⟩)
    _ ≤ ∏ i : Fin k,(1+p.1*x) := Finset.prod_le_prod
      (fun i _ => integral_nonneg (fun z => cut_nonneg _ _ _))
      (fun i _ => marginal_cut μ hμ i hp.1 (hp.2.2 i).1 hx (hp.2.2 i).2)
    _ = _ := by simp
def threshold (k : ℕ) (l x : ℝ) : ℝ := l*x/((k:ℝ)+1)
lemma lower_point {p : Param k} (hp : Good p) {l x : ℝ} (hl : 0<l) (hla : l≤p.1) (hx : 0<x)
    (z : Sample k) (hz : ∀ i,0≤z i) :
    (∏ i,indicator (threshold k l x) (z i))≤cut p.1 x (waiting p.2 z) := by
  by_cases H : ∀ i, z i≤threshold k l x
  · have hstep (i : Fin k) : p.2 i*z i≤x/((k:ℝ)+1) := by
      have h := (mul_le_mul_of_nonneg_right hla (hp.2.2 i).1).trans (hp.2.2 i).2
      have hL : p.2 i≤1/l := by rw [le_div_iff₀ hl,mul_comm]; exact h
      calc
        _ ≤ (1/l)*threshold k l x := mul_le_mul hL (H i) (hz i) (by positivity)
        _ = _ := by unfold threshold; field_simp [hl.ne'] <;> ring
    have hsum : waiting p.2 z≤x := by
      calc
        _ ≤ ∑ _i : Fin k,x/((k:ℝ)+1) := Finset.sum_le_sum (fun i _ => hstep i)
        _ = (k:ℝ)*(x/((k:ℝ)+1)) := by simp
        _ ≤ _ := by
          rw [←mul_div_assoc,div_le_iff₀ (by positivity : 0<(k:ℝ)+1)]
          nlinarith only [hx.le]
    have hw : 0≤waiting p.2 z := Finset.sum_nonneg (fun i _ => mul_nonneg (hp.2.2 i).1 (hz i))
    rw [cut,if_pos hsum]
    have he : (∏ i,indicator (threshold k l x) (z i))=1 := Finset.prod_eq_one (fun i _ => by simp [indicator,H i])
    rw [he]
    exact Real.one_le_exp_iff.mpr (mul_nonneg hp.1.le hw)
  · push_neg at H
    obtain ⟨i,hi⟩ := H
    have hz0 : (∏ i,indicator (threshold k l x) (z i))=0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [indicator,not_le.mpr hi])
    rw [hz0]
    exact cut_nonneg _ _ _
lemma density_lower (hμ : UnitExpLaw μ) {p : Param k} (hp : Good p) {l u x : ℝ}
    (hl : 0<l) (hla : l≤p.1) (hau : p.1≤u) (hx : 0<x) :
    l*Real.exp (-u*x)*(1-Real.exp (-threshold k l x))^k≤density μ p x := by
  have ht : 0<threshold k l x := by unfold threshold; positivity
  have hf : 0≤1-Real.exp (-threshold k l x) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.le))
  have hI := integral_mono_ae
    (prod_int μ (fun _ => indicator (threshold k l x)) (fun _ => ind_meas _) zero_le_one
      (fun _ t => ind_nonneg _ t) (fun _ t => ind_le _ t))
    (cut_int μ hp.1.le (waiting_cont _).measurable)
    (hμ.nn.mono fun z hz => lower_point hp hl hla hx z hz)
  have H := hμ.independent (fun _ => indicator (threshold k l x)) (fun _ => ind_meas _) (fun _ => ⟨1,ind_abs _⟩)
  simp_rw [marginal_ind μ hμ _ ht.le,Finset.prod_const, Finset.card_univ,Fintype.card_fin] at H
  rw [H] at hI
  unfold density
  rw [if_pos hx]
  apply mul_le_mul _ hI (pow_nonneg hf _) (mul_nonneg hp.1.le (Real.exp_pos _).le)
  exact mul_le_mul hla (Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_right hau hx.le])) (Real.exp_pos _).le hp.1.le
lemma density_pos (hμ : UnitExpLaw μ) {p : Param k} (hp : Good p) {x : ℝ} (hx : 0<x) :
    0<density μ p x := by
  apply lt_of_lt_of_le _ (density_lower μ hμ hp hp.1 le_rfl le_rfl hx)
  have ht : 0<threshold k p.1 x := div_pos (mul_pos hp.1 hx) (by positivity)
  have h : 0<1-Real.exp (-threshold k p.1 x) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))
  exact mul_pos (mul_pos hp.1 (Real.exp_pos _)) (pow_pos h _)
end
end BKV
