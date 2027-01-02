import Weight
import Compare
import Hardy
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal Classical
namespace AV

theorem atom_meas (j : ℕ) : Measurable (atom j) := by
  unfold atom A
  exact ((by fun_prop : Measurable (fun z : ℂ=>1-(1-(δ j:ℂ))*(rot (-θ j)*z))).clog).sub
    ((by fun_prop : Measurable (fun z : ℂ=>1-(1-(ε j:ℂ))*(rot (-θ j)*z))).clog)

theorem symbol_meas : Measurable symbol := Measurable.tsum atom_meas
theorem boundary_meas : Measurable boundary := by
  unfold boundary; exact symbol_meas.comp (by unfold sample rot; fun_prop)

def CenterBMO (f : ℝ→ℂ) : Prop :=
  ∃ K : ℝ, 0≤K ∧ ∀ S : Set ℝ, IsArc S →
    IntegrableOn f S volume ∧ ∃ c : ℂ, avg S (fun t=>‖f t-c‖)≤K

theorem boundary_centerBMO : CenterBMO boundary := by
  refine ⟨B+2*Kcompare,?_,?_⟩
  · unfold B
    linarith [centerC_pos (β:=1/2) (by norm_num),Kcompare_pos]
  intro S hS
  obtain ⟨l,hl,hlo,hH,hB⟩ := half_center hS
  let f := fun t=>boundary t-(l:ℂ)
  let g := fun t=>H t-l+2*Kcompare
  have hle (t : ℝ) (ht : t∈S) : ‖f t‖≤g t := by
    have hh := compare_boundary (arc_sub hS ht)
    have h1 : |(f t).re|≤Kcompare+(H t-l) := by
      unfold f; simp only [Complex.sub_re,Complex.ofReal_re]
      calc _ ≤ |(boundary t).re-H t|+|H t-l| := abs_sub_le _ _ _
        _ ≤ _ := by rw [abs_of_nonneg (sub_nonneg.mpr (hlo t ht))]; linarith [hh.1]
    have h2 : |(f t).im|≤Kcompare := by simpa [f] using hh.2
    exact (Complex.norm_le_abs_re_add_abs_im _).trans (by unfold g; linarith)
  have hg : IntegrableOn g S volume := (hH.sub (integrableOn_const (arc_finite hS))).add (integrableOn_const (arc_finite hS))
  have hf : IntegrableOn f S volume := by
    apply Integrable.mono' hg (boundary_meas.sub measurable_const).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (arc_meas hS)] with t ht
    exact hle t ht
  have hi : IntegrableOn boundary S volume := by
    have hh : boundary = fun t=>f t+(l:ℂ) := by funext t; simp [f]
    rw [hh]; exact hf.add (integrableOn_const (arc_finite hS))
  refine ⟨hi,(l:ℂ),?_⟩
  have hh := avg_mono hS hf.norm hg hle
  unfold g at hh
  have hHl : IntegrableOn (fun t=>H t-l) S volume := hH.sub (integrableOn_const (arc_finite hS))
  have hK : IntegrableOn (fun _ : ℝ=>2*Kcompare) S volume := integrableOn_const (arc_finite hS)
  rw [avg_add hHl hK,avg_const hS (2*Kcompare)] at hh
  linarith

def BMOA (g : ℂ→ℂ) (b : ℝ→ℂ) : Prop :=
  Hardy 2 g ∧ Measurable b ∧
  (∀ t∈arc, Tendsto (fun r : ℝ=>g (sample r t)) (𝓝[Icc 0 1] 1) (𝓝 (b t))) ∧ CenterBMO b

theorem symbol_BMOA : BMOA symbol boundary :=
  ⟨symbol_Hardy2,boundary_meas,fun t ht=>radial_limit ht,boundary_centerBMO⟩

def logweight (p : ℝ) (lam : ℂ) (b : ℝ→ℂ) (t : ℝ) : ℝ := p*(b t/lam).re

theorem logweight_meas (p : ℝ) (lam : ℂ) {b : ℝ→ℂ} (hb : Measurable b) :
    Measurable (logweight p lam b) := by
  unfold logweight
  exact measurable_const.mul (Complex.continuous_re.measurable.comp (hb.div_const lam))

theorem logweight_compare (p : ℝ) (lam : ℂ) {t : ℝ} (ht : t∈arc) :
    |logweight p lam boundary t - (p*(1/lam).re)*H t| ≤
      |p| * (|(1/lam).re| * Kcompare+|(1/lam).im| * Kcompare) := by
  have h := compare_boundary ht
  let q : ℂ := 1/lam
  have eq : logweight p lam boundary t-(p*q.re)*H t =
      p*(q.re*((boundary t).re-H t)-q.im*(boundary t).im) := by
    unfold logweight q
    rw [div_eq_mul_inv,one_div,Complex.mul_re]
    ring
  change |logweight p lam boundary t-(p*q.re)*H t|≤_
  rw [eq,abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left h.1 (abs_nonneg _))
    (mul_le_mul_of_nonneg_left h.2 (abs_nonneg _))

theorem RJ_logweight (p : ℝ) (lam : ℂ) :
    RJ (logweight p lam boundary) ↔ p*(1/lam).re<1 := by
  let a := p*(1/lam).re
  let K := |p| * (|(1/lam).re| * Kcompare+|(1/lam).im| * Kcompare)
  have hK : 0≤K := by have hk := Kcompare_pos; unfold K; positivity
  have hf : Measurable (fun t=>a*H t) := measurable_const.mul H_meas
  have hg := logweight_meas p lam boundary_meas
  have hc : ∀ t∈arc, |logweight p lam boundary t-a*H t|≤K := fun t ht=>logweight_compare p lam ht
  constructor
  · intro h
    exact (RJ_model a).mp (RJ_transfer hg hf hK hc h)
  · intro h
    exact RJ_transfer hf hg hK (fun t ht=>by rw [abs_sub_comm]; exact hc t ht) ((RJ_model a).mpr h)
end AV
