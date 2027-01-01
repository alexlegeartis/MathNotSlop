import Classification
noncomputable section
open Real Set MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace StudentMix

-- Exact equal-weight integer-time specialization of BV 2008 Thm.1 p.4.
-- The old theorem supplies a finite nonnegative convex combination for
-- the scaled sum. Rewriting the index k=m,...,N*m as j=k-m gives this
-- formula for the unscaled sum with densities rescaled by N.
def PositivePrior : Prop :=
  ∀ (d m N:ℕ),0<N→∃ w:ℕ→ℝ,
    (∀ j∈range ((N-1)*m+1),0≤w j)∧
    (∑ j∈range ((N-1)*m+1),w j)=1∧
    ∀ x:Space d,powerDensity d ((m:ℝ)+1/2) N x=
      ∑ j∈range ((N-1)*m+1),w j*scaledDensity d ((m:ℝ)+1/2+j) N x

def finiteMix (ν:ℝ) (J:ℕ) (w:ℕ→ℝ):Measure ℝ :=
  ∑ j∈range (J+1),ENNReal.ofReal (w j) • Measure.dirac (ν+(j:ℝ))

lemma finiteMix_prob (ν:ℝ) (J:ℕ) (w:ℕ→ℝ)
    (hw:∀ j∈range (J+1),0≤w j) (hs:∑ j∈range (J+1),w j=1):
    IsProbabilityMeasure (finiteMix ν J w):=by
  constructor
  unfold finiteMix
  rw [Measure.finsetSum_apply]
  simp only [Measure.smul_apply,measure_univ,smul_eq_mul,mul_one]
  rw [←ENNReal.ofReal_sum_of_nonneg hw,hs,ENNReal.ofReal_one]

lemma finiteMix_positive {ν:ℝ} (hν:0<ν) (J:ℕ) (w:ℕ→ℝ):
    ∀ᵐ s ∂finiteMix ν J w,0<s:=by
  unfold finiteMix
  rw [ae_finsetSum_measure_iff]
  intro j hj
  apply Measure.ae_smul_measure
  rw [ae_dirac_iff measurableSet_Ioi]
  positivity

lemma finiteMix_integral (ν:ℝ) (J:ℕ) (w:ℕ→ℝ) (hw:∀ j∈range (J+1),0≤w j) (f:ℝ→ℝ):
    Integrable f (finiteMix ν J w)∧
    (∫ x,f x ∂finiteMix ν J w)=∑ j∈range (J+1),w j*f (ν+j):=by
  have H (j:ℕ):Integrable f (ENNReal.ofReal (w j) • Measure.dirac (ν+(j:ℝ))):=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  unfold finiteMix
  refine ⟨integrable_finsetSum_measure.mpr (fun j _=>H j),?_⟩
  rw [integral_finsetSum_measure (fun j _=>H j)]
  apply sum_congr rfl
  intro j hj
  rw [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (hw j hj),smul_eq_mul]

def ExistsMixture (d:ℕ) (ν c:ℝ):Prop :=
  ∃ μ:Measure ℝ,IsProbabilityMeasure μ∧(∀ᵐ s ∂μ,0<s)∧DensityEquation d ν c μ

lemma dirac_exists (d:ℕ) {ν c:ℝ} (hν:0<ν)
    (H:∀ x:Space d,powerDensity d ν c x=scaledDensity d ν c x):
    ExistsMixture d ν c:=by
  refine ⟨Measure.dirac ν,inferInstance,?_,?_⟩
  · rw [ae_dirac_iff measurableSet_Ioi]; exact hν
  · intro x
    refine ⟨integrable_dirac (by simp),?_⟩
    rw [integral_dirac,H]

lemma original_exists (F:FourierPrior) (d:ℕ) {ν:ℝ} (hν:0<ν):
    ExistsMixture d ν 1:=by
  apply dirac_exists d hν
  intro x
  have he:(fun u:ℝ=>k ν u^(1:ℝ))=(fun u:ℝ=>k ν (1*u)):=by funext u; simp
  unfold powerDensity
  rw [he,F.scaled_inverse d ν 1 hν zero_lt_one]

lemma cauchy_exists (F:FourierPrior) (d:ℕ) {c:ℝ} (hc:0<c):
    ExistsMixture d (1/2) c:=by
  apply dirac_exists d (by norm_num)
  intro x
  rw [←F.scaled_inverse d (1/2) c (by norm_num) hc x]
  unfold powerDensity invRadial
  congr 1
  apply integral_congr_ae
  apply ae_of_all
  intro y
  have hnorm:0≤‖y‖:=norm_nonneg _
  change Real.cos (inner ℝ x y)*(k (1/2) ‖y‖)^c=Real.cos (inner ℝ x y)*k (1/2) (c*‖y‖)
  rw [F.cauchy ‖y‖ hnorm,F.cauchy (c*‖y‖) (mul_nonneg hc.le hnorm),←Real.exp_mul]
  congr 2
  ring

lemma odd_integer_exists (B:PositivePrior) (d m N:ℕ) (hN:0<N):
    ExistsMixture d ((m:ℝ)+1/2) N:=by
  obtain ⟨w,hw,hs,H⟩:=B d m N hN
  let J:=(N-1)*m
  let ν:ℝ:=(m:ℝ)+1/2
  have hν:0<ν:=by dsimp [ν]; positivity
  refine ⟨finiteMix ν J w,finiteMix_prob ν J w hw hs,finiteMix_positive hν J w,?_⟩
  intro x
  obtain ⟨hi,he⟩:=finiteMix_integral ν J w hw (fun s=>scaledDensity d s N x)
  exact ⟨hi,he.trans (H x).symm⟩

theorem sufficient_classification (F:FourierPrior) (B:PositivePrior) (d:ℕ)
    {ν c:ℝ} (hν:0<ν) (hc:0<c) (h:Allowed ν c):ExistsMixture d ν c:=by
  rcases h with h|h|⟨m,N,hm,hN,hνm,hcN⟩
  · subst c; exact original_exists F d hν
  · subst ν; exact cauchy_exists F d hc
  · subst ν; subst c; exact odd_integer_exists B d m N hN

theorem classification (h:LargePrior) (P:PowerExpansionPrior) (F:FourierPrior)
    (T:TailPrior) (S:SmallPrior) (B:DiscretePrior) (Bplus:PositivePrior)
    (d:ℕ) {ν c:ℝ} (hν:0<ν) (hc:0<c):
    ExistsMixture d ν c ↔ Allowed ν c:=by
  constructor
  · rintro ⟨μ,hprob,hp,H⟩
    letI:=hprob
    exact (necessary_classification h P F T S B d hν hc μ hp H).1
  · exact sufficient_classification F Bplus d hν hc

end StudentMix
