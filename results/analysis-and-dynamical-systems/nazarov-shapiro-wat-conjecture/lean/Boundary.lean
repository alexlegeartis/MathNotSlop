import JoinMoments
import ComplexWeight
import CircleTransfer
import FixedRep
import Mathlib.MeasureTheory.Integral.DominatedConvergence
open Complex MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace WAT
noncomputable section

-- Fatou's a.e. radial limit theorem and Cauchy's coefficient identity
-- (apply dominated convergence to each bounded power of the selfmap).
-- A measurable representative may be set to zero on the exceptional set.
structure BoundaryData (φ:ℂ→ℂ) (h:ℝ→ℂ) : Prop where
  meas : Measurable h
  bound : ∀ s, ‖h s‖≤1
  radial : ∀ᵐ s∂m,Tendsto (fun ρ:ℝ=>φ ((ρ:ℂ)*cis s)) (𝓝[Set.Iio (1:ℝ)] 1) (𝓝 (h s))
  coeff : ∀ p k:ℕ, coef φ p k=∫ s,h s^p*cis (-s)^k ∂m

def FatouCauchy : Prop := ∀ φ, DiskMap φ → ∃ h, BoundaryData φ h
-- Classical Riemann--Lebesgue lemma for finite positive AC measures.
def RL : Prop := ∀ ν : Measure ℝ, IsFiniteMeasure ν → ν ≪ volume →
    Tendsto (moment ν) atTop (𝓝 0)
-- Fourier uniqueness for finite positive measures, on a half-open angle
-- interval (negative coefficients are conjugates of positive coefficients).
def FourierUnique : Prop := ∀ μ ξ : Measure ℝ, IsFiniteMeasure μ → IsFiniteMeasure ξ →
    μ (Ico 0 (2*Real.pi))ᶜ=0 → ξ (Ico 0 (2*Real.pi))ᶜ=0 →
    (∀ n, moment μ n=moment ξ n) → μ=ξ
-- Classical Poisson reproduction for harmonic monomials (including 1).
def PoissonMoments : Prop := ∀ z : ℂ, ‖z‖<1 →
    Integrable (poissonWeight z) m ∧ (∫ t,poissonWeight z t ∂m)=1 ∧
    ∀ n : ℕ, (∫ t,poissonWeight z t • cis (-t)^n ∂m)=z^n

def ratio (h:ℝ→ℂ) (s:ℝ) : ℂ := h s*cis (-s)
def unitSet (h:ℝ→ℂ) : Set ℝ := {s | ‖ratio h s‖=1}
def circleLaw : Measure ℂ := m.map (fun s=>cis (-s))

theorem halfopen_support {μ:Measure ℝ} [NullSingletonClass μ] (hs:μ anglesᶜ=0) :
    μ (Ico 0 (2*Real.pi))ᶜ=0 := by
  apply measure_mono_null (t:=anglesᶜ ∪ {2*Real.pi}) _ (measure_union_null hs (measure_singleton _))
  intro t ht
  by_cases hm:t∈angles
  · right
    have H : t≤2*Real.pi := hm.2
    have hn : ¬ t<2*Real.pi := fun H=>ht ⟨hm.1,H⟩
    exact le_antisymm H (le_of_not_gt hn)
  · exact Or.inl hm

theorem m_ac : m≪volume := by
  intro s hs
  rw [m,Measure.smul_apply,smul_eq_mul,(Measure.restrict_le_self (μ:=volume) (s:=angles)).absolutelyContinuous hs,mul_zero]

theorem m_halfopen : m (Ico 0 (2*Real.pi))ᶜ=0 := by
  letI : NullSingletonClass m := ⟨fun s=>m_ac (measure_singleton s)⟩
  apply halfopen_support
  rw [m,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply angles_compact.measurableSet.compl,compl_inter_self,measure_empty,mul_zero]

theorem ratio_meas {φ h} (hd:BoundaryData φ h) : Measurable (ratio h) :=
  hd.meas.mul (cis_cont.measurable.comp measurable_neg)
theorem ratio_bound {φ h} (hd:BoundaryData φ h) (s:ℝ) : ‖ratio h s‖≤1 := by
  rw [ratio,norm_mul,cis_norm,mul_one]; exact hd.bound s
theorem unit_meas {φ h} (hd:BoundaryData φ h) : MeasurableSet (unitSet h) :=
  measurableSet_eq_fun (ratio_meas hd).norm measurable_const

theorem shifted_coeff {φ h} (hd:BoundaryData φ h) (n j k:ℕ) :
    coef φ (n+j) (n+k)=∫ s,(h s^j*cis (-s)^k)*(ratio h s)^n ∂m := by
  rw [hd.coeff]
  apply integral_congr_ae
  exact ae_of_all _ (fun s=>by
    change h s^(n+j)*cis (-s)^(n+k)=(h s^j*cis (-s)^k)*(h s*cis (-s))^n
    rw [mul_pow,pow_add,pow_add]; ring)

theorem ratio_dom {φ a:ℂ→ℂ} {h:ℝ→ℂ} {μ:Measure ℝ} (hd:BoundaryData φ h) (hf:FixData φ a)
    (rep:LogRep a μ) (ac:μ≪volume) (su:SeriesUnique)
    (pq:PoissonMoments) (fu:FourierUnique) :
    ((m.restrict (unitSet h)).map (negPhase ∘ ratio h))≪volume := by
  letI : IsProbabilityMeasure m := m_prob
  letI : IsProbabilityMeasure μ := rep.1
  letI : NullSingletonClass μ := ⟨fun s=>ac (measure_singleton s)⟩
  have H := join_moments (σ:=m) (ν:=m) (μ:=μ) (b:=ratio h)
    (ratio_meas hd) (ae_of_all _ (ratio_bound hd)) m_halfopen pq
    (fun n=>by
      rw [moment_coef hf rep su n,hd.coeff]
      apply integral_congr_ae
      exact ae_of_all _ (fun s=>by
        change h s^n*cis (-s)^n=(h s*cis (-s))^n
        rw [mul_pow]))
    (fun ξ hξ hs eq=>fu μ ξ inferInstance hξ (halfopen_support rep.2.1) hs eq)
  exact H.absolutelyContinuous.trans ac

theorem interior_decay {b g:ℝ→ℂ} (hb:Measurable b) (hg:Measurable g)
    (h1:∀ s, ‖b s‖≤1) (hg1:∀ s, ‖g s‖≤1) :
    Tendsto (fun n:ℕ=>∫ s,g s*b s^n ∂(m.restrict {s | ‖b s‖=1}ᶜ)) atTop (𝓝 0) := by
  letI : IsProbabilityMeasure m := m_prob
  let E : Set ℝ := {s | ‖b s‖=1}
  have me : MeasurableSet E := measurableSet_eq_fun hb.norm measurable_const
  have H : Tendsto (fun n:ℕ=>∫ s,g s*b s^n ∂(m.restrict Eᶜ)) atTop
      (𝓝 (∫ _s:ℝ,(0:ℂ) ∂(m.restrict Eᶜ))) := by
    apply tendsto_integral_of_dominated_convergence (fun _=>1)
    · intro n; exact (hg.mul (hb.pow_const n)).aestronglyMeasurable
    · exact integrable_const _
    · intro n; exact ae_of_all _ (fun s=>by rw [norm_mul,norm_pow]; exact mul_le_one₀ (hg1 s) (pow_nonneg (norm_nonneg _) _) (pow_le_one₀ (norm_nonneg _) (h1 s)))
    · filter_upwards [ae_restrict_mem me.compl] with s hs
      have hh : ‖b s‖<1 := lt_of_le_of_ne (h1 s) hs
      simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hh).const_mul (g s)
  simpa using H

theorem boundary_decay {φ h} (hd:BoundaryData φ h)
    (hac:((m.restrict (unitSet h)).map (negPhase ∘ ratio h))≪volume) (rl:RL) :
    DiagZero φ := by
  letI : IsProbabilityMeasure m := m_prob
  intro j k
  let b:=ratio h
  let g:ℝ→ℂ:=fun s=>h s^j*cis (-s)^k
  let E:=unitSet h
  have hb : Measurable b := ratio_meas hd
  have hb1 : ∀ s, ‖b s‖≤1 := ratio_bound hd
  have hg : Measurable g := (hd.meas.pow_const j).mul ((cis_cont.measurable.comp measurable_neg).pow_const k)
  have hg1 : ∀ s, ‖g s‖≤1 := fun s=>by change ‖h s^j*cis (-s)^k‖≤1; rw [norm_mul,norm_pow,norm_pow,cis_norm,one_pow,mul_one]; exact pow_le_one₀ (norm_nonneg _) (hd.bound s)
  have me : MeasurableSet E := unit_meas hd
  have H := complex_weight_decay rl (μ:=m.restrict E) (negPhase_meas.comp hb) hac hg hg1
  have H' : Tendsto (fun n:ℕ=>∫ s,g s*b s^n ∂(m.restrict E)) atTop (𝓝 0) := by
    apply H.congr'
    exact Eventually.of_forall (fun n=> integral_congr_ae (by
      filter_upwards [ae_restrict_mem me] with s hs
      change g s * cis (-negPhase (b s))^n = _
      rw [cis_negPhase (show ‖b s‖=1 from hs)]))
  have hi := interior_decay hb hg hb1 hg1
  have HT := H'.add hi
  rw [add_zero] at HT
  apply HT.congr'
  exact Eventually.of_forall (fun n=>by
    change (∫ s,g s*b s^n ∂(m.restrict E)) + (∫ s,g s*b s^n ∂(m.restrict Eᶜ))=coef φ (n+j) (n+k)
    rw [shifted_coeff hd]
    apply integral_add_compl me
    refine Integrable.of_bound (hg.mul (hb.pow_const n)).aestronglyMeasurable 1 ?_
    exact ae_of_all _ (fun s=>by rw [norm_mul,norm_pow]; exact mul_le_one₀ (hg1 s) (pow_nonneg (norm_nonneg _) _) (pow_le_one₀ (norm_nonneg _) (hb1 s))))

theorem circle_ac {φ h} (hd:BoundaryData φ h)
    (hac:((m.restrict (unitSet h)).map (negPhase ∘ ratio h))≪volume) :
    (m.restrict (unitSet h)).map (ratio h) ≪ circleLaw :=
  circle_transfer (ratio_meas hd) (ae_restrict_mem (unit_meas hd)) hac

end
end WAT
