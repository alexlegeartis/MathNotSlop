import Peeling
import Mathlib.MeasureTheory.Measure.Dirac
open MeasureTheory Set Filter Topology
namespace StudentMix
theorem unique_mix_aux (K : KernelData) (N:ℕ) (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (L : ℝ) (hN:L≤N) (hp : ∀ᵐ x ∂μ, 0<x) (hq : ∀ᵐ x ∂ν, 0<x)
    (hi : ∀ n, Integrable (fun x => K.atLevel L x n) μ)
    (hj : ∀ n, Integrable (fun x => K.atLevel L x n) ν)
    (e : Expansion (Contribution K μ L)) (eq : Contribution K μ L = Contribution K ν L) :
    μ = ν := by
  induction N generalizing μ ν L with
  | zero =>
    have hm := support_le K μ L hi hp e.head
    have hn := support_le K ν L hj hq (e.congr eq).head
    have u : ∀ᵐ x : ℝ ∂μ, False := by
      filter_upwards [hp,hm] with x hx hy
      norm_num at hN; linarith
    have v : ∀ᵐ x : ℝ ∂ν, False := by
      filter_upwards [hq,hn] with x hx hy
      norm_num at hN; linarith
    exact (show μ = 0 by simpa using u).trans (show ν = 0 by simpa using v).symm
  | succ N ih =>
    have hm := support_le K μ L hi hp e.head
    have hn := support_le K ν L hj hq (e.congr eq).head
    by_cases hL : 0 < L
    case neg =>
      have u : ∀ᵐ x : ℝ ∂μ, False := by
        filter_upwards [hp,hm] with x hx hy
        linarith
      have v : ∀ᵐ x : ℝ ∂ν, False := by
        filter_upwards [hq,hn] with x hx hy
        linarith
      exact (show μ = 0 by simpa using u).trans (show ν = 0 by simpa using v).symm
    case pos =>
      have m : ∀ᵐ x ∂μ, x ∈ Ioc 0 L := hp.and hm
      have n : ∀ᵐ x ∂ν, x ∈ Ioc 0 L := hq.and hn
      have mass : μ.real {L} = ν.real {L} := by
        apply mul_right_cancel₀ (K.Dpos L hL).ne'
        have ht := contribution_limit K μ hL m
        rw [eq] at ht
        exact tendsto_nhds_unique ht (contribution_limit K ν hL n)
      have er : Contribution K (removeAt μ L) (L-1) = Contribution K (removeAt ν L) (L-1) := by
        funext i
        have h := congrFun eq i
        rw [integral_split K μ L hi, integral_split K ν L hj, mass] at h
        rw [integrate_next,integrate_next,add_left_cancel h]
      have hN' : L-1 ≤ N := by norm_num at hN; linarith
      have hr := ih (removeAt μ L) (removeAt ν L) (L-1) hN' (ae_restrict_of_ae hp)
        (ae_restrict_of_ae hq) (next_integrable K μ L hi) (next_integrable K ν L hj)
        (peel_expansion K μ hL hi m e) er
      have hs : μ.restrict {L} = ν.restrict {L} := by
        rw [Measure.restrict_singleton,Measure.restrict_singleton,
          (measureReal_eq_measureReal_iff (measure_ne_top μ _) (measure_ne_top ν _)).mp mass]
      exact (Measure.restrict_add_restrict_compl (μ:=μ) (measurableSet_singleton L)).symm.trans
        ((congrArg₂ (· + ·) hs hr).trans (Measure.restrict_add_restrict_compl (μ:=ν) (measurableSet_singleton L)))


theorem unique_mix (K : KernelData) (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (L : ℝ) (hp : ∀ᵐ x ∂μ, 0<x) (hq : ∀ᵐ x ∂ν, 0<x)
    (hi : ∀ n, Integrable (fun x => K.atLevel L x n) μ)
    (hj : ∀ n, Integrable (fun x => K.atLevel L x n) ν)
    (e : Expansion (Contribution K μ L)) (eq : Contribution K μ L = Contribution K ν L) :
    μ = ν := by
  obtain ⟨N,hN⟩:=exists_nat_ge L
  exact unique_mix_aux K N μ ν L hN hp hq hi hj e eq

end StudentMix
