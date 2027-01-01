import Singular
import CircleOrient
import Hardy
open Complex MeasureTheory Set Filter
open scoped ENNReal Topology InnerProductSpace Classical
namespace WAT
noncomputable section

-- Proposition 2.1 of Nazarov--Shapiro's original 2005 manuscript
-- (already established case, not the conjecture's new content).
def OriginPrior : Prop := ∀ φ, DiskMap φ → φ 0=0 → ¬ Rotation φ → DiagZero φ

-- H² in its usual square-summable Taylor-coefficient realization.
-- The evaluation is the actual power series, not an abstract predicate.
def hardyEval (f:HardyShift.H2) (z:ℂ) : ℂ := ∑' k:ℕ,f k*z^k
structure HardyData (φ:ℂ→ℂ) (S C:HardyShift.Op) : Prop where
  shift : ∀ j, S (HardyShift.e j)=HardyShift.e (j+1)
  contraction : ‖S‖≤1
  eval_summable : ∀ f:HardyShift.H2, ∀ z∈disk, Summable (fun k:ℕ=>f k*z^k)
  shift_eval : ∀ f z, z∈disk → hardyEval (S f) z=z*hardyEval f z
  comp_eval : ∀ f z, z∈disk → hardyEval (C f) z=hardyEval f (φ z)
  coeff : ∀ p k, C (HardyShift.e p) k=coef φ p k
-- Littlewood subordination and standard Taylor-coefficient realization
-- of H² composition and unilateral shift; original paper pp.1--3, 8 Eq(9).
def HardyPrior : Prop := ∀ φ, DiskMap φ → ∃ S C:HardyShift.Op, HardyData φ S C
def WeakZero (S C:HardyShift.Op) : Prop := ∀ x y:HardyShift.H2,
  Tendsto (fun n=>inner ℂ (HardyShift.shifted S C n x) y) atTop (𝓝 0)

theorem diagonal_to_WOT {φ:ℂ→ℂ} (h:DiagZero φ) {S C:HardyShift.Op}
    (hc:HardyData φ S C) : WeakZero S C := by
  intro x y
  apply HardyShift.shift_wot hc.shift hc.contraction C ?_ x y
  intro j k
  simpa only [hc.coeff] using h j k

theorem rep_ac_normalized {a:ℂ→ℂ} {μ:Measure ℝ} (rep:LogRep a μ)
    (ac:μ≪volume) : μ≪m := by
  letI : NullSingletonClass μ := ⟨fun s=>ac (measure_singleton s)⟩
  exact ac_normalized ac (halfopen_support rep.2.1)

-- New part: the exact companion, the fixed-point Herglotz measure's
-- absolute continuity, and all (not just main-diagonal) coefficient limits.
theorem nonzero_at_origin (fp:FixedPrior) (sp:SchwarzPick) (st:StarlikePrior)
    (su:SeriesUnique) (dw:BoundaryDW) (ip:InteriorDerivativePrior)
    (sg:SingularPoisson) (pr:Privalov) (fc:FatouCauchy)
    (pq:PoissonMoments) (fu:FourierUnique) (rl:RL)
    (φ:ℂ→ℂ) (hf:DiskMap φ) (h0:φ 0≠0) :
    ∃ a μ h, FixData φ a ∧ LogRep a μ ∧ μ≪volume ∧ BoundaryData φ h ∧
      (m.restrict (unitSet h)).map (ratio h) ≪ m.map cis ∧ DiagZero φ := by
  obtain ⟨a,ha⟩ := fp φ hf h0
  obtain ⟨μ,hr⟩ := rep_exists ha hf h0 sp st
  have hac := rep_ac hf h0 ha hr sp dw ip sg pr
  obtain ⟨h,hh⟩ := fc φ hf
  have hb := ratio_dom hh ha hr hac su pq fu
  exact ⟨a,μ,h,ha,hr,hac,hh,circle_ac_positive hh hb,boundary_decay hh hb rl⟩

theorem all_diagonals (fp:FixedPrior) (sp:SchwarzPick) (st:StarlikePrior)
    (su:SeriesUnique) (dw:BoundaryDW) (ip:InteriorDerivativePrior)
    (sg:SingularPoisson) (pr:Privalov) (fc:FatouCauchy)
    (pq:PoissonMoments) (fu:FourierUnique) (rl:RL) (op:OriginPrior)
    (φ:ℂ→ℂ) (hf:DiskMap φ) (hrot:¬ Rotation φ) : DiagZero φ := by
  by_cases h0:φ 0=0
  · exact op φ hf h0 hrot
  · obtain ⟨a,μ,h,_,_,_,_,_,H⟩ := nonzero_at_origin fp sp st su dw ip sg pr fc pq fu rl φ hf h0
    exact H

theorem nazarov_shapiro_WAT (fp:FixedPrior) (sp:SchwarzPick) (st:StarlikePrior)
    (su:SeriesUnique) (dw:BoundaryDW) (ip:InteriorDerivativePrior)
    (sg:SingularPoisson) (pr:Privalov) (fc:FatouCauchy)
    (pq:PoissonMoments) (fu:FourierUnique) (rl:RL) (op:OriginPrior)
    (φ:ℂ→ℂ) (hf:DiskMap φ) (hrot:¬ Rotation φ)
    (S C:HardyShift.Op) (hc:HardyData φ S C) : WeakZero S C :=
  diagonal_to_WOT (all_diagonals fp sp st su dw ip sg pr fc pq fu rl op φ hf hrot) hc

theorem actual_hardy_WAT (hp:HardyPrior) (fp:FixedPrior) (sp:SchwarzPick) (st:StarlikePrior)
    (su:SeriesUnique) (dw:BoundaryDW) (ip:InteriorDerivativePrior)
    (sg:SingularPoisson) (pr:Privalov) (fc:FatouCauchy)
    (pq:PoissonMoments) (fu:FourierUnique) (rl:RL) (op:OriginPrior)
    (φ:ℂ→ℂ) (hf:DiskMap φ) (hrot:¬ Rotation φ) :
    ∃ S C:HardyShift.Op, HardyData φ S C ∧ WeakZero S C := by
  obtain ⟨S,C,hc⟩ := hp φ hf
  exact ⟨S,C,hc,nazarov_shapiro_WAT fp sp st su dw ip sg pr fc pq fu rl op φ hf hrot S C hc⟩

end
end WAT
