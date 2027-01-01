import Normalize
import Contraction

noncomputable section
open Filter Finset Set Real MeasureTheory
open scoped BigOperators Topology ENNReal InnerProductSpace
namespace SplitLimit
structure PairConclusion (a:ℝ) (R:RootData a) (P:ℕ→Law 2) (Z:Law 2):Prop where
  actual : ∀ n,(P n).μ=normalizedPA a n
  recurrence : ∀ m,AffineRep R.μ (A m) (Bn (ell a) m) P (sizes m) (P (m+1))
  fixed : AffineRep R.μ V (B a) (fun _=>Z) (fun _ _=>0) Z
  unique : ∀ Z':Law 2,AffineRep R.μ V (B a) (fun _=>Z') (fun _ _=>0) Z'→Z'=Z
  conv : Tendsto (fun n=>w2 (P n) Z) atTop (𝓝 0)
  toll_l2 : L2Limit R.μ (Bn (ell a)) (B a)
  toll_center : ∀ m,(∫ r,Bn (ell a) m r ∂R.μ)=0
  limit_center : (∫ r,B a r ∂R.μ)=0
  toll_exp : ∃ δ C:ℝ,0<δ ∧ 0≤C ∧ ∀ m,Integrable (fun r=>Real.exp (δ*‖Bn (ell a) m r‖)) R.μ ∧ (∫ r,Real.exp (δ*‖Bn (ell a) m r‖) ∂R.μ)≤C

theorem pair_conclusion (tf:TreeFacts) (of:ObservationFacts) (pf:ProductFacts) (lf:L2Facts) (wf:WassersteinFacts) (ban:BanachPrior) (vit:VitaliPrior)
    {a:ℝ} (ha:admissible a) (R:RootData a):∃ P Z,PairConclusion a R P Z:=by
  obtain ⟨c,hr⟩:=tf.mean_asymptotic a ha
  obtain ⟨M,hM,hbound⟩:=bounded_of_zero_limit hr
  have hexp:=toll_exp_bound ha R hM (ell_one tf a) hbound
  have hL2:=vit R.μ R.prob (Bn (ell a)) (B a) (measurable_Bn _) (measurable_B a) (ae_toll_limit R hM hr hbound) hexp
  choose P hP using tf.centered_law a ha
  have hrec (m:ℕ):AffineRep R.μ (A m) (Bn (ell a) m) P (sizes m) (P (m+1)):=normalized_rec tf of pf lf ha R hP m (hL2.2.1 m)
  have hc (m:ℕ):(∫ r,Bn (ell a) m r ∂R.μ)=0:=by
    obtain ⟨M,hM,hM'⟩:=clip_bound P m
    exact affine_toll_center pf lf (coeff_A R m) (hL2.2.1 m) (childOK_id _ _ (meas_sizes m) hM hM') ((affine_clip).mp (hrec m))
  have hbc:=lf.mean_limit R.μ R.prob _ _ hL2 hc
  obtain ⟨Z,hZ,huniq⟩:=fixed_law pf lf wf ban ha R hL2.1 hbc
  exact ⟨P,Z,hP,hrec,hZ,fun Z' h=>huniq Z' h,convergence_pair pf lf wf ha R hZ hL2 hrec,hL2,hc,hbc,hexp⟩
end SplitLimit
