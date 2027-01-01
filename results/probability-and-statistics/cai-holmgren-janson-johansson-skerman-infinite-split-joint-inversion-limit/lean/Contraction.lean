import Couple
import Distance

noncomputable section
open Filter Finset Set Real MeasureTheory Metric
open scoped BigOperators Topology ENNReal InnerProductSpace
namespace SplitLimit

-- Classical Banach fixed-point theorem on the complete centred W2 space.
def BanachPrior : Prop := ∀ d:ℕ,∀ T:Law d→Law d,∀ q:ℝ,0≤q→q<1→
    (∀ P Q,w2 (T P) (T Q)≤q*w2 P Q)→∃! P,T P=P

-- Standard Vitali convergence: a.s. convergence plus bounded exponential
-- moments implies L² convergence (uniform integrability of squares).
def VitaliPrior : Prop := ∀ {Ω:Type} [MeasurableSpace Ω] {d:ℕ} (μ:Measure Ω),IsProbabilityMeasure μ→
    ∀ f:ℕ→Ω→E d,∀ g:Ω→E d,(∀ n,Measurable (f n))→Measurable g→
    (∀ᵐ r ∂μ,Tendsto (fun n=>f n r) atTop (𝓝 (g r)))→
    (∃ δ C:ℝ,0<δ ∧ 0≤C ∧ ∀ n,Integrable (fun r=>Real.exp (δ*‖f n r‖)) μ ∧ (∫ r,Real.exp (δ*‖f n r‖) ∂μ)≤C)→L2Limit μ f g

lemma fixed_affine_contraction (pf:ProductFacts) (lf:L2Facts) (wf:WassersteinFacts) {d:ℕ} {a:ℝ} (ha:admissible a) (R:RootData a)
    {b:RootSpace→E d} (hb:L2OK R.μ b) {P Q X Y:Law d}
    (hX:AffineRep R.μ V b (fun _=>P) (fun _ _=>0) X)
    (hY:AffineRep R.μ V b (fun _=>Q) (fun _ _=>0) Y):w2 X Y≤Real.sqrt (gamma a/(gamma a+1))*w2 P Q:=by
  have H:=affine_compare pf lf wf R.prob (coeff_V R) (coeff_V R) hb hb (fun _=>measurable_const) (fun _=>measurable_const)
    (second_nonneg P) (second_nonneg Q) (fun _=>le_rfl) (fun _=>le_rfl) hX hY
  have H0:(fun r:RootSpace=>∑' i,V r i^2*w2 P Q^2)=(fun r=>coeffEnergy V r*w2 P Q^2):=by funext r; unfold coeffEnergy; rw [tsum_mul_right]
  simp only [sub_self,zero_pow (by decide : (2:ℕ)≠0),zero_mul,tsum_zero,integral_zero,Real.sqrt_zero,add_zero] at H
  have H1:(∫ r:RootSpace,∑' i,V r i^2*w2 P Q^2 ∂R.μ)=(gamma a/(gamma a+1))*w2 P Q^2:=by
    rw [H0,integral_mul_const]; unfold coeffEnergy; rw [R.square_mean]
  have Hz:L2norm R.μ (fun _r:RootSpace=>(0:E d))=0:=by simp [L2norm]
  -- H still has exactly the first energy term after removing zero terms.
  rw [Hz,add_zero,H1,Real.sqrt_mul (by have hg:=gamma_pos ha; positivity),Real.sqrt_sq (wf.nonneg d P Q)] at H
  exact H

theorem fixed_law (pf:ProductFacts) (lf:L2Facts) (wf:WassersteinFacts) (ban:BanachPrior) {d:ℕ} {a:ℝ} (ha:admissible a) (R:RootData a)
    {b:RootSpace→E d} (hb:L2OK R.μ b) (hbmean:(∫ r,b r ∂R.μ)=0):
    ∃! Q:Law d,AffineRep R.μ V b (fun _=>Q) (fun _ _=>0) Q:=by
  have H (P:Law d):∃ Q,AffineRep R.μ V b (fun _=>P) (fun _ _=>0) Q:=
    affine_exists pf lf R.prob (coeff_V R) hb hbmean (fun _=>P) (fun _ _=>0) (fun _=>measurable_const) (second_nonneg P) (fun _=>le_rfl)
  choose T hT using H
  let q:=Real.sqrt (gamma a/(gamma a+1))
  have hg:=gamma_pos ha
  have hq:0≤q:=Real.sqrt_nonneg _
  have hq1:q<1:=Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num; exact (div_lt_one (by positivity)).mpr (by linarith))
  obtain ⟨Q,hQ,huniq⟩:=ban d T q hq hq1 (fun P Q=>fixed_affine_contraction pf lf wf ha R hb (hT P) (hT Q))
  refine ⟨Q,by simpa only [hQ] using hT Q,?_⟩
  intro Q' hQ'; exact huniq Q' (affine_unique pf lf (hT Q') hQ')

-- Centering of the finite toll follows from actual centred child/output
-- laws; independent centered finite sums have zero mean, also in L² limit.
lemma affine_toll_center (pf:ProductFacts) (lf:L2Facts) {d:ℕ} {μ:Measure RootSpace} {a:RootSpace→ℕ→ℝ}
    (ha:CoeffOK μ a) {b:RootSpace→E d} (hb:L2OK μ b) {P:ℕ→Law d} {k:RootSpace→ℕ→ℕ}
    (hchild:ChildOK (kernelOf P k) id) {Q:Law d} (hQ:AffineRep μ a b P k Q): (∫ r,b r ∂μ)=0:=by
  obtain ⟨joint,hj,S,hS,hmap⟩:=hQ
  haveI:IsProbabilityMeasure joint:=hj.1
  have hS0:=lf.mean_limit joint hj.1 _ _ hS (fun n=>(pf.finite_variance μ (kernelOf P k) joint hj a id ha hchild (range n)).2.1)
  have hb':L2OK joint (fun w=>b w.1):=pf.pullback_ok joint Prod.fst measurable_fst _ (by rwa [hj.2.1])
  have hbmean:(∫ w,b w.1 ∂joint)=(∫ r,b r ∂μ):=by
    have H:=pf.pullback_mean joint Prod.fst measurable_fst b (by rwa [hj.2.1]); rwa [hj.2.1] at H
  have hplus:=lf.add_ok joint S (fun w=>b w.1) hS.1 hb'
  have H:(∫ w,S w+b w.1 ∂joint)=0:=by
    have HT:=integral_map (f:=fun x:E d=>x) hplus.1 (by rw [←hmap]; exact Q.int1.aestronglyMeasurable)
    rw [←hmap,Q.center] at HT; exact HT.symm
  rw [integral_add (int_of_L2 hS.1) (int_of_L2 hb'),hS0,zero_add,hbmean] at H
  exact H

-- Convergence of all pair laws given the exact actual normalized root
-- recursion and the now-proved root toll/weight estimates.
theorem convergence_pair (pf:ProductFacts) (lf:L2Facts) (wf:WassersteinFacts) {a:ℝ} (ha:admissible a) (R:RootData a)
    {ell:ℕ→ℝ} {P:ℕ→Law 2} {Z:Law 2} (hfixed:AffineRep R.μ V (B a) (fun _=>Z) (fun _ _=>0) Z)
    (hL2:L2Limit R.μ (Bn ell) (B a)) (hrec:∀ m,AffineRep R.μ (A m) (Bn ell m) P (sizes m) (P (m+1))):
    Tendsto (fun n=>w2 (P n) Z) atTop (𝓝 0):=by
  let d:=fun n=>w2 (P n) Z
  let e:=fun m=>Real.sqrt (∫ r,∑' i,(A m r i-V r i)^2*second Z ∂R.μ)+L2norm R.μ (fun r=>Bn ell m r-B a r)
  obtain ⟨κ,hκ0,hκ,hE⟩:=uniform_energy ha R
  have he0:∀ m,0≤e m:=by intro m; unfold e L2norm; positivity
  have he:Tendsto e atTop (𝓝 0):=by
    have HX: (fun m:ℕ=>∫ r,∑' i,(A m r i-V r i)^2*second Z ∂R.μ)=(fun m=>(∫ r,coeffEnergy (fun r i=>A m r i-V r i) r ∂R.μ)*second Z):=by
      funext m; simp_rw [tsum_mul_right]; rw [integral_mul_const]; rfl
    have H0: Tendsto (fun m:ℕ=>∫ r,∑' i,(A m r i-V r i)^2*second Z ∂R.μ) atTop (𝓝 0):=by rw [HX]; simpa using (energy_error_limit R).mul_const (second Z)
    have H1:=Real.continuous_sqrt.continuousAt.tendsto.comp H0
    simpa [e,Function.comp_def,Real.sqrt_zero] using H1.add hL2.2.2
  apply distance_converges R hκ0 hκ hE (fun n=>wf.nonneg 2 (P n) Z) he0 he
  intro m
  let Pm:=fun n=>P (min n m)
  have Hclip:∀ r i,Pm (sizes m r i)=P (sizes m r i):=fun r i=>congrArg P (min_eq_left (count_le ..))
  have hclipKer:kernelOf Pm (sizes m)=kernelOf P (sizes m):=by funext r i; unfold kernelOf; rw [Hclip]
  have hrep:AffineRep R.μ (A m) (Bn ell m) Pm (sizes m) (P (m+1)):=by unfold AffineRep; rw [hclipKer]; exact hrec m
  let M:=∑ n∈range (m+1),second (P n)
  have hM:0≤M:=sum_nonneg (fun _ _=>second_nonneg _)
  have hb:∀ n,second (Pm n)≤M:=fun n=>single_le_sum (f:=fun i=>second (P i)) (fun _ _=>second_nonneg _) (mem_range.mpr (Nat.lt_succ_of_le (min_le_right n m)))
  have H:=affine_compare pf lf wf R.prob (coeff_A R m) (coeff_V R) (hL2.2.1 m) hL2.1 (meas_sizes m) (fun _=>measurable_const) hM (second_nonneg Z) hb (fun _=>le_rfl) hrep hfixed
  simp_rw [Hclip] at H
  unfold e weightedDistance; linarith
end SplitLimit
