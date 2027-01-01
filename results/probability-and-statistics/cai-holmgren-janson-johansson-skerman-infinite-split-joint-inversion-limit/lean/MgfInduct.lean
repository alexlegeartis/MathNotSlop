import MgfRoot
import Mathlib.Analysis.Complex.Exponential

noncomputable section
open Filter Finset Set Real MeasureTheory
open scoped BigOperators Topology ENNReal InnerProductSpace
namespace SplitLimit

def mgfOK {d:ℕ} (P:Law d) (t:E d):Prop:=Integrable (fun x=>Real.exp ⟪t,x⟫_ℝ) P.μ

def finiteMGFTerm {d:ℕ} (b:RootSpace→E d) (a:RootSpace→ℕ→ℝ) (P:ℕ→Law d) (k:RootSpace→ℕ→ℕ) (s:RootSpace→Finset ℕ) (t:E d) (r:RootSpace):ℝ:=
  Real.exp ⟪t,b r⟫_ℝ * ∏ i∈s r,mgf (P (k r i)) (a r i • t)

-- Standard finite conditional independence: the exponential of a finite
-- sum is the product of exponentials, integrated under the conditional
-- product kernel, then over the root. A countable measurable choice of
-- finite subset is covered by disjoint partition according to that subset.
-- No uniform bound or recursive assertion is assumed here.
def FiniteMGFPrior : Prop :=
  ∀ {d:ℕ} {μ:Measure RootSpace} {joint:Measure (RootSpace×(ℕ→E d))}
      {P:ℕ→Law d} {k:RootSpace→ℕ→ℕ},
    CondProduct μ (kernelOf P k) joint→(∀ i,Measurable (fun r=>k r i))→
    ∀ (a:RootSpace→ℕ→ℝ) (b:RootSpace→E d) (s:RootSpace→Finset ℕ) (Q:Law d) (t:E d),
    (∀ i,Measurable (fun r=>a r i))→Measurable b→(∀ i,MeasurableSet {r|i∈s r})→
    Q.μ=Measure.map (fun w=>finiteSum a id (s w.1) w+b w.1) joint→
    (∀ r i,i∈s r→mgfOK (P (k r i)) (a r i • t))→
    AEStronglyMeasurable (finiteMGFTerm b a P k s t) μ ∧
    (Integrable (finiteMGFTerm b a P k s t) μ→
      mgfOK Q t ∧ mgf Q t=(∫ r,finiteMGFTerm b a P k s t r ∂μ))

lemma finite_affine_map (of:ObservationFacts) {d:ℕ} {μ:Measure RootSpace} {b:RootSpace→E d} {P:ℕ→Law d} {Q:Law d} {m:ℕ}
    (h:AffineRep μ (A m) b P (sizes m) Q):
    ∃ joint,CondProduct μ (kernelOf P (sizes m)) joint ∧ Q.μ=Measure.map (fun w=>finiteSum (A m) id (occupied (J w.1) m) w+b w.1) joint:=by
  obtain ⟨joint,hj,S,hS,hmap⟩:=h
  have he:=of.ae_limit joint hj.1 _ S _ hS (Eventually.of_forall (finiteSum_eventual m))
  exact ⟨joint,hj,hmap.trans (Measure.map_congr (he.mono (fun w hw=>congrArg (fun z=>z+b w.1) hw)))⟩

lemma mgf_nonneg {d:ℕ} (P:Law d) (t:E d):0≤mgf P t:=integral_nonneg (fun _=>Real.exp_pos _ |>.le)
lemma mgfOK_zero (d:ℕ) (t:E d):mgfOK (zeroLaw d) t:=by unfold mgfOK zeroLaw; exact integrable_dirac (by simp)

lemma finite_mgf_estimate (of:ObservationFacts) (fm:FiniteMGFPrior) {a:ℝ} (R:RootData a)
    {P:ℕ→Law 2} {m:ℕ} {K ε:ℝ} (hK:0<K) {t:E 2} (ht:‖t‖≤ε)
    (prev:∀ n≤m,∀ t:E 2,‖t‖≤ε→mgfOK (P n) t ∧ mgf (P n) t≤Real.exp (K*‖t‖^2))
    (hrec:AffineRep R.μ (A m) (Bn (ell a) m) P (sizes m) (P (m+1)))
    (hroot:Integrable (fun r=>Real.exp (rootExponent (Bn (ell a) m) m K t r)) R.μ ∧
      (∫ r,Real.exp (rootExponent (Bn (ell a) m) m K t r) ∂R.μ)≤1):
    mgfOK (P (m+1)) t ∧ mgf (P (m+1)) t≤Real.exp (K*‖t‖^2):=by
  obtain ⟨joint,hj,hmap⟩:=finite_affine_map of hrec
  let s:=fun r:RootSpace=>occupied (J r) m
  have hsel (i:ℕ):MeasurableSet {r:RootSpace|i∈s r}:=by
    have H:{r:RootSpace|i∈s r}={r:RootSpace|0<sizes m r i}:=by ext r; exact (count_pos_iff ..).symm
    rw [H]; exact (meas_sizes m i) (measurableSet_Ioi)
  have hscale (r:RootSpace) (i:ℕ):‖A m r i • t‖≤ε:=by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (A_nonneg m r i)]
    have H: A m r i≤1:=by unfold A weight; exact (div_le_one (by positivity)).mpr (by have HH:=count_le (J r) m i; exact_mod_cast (HH.trans (Nat.le_succ m)))
    exact (mul_le_of_le_one_left (norm_nonneg _) H).trans ht
  have hprev (r:RootSpace) (i:ℕ):mgfOK (P (sizes m r i)) (A m r i • t) ∧
      mgf (P (sizes m r i)) (A m r i • t)≤Real.exp (K*‖t‖^2*A m r i^2):=by
    obtain ⟨hi,hb⟩:=prev _ (sizes_le ..) _ (hscale r i)
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (A_nonneg m r i),mul_pow,show K*(A m r i^2*‖t‖^2)=K*‖t‖^2*A m r i^2 by ring] at hb
    exact ⟨hi,hb⟩
  have hfac:=fm hj (meas_sizes m) (A m) (Bn (ell a) m) s (P (m+1)) t (meas_A m) (measurable_Bn _ _) hsel hmap (fun r i _=>(hprev r i).1)
  let G:=finiteMGFTerm (Bn (ell a) m) (A m) P (sizes m) s t
  have H (r:RootSpace):0≤G r:=mul_nonneg (Real.exp_pos _).le (prod_nonneg (fun i _=>mgf_nonneg _ _))
  have HE (r:RootSpace):coeffEnergy (A m) r=∑ i∈s r,(A m r i)^2:=by
    unfold coeffEnergy s; apply tsum_eq_sum; intro i hi; rw [show A m r i=0 from weight_zero hi]; simp
  have Hbound (r:RootSpace):G r≤Real.exp (K*‖t‖^2)*Real.exp (rootExponent (Bn (ell a) m) m K t r):=by
    have HP:=prod_le_prod (s:=s r) (f:=fun i=>mgf (P (sizes m r i)) (A m r i • t)) (g:=fun i=>Real.exp (K*‖t‖^2*A m r i^2)) (fun i _=>mgf_nonneg _ _) (fun i _=>(hprev r i).2)
    unfold G finiteMGFTerm rootExponent
    rw [←Real.exp_sum,←Finset.mul_sum,←HE] at HP
    calc
      _ ≤ Real.exp ⟪t,Bn (ell a) m r⟫_ℝ * Real.exp (K*‖t‖^2*coeffEnergy (A m) r) := mul_le_mul_of_nonneg_left HP (Real.exp_pos _).le
      _ = _ := by rw [←Real.exp_add,←Real.exp_add]; congr 1; ring
  have hdom:=hroot.1.const_mul (Real.exp (K*‖t‖^2))
  have hG:Integrable G R.μ:=by
    apply hdom.mono' hfac.1
    exact Eventually.of_forall (fun r=>by rw [Real.norm_eq_abs,abs_of_nonneg (H r)]; exact Hbound r)
  obtain ⟨hQ,hQeq⟩:=hfac.2 hG
  refine ⟨hQ,?_⟩
  rw [hQeq]
  refine (integral_mono hG hdom Hbound).trans ?_
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left hroot.2 (Real.exp_pos _).le).trans_eq (mul_one _)

theorem uniform_mgf (tf:TreeFacts) (of:ObservationFacts) (fm:FiniteMGFPrior) {a:ℝ} (ha:admissible a) (R:RootData a) {P:ℕ→Law 2} {Z:Law 2} (H:PairConclusion a R P Z):
    ∃ K ε:ℝ,0<K ∧ 0<ε ∧ ∀ n (t:E 2),‖t‖≤ε→mgfOK (P n) t ∧ mgf (P n) t≤Real.exp (K*‖t‖^2):=by
  obtain ⟨K,ε,hK,hε,hroot⟩:=root_mgf_bound ha R H.toll_l2.2.1 H.toll_center H.toll_exp
  refine ⟨K,ε,hK,hε,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih=>
    by_cases hz:n=0
    · subst n
      have hP:P 0=zeroLaw 2:=Law.ext ((H.actual 0).trans (norm_zero tf a))
      rw [hP]
      intro t ht; exact ⟨mgfOK_zero _ _,by rw [mgf_zero]; exact Real.one_le_exp (by positivity)⟩
    obtain ⟨m,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hz
    intro t ht
    exact finite_mgf_estimate of fm R hK ht (fun n hn=>ih n (by omega)) (H.recurrence m) (hroot m t ht)
end SplitLimit
