import GroupBounds
import TimeLaw

noncomputable section
open Filter MeasureTheory Set Finset
open scoped ENNReal BigOperators Topology
namespace PairSampling

-- Exact older Poisson embedding: split the stream by color, each color's
-- second arrival has Gamma(shape 2, rate sqrt(w_i)); the product of their
-- survivals is exp(-sum of cumulative losses). The scale is immaterial to
-- the winner. For countably many colors, use the monotone intersection and
-- summable rates. This predicate specifies the actual winning-color law
-- by the survival functions of the two disjoint groups (not an inequality).
def RaceSpec (w y:Dist) : Prop :=
    (∀ i,w.p i=0 → y.p i=0) ∧
    (∀ i j,w.p i=w.p j → y.p i=y.p j) ∧
    ∀ B:Set ℕ,0<mass w.p B → mass w.p B<1 →
      ∃ U V:TimeLaw, (∀ t:ℝ,0<t → surv U t=groupSurv w B t) ∧
        (∀ t:ℝ,0<t → surv V t=groupSurv w Bᶜ t) ∧ mass y.p B=race U V
-- Earlier Poisson model of Arratia--DeSalvo §7 Theorem 2 proof (pp.14--15)
-- and Eq.(5) for equal rates. The countable extension is the usual split
-- Poisson stream with summable intensities and continuity of probability
-- for countable intersections. It gives the actual law, no TV bound.
def PoissonRacePrior : Prop := ∀ w:Dist,Valid w → ∃ y:Dist,RaceSpec w y

def gammaSurv (r t:ℝ) : ℝ := Real.exp (-r*t)*(1+r*t)
def gammaDensity (r t:ℝ) : ℝ := if 0<t then r^2*t*Real.exp (-r*t) else 0
def expectation (U:TimeLaw) (f:ℝ→ℝ) : ℝ := ∫ t,f t ∂U.μ
-- Classical gamma distribution (source p.15, just before Eq.(24)): second
-- arrival in rate r>0 Poisson process has this survival and density. The
-- expectation identity is simply integration against the density.
def GammaSpec (r:ℝ) (U:TimeLaw) : Prop := (∀ t:ℝ,0<t → surv U t=gammaSurv r t) ∧
    ∀ f:ℝ→ℝ, Measurable f → (∀ t,0≤f t ∧ f t≤1) →
      expectation U f=∫ t in Ioi (0:ℝ), f t*(r^2*t*Real.exp (-r*t))
def GammaPrior : Prop := ∀ r:ℝ,0<r → ∃ U:TimeLaw,GammaSpec r U

lemma loss_exp {t z:ℝ} (ht:0<t) (hz:0≤z) : Real.exp (-loss t z)=gammaSurv (Real.sqrt z) t := by
  unfold loss gammaSurv
  rw [neg_sub,sub_eq_add_neg,Real.exp_add,Real.exp_log (by positivity : 0<1+t*Real.sqrt z)]
  ring_nf
lemma surv_of_bounded_group (w:Dist) (B:Set ℕ) {t:ℝ} (ht:0<t) (hb:0<mass w.p B) :
    groupSurv w B t≤gammaSurv (Real.sqrt (mass w.p B)) t := by
  rw [groupSurv,if_pos ht,←loss_exp ht hb.le]
  exact Real.exp_le_exp.mpr (neg_le_neg (group_concentrate w B ht hb))
lemma surv_of_bounded_group_strict (w:Dist) (B:Set ℕ) {t:ℝ} (ht:0<t) (hb:0<mass w.p B)
    {i:ℕ} (hi:0<mask w.p B i) (hil:mask w.p B i<mass w.p B) :
    groupSurv w B t<gammaSurv (Real.sqrt (mass w.p B)) t := by
  rw [groupSurv,if_pos ht,←loss_exp ht hb.le]
  exact Real.exp_lt_exp.mpr (neg_lt_neg (group_concentrate_strict w B ht hb hi hil))

def dustSurv (a t:ℝ) : ℝ := if 0<t then Real.exp (-t^2*a/2) else 1
def equalSurv (n:ℕ) (a t:ℝ) : ℝ := if 0<t then Real.exp (-(n:ℝ)*loss t (a/n)) else 1
lemma dustSurv_measurable (a:ℝ) : Measurable (dustSurv a) := by unfold dustSurv; exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const
lemma equalSurv_measurable (n:ℕ) (a:ℝ) : Measurable (equalSurv n a) := by
  unfold equalSurv loss; exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const
lemma dustSurv_bounds {a:ℝ} (ha:0≤a) : ∀ t,0≤dustSurv a t ∧ dustSurv a t≤1 := by
  intro t; unfold dustSurv; split <;> constructor <;> try positivity
  · apply Real.exp_le_one_iff.mpr; nlinarith [mul_nonneg (sq_nonneg t) ha]
  · linarith
lemma equalSurv_bounds (n:ℕ) (a:ℝ) : ∀ t,0≤equalSurv n a t ∧ equalSurv n a t≤1 := by
  intro t; unfold equalSurv; split_ifs with ht
  · constructor
    · positivity
    · apply Real.exp_le_one_iff.mpr; exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg n)) (loss_nonneg ht.le)
  · simp
lemma surv_dust_lower (w:Dist) (B:Set ℕ) {t:ℝ} (ht:0<t) (hb:0<mass w.p B) :
    dustSurv (mass w.p B) t<groupSurv w B t := by
  rw [dustSurv,groupSurv,if_pos ht,if_pos ht]
  exact Real.exp_lt_exp.mpr (by linarith [group_dust_strict w B ht hb])
lemma surv_equal_lower (w:Dist) (B:Set ℕ) (s:Finset ℕ) {n:ℕ} (hn:0<n) (hs:s.card≤n)
    (hsupp:∀ i∉s,mask w.p B i=0) {t:ℝ} (ht:0<t) (ha:0<mass w.p B) :
    equalSurv n (mass w.p B) t≤groupSurv w B t := by
  rw [equalSurv,groupSurv,if_pos ht,if_pos ht]
  exact Real.exp_le_exp.mpr (by linarith [finite_equalize w B s hn hs hsupp ht ha])
lemma surv_equal_lower_strict (w:Dist) (B:Set ℕ) (s:Finset ℕ) {n:ℕ} (hn:0<n) (hs:s.card≤n)
    (hsupp:∀ i∉s,mask w.p B i=0) {t:ℝ} (ht:0<t) (ha:0<mass w.p B)
    (hbad:s.card<n ∨ ∃ i∈s,mask w.p B i≠mass w.p B/n) :
    equalSurv n (mass w.p B) t<groupSurv w B t := by
  rw [equalSurv,groupSurv,if_pos ht,if_pos ht]
  exact Real.exp_lt_exp.mpr (by linarith [finite_equalize_strict w B s hn hs hsupp ht ha hbad])
lemma bounded_integrable (U:TimeLaw) {f:ℝ→ℝ} (hf:Measurable f) (hb:∀t,0≤f t ∧ f t≤1) : Integrable f U.μ := by
  apply (integrable_const (1:ℝ)).mono' hf.aestronglyMeasurable
  exact Eventually.of_forall (fun t=>by rw [Real.norm_eq_abs,abs_of_nonneg (hb t).1]; exact (hb t).2)
lemma expect_le (U:TimeLaw) {f g:ℝ→ℝ} (hf:Measurable f) (hg:Measurable g)
    (bf:∀t,0≤f t ∧ f t≤1) (bg:∀t,0≤g t ∧ g t≤1) (h:∀t,0<t → f t≤g t) :
    expectation U f≤expectation U g := integral_mono_ae (bounded_integrable U hf bf) (bounded_integrable U hg bg) ((time_positive_ae U).mono h)
lemma expect_lt (U:TimeLaw) {f g:ℝ→ℝ} (hf:Measurable f) (hg:Measurable g)
    (bf:∀t,0≤f t ∧ f t≤1) (bg:∀t,0≤g t ∧ g t≤1) (h:∀t,0<t → f t<g t) :
    expectation U f<expectation U g := by
  have hdiff := (bounded_integrable U hg bg).sub (bounded_integrable U hf bf)
  have hpos : 0≤ᵐ[U.μ] (fun t=>g t-f t) := (time_positive_ae U).mono (fun t ht=>sub_nonneg.mpr (h t ht).le)
  have hn : 0<U.μ (Function.support (fun t=>g t-f t)) := by
    have H:=measure_mono (μ:=U.μ) (show Ioi (0:ℝ)⊆Function.support (fun t=>g t-f t) from fun t ht=>(sub_pos.mpr (h t ht)).ne')
    rw [U.positive] at H; exact zero_lt_one.trans_le H
  have H := (integral_pos_iff_support_of_nonneg_ae hpos hdiff).mpr hn
  rw [integral_sub (bounded_integrable U hg bg) (bounded_integrable U hf bf)] at H
  exact sub_pos.mp H
lemma expect_eq_pos (U:TimeLaw) {f g:ℝ→ℝ} (h:∀t:ℝ,0<t → f t=g t) : expectation U f=expectation U g :=
  integral_congr_ae ((time_positive_ae U).mono h)
lemma race_first_le (U U' V:TimeLaw) (h:∀t:ℝ,0<t → surv U t≤surv U' t) : race U' V≤race U V := by
  have H:=race_second_le V U U' h
  linarith [race_complement U V,race_complement U' V]
lemma race_first_lt (U U' V:TimeLaw) (h:∀t:ℝ,0<t → surv U t<surv U' t) : race U' V<race U V := by
  have H:=race_second_lt V U U' h
  linarith [race_complement U V,race_complement U' V]

lemma pos_group_mass_bounds {w y:Dist} (spec:RaceSpec w y) (hd:0<discrepancy w y) :
    0<mass w.p (positiveGroup w y) ∧ mass w.p (positiveGroup w y)<1 := by
  let B:=positiveGroup w y
  have hb:0<mass w.p B:=by dsimp [discrepancy] at hd; linarith [mass_nonneg y.nonneg B]
  have hw:=mass_add_compl w.nonneg w.total.summable B
  rw [w.total.tsum_eq] at hw
  have hy:=mass_add_compl y.nonneg y.total.summable B
  rw [y.total.tsum_eq] at hy
  refine ⟨hb,?_⟩
  by_contra! h
  have hz:mass w.p Bᶜ=0:=by linarith [mass_nonneg w.nonneg Bᶜ]
  have he (i:ℕ) : mask y.p Bᶜ i=0 := by
    by_cases H:i∈B
    · simp [mask,H]
    · have hwi : w.p i=0:=by
        have H' := masked_le_mass w Bᶜ i
        rw [hz] at H'; simp [mask,H] at H'; exact le_antisymm H' (w.nonneg i)
      simp [mask,H,spec.1 i hwi]
  have hyz:mass y.p Bᶜ=0:=by simp [mass,he]
  dsimp [discrepancy] at hd; linarith
end PairSampling
