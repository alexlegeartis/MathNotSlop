import Kernels
import Weights
import Moments
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
open Set MeasureTheory Real
open scoped ENNReal BigOperators
namespace Pickands

/-- Actual exponential distribution of rate a, defined by its standard
Lebesgue density; not an abstract expectation oracle. -/
def expLaw (a:ℝ):Measure ℝ :=
  volume.withDensity (fun s:ℝ=>if 0≤s then ENNReal.ofReal (a*Real.exp (-(a*s))) else 0)

def expSample (n:ℕ):Measure (Sample n):=Measure.pi (fun _:Fin n=>expLaw 1)

lemma measurable_g (γ:ℝ):Measurable (g γ):=by
  by_cases h:γ=0
  · have he:g γ=id:=by funext s; simp [g,h]
    rw [he]; exact measurable_id
  · have he:g γ=(fun s=>(Real.exp (γ*s)-1)/γ):=by funext s; simp [g,h]
    rw [he]; fun_prop

lemma measurable_h : Measurable (fun p:ℝ×ℝ=>h p.1 p.2):=by
  unfold h
  fun_prop

lemma measurable_K : Measurable (fun p:ℝ×ℝ×ℝ=>K p.1 p.2.1 p.2.2):=by
  simp only [K,Kord,mid,low,high]
  fun_prop

def gpLaw (γ:ℝ):Measure ℝ:=Measure.map (g γ) (expLaw 1)
def gpSample (n:ℕ) (γ:ℝ):Measure (Sample n):=Measure.pi (fun _:Fin n=>gpLaw γ)

def couple {n:ℕ} (γ:ℝ) (x:Sample n):Sample n:=fun i=>g γ (x i)
lemma measurable_couple (n:ℕ) (γ:ℝ):Measurable (@couple n γ):=by
  exact measurable_pi_lambda _ (fun i=>(measurable_g γ).comp (measurable_pi_apply i))

def pairOrder (x y:ℝ):ℝ×ℝ:=(min x y,max x y)
def tripleExcess (a b c:ℝ):ℝ×ℝ:=(mid a b c-low a b c,high a b c-low a b c)
lemma measurable_pairOrder:Measurable (fun p:ℝ×ℝ=>pairOrder p.1 p.2):=by
  unfold pairOrder
  fun_prop
lemma measurable_excess:Measurable (fun p:ℝ×ℝ×ℝ=>tripleExcess p.1 p.2.1 p.2.2):=by
  unfold tripleExcess mid low high
  fun_prop

/-- Only established elementary probability facts about exponential
samples are external typed inputs: probability normalization and tail,
coordinate/product law, memoryless exponential minimum and spacing laws,
sorted excess law of three exponentials, sorted-sample order-spacing
law, and independent variance addition of an arbitrary weighted sum.
No GP kernel, unbiasedness, asymptotic estimate or special combinatorial
coefficient appears among the assumptions. -/
structure KnownExp where
  prob : ∀ a:ℝ,0<a→IsProbabilityMeasure (expLaw a)
  sample_prob : ∀ n:ℕ,IsProbabilityMeasure (expSample n)
  tail : ∀ a x:ℝ,0<a→0≤x→expLaw a (Ioi x)=ENNReal.ofReal (Real.exp (-(a*x)))
  positive : ∀ a:ℝ,0<a→∀ᵐ x ∂expLaw a,0<x
  pos_distinct : ∀ n:ℕ,∀ᵐ x ∂expSample n,
    (∀ i:Fin n,0<x i) ∧ (∀ i j:Fin n,i≠j→x i≠x j)
  product_map : ∀ n:ℕ,∀ f:ℝ→ℝ,Measurable f→
    Measure.map (fun x:Sample n=>fun i=>f (x i)) (expSample n)=
      Measure.pi (fun _:Fin n=>Measure.map f (expLaw 1))
  coord : ∀ n:ℕ,∀ i:Fin n,Measure.map (fun x:Sample n=>x i) (expSample n)=expLaw 1
  min_pair : ∀ n:ℕ,∀ i j:Fin n,i≠j→
    Measure.map (fun x:Sample n=>min (x i) (x j)) (expSample n)=expLaw 2
  gap_pair : ∀ n:ℕ,∀ i j:Fin n,i≠j→
    Measure.map (fun x:Sample n=>|x j-x i|) (expSample n)=expLaw 1
  excess_triple : ∀ n:ℕ,∀ i j k:Fin n,i≠j→i≠k→j≠k→
    Measure.map (fun x:Sample n=>tripleExcess (x i) (x j) (x k)) (expSample n)=
      Measure.map (fun x:Sample n=>pairOrder (x i) (x j)) (expSample n)
  exp_id_L2 : ∀ a:ℝ,0<a→L2 (expLaw a) (fun x:ℝ=>x)
  exp_log_L2 : L2 (expLaw 1) Real.log
  exp_mean : ∀ a:ℝ,0<a→mean (expLaw a) (fun x:ℝ=>x)=1/a
  /- Exponential order-statistic density factorization: the normalized
     successive sorted spacings are iid rate-one exponentials. -/
  order_law : ∀ n:ℕ,∃ ord:Sample n→Sample n,
    Measurable ord ∧ (∀ x,Monotone (ord x)) ∧
    (∀ x,∃ e:Equiv.Perm (Fin n),ord x=x∘e) ∧
    Measure.map ord (expSample n)=Measure.map (@normCumulative n) (expSample n)
  weighted_variance : ∀ n:ℕ,∀ a:Sample n,
    L2 (expSample n) (fun x:Sample n=>∑ i:Fin n,a i*x i) ∧
    variance (expSample n) (fun x:Sample n=>∑ i:Fin n,a i*x i)=∑ i:Fin n,(a i)^2

lemma gp_coupling (E:KnownExp) (n:ℕ) (γ:ℝ):
    Measure.map (@couple n γ) (expSample n)=gpSample n γ :=
  E.product_map n (g γ) (measurable_g γ)

/-- Exact positive survival in the *standard* GP model, all real shapes,
with known zero lower endpoint. -/
theorem gp_survival (E:KnownExp) {γ x:ℝ} (hx:0≤x) (h:0<1+γ*x) :
    gpLaw γ (Ioi x)=ENNReal.ofReal (if γ=0 then Real.exp (-x) else (1+γ*x)^(-1/γ)):=by
  by_cases hγ:γ=0
  · subst γ
    rw [gpLaw,Measure.map_apply (measurable_g 0) measurableSet_Ioi,if_pos rfl]
    have he:(g 0 ⁻¹' Ioi x)=Ioi x:=by ext s; simp [g]
    rw [he,E.tail 1 x (by norm_num) hx]
    simp
  · let t:=Real.log (1+γ*x)/γ
    have ht:g γ t=x:=by
      rw [g,if_neg hγ]
      have he:γ*t=Real.log (1+γ*x):=by dsimp [t]; field_simp [hγ]
      rw [he,Real.exp_log h]
      field_simp [hγ] <;> ring
    have ht0:0≤t:=by
      by_contra! hneg
      have hlt:=g_strictMono γ hneg
      rw [ht,g_at_zero] at hlt
      linarith
    have hpre:g γ ⁻¹' Ioi x=Ioi t:=by
      ext s
      change x<g γ s ↔ t<s
      rw [←ht]
      exact (g_strictMono γ).lt_iff_lt
    rw [gpLaw,Measure.map_apply (measurable_g γ) measurableSet_Ioi,hpre,
      E.tail 1 t (by norm_num) ht0,if_neg hγ]
    congr 1
    rw [Real.rpow_def_of_pos h]
    congr 1
    dsimp [t]
    ring

theorem gp_beyond_endpoint {γ x:ℝ} (hγ:γ<0) (hx:-(1/γ)≤x):
    gpLaw γ (Ioi x)=0:=by
  rw [gpLaw,Measure.map_apply (measurable_g γ) measurableSet_Ioi]
  have hpre:g γ ⁻¹' Ioi x=∅:=by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro s hs
    have hlt:g γ s< -(1/γ):=by
      rw [g,if_neg hγ.ne]
      exact (div_lt_iff_of_neg hγ).mpr (by
        field_simp [hγ.ne]
        linarith [Real.exp_pos (γ*s)])
    exact (not_lt_of_ge (hlt.le.trans hx)) hs
  simp [hpre]

#print axioms gp_survival
#print axioms gp_beyond_endpoint
end Pickands
