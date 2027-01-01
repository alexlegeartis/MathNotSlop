import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Tactic

noncomputable section
open Filter Finset Set Real MeasureTheory
open scoped BigOperators Topology ENNReal InnerProductSpace
namespace SplitLimit
abbrev E (d:ℕ):Type:=EuclideanSpace ℝ (Fin d)
def vec2 (x y:ℝ):E 2:=WithLp.toLp 2 ![x,y]
def vec3 (x y z:ℝ):E 3:=WithLp.toLp 2 ![x,y,z]
@[simp] lemma vec2_apply0 (x y:ℝ):vec2 x y 0=x:=rfl
@[simp] lemma vec2_apply1 (x y:ℝ):vec2 x y 1=y:=rfl
@[simp] lemma vec3_apply0 (x y z:ℝ):vec3 x y z 0=x:=rfl
@[simp] lemma vec3_apply1 (x y z:ℝ):vec3 x y z 1=y:=rfl
@[simp] lemma vec3_apply2 (x y z:ℝ):vec3 x y z 2=z:=rfl
lemma vec2_norm_le (x y:ℝ):‖vec2 x y‖≤|x|+|y|:=by
  have H0:0≤|x|+|y|:=by positivity
  apply (sq_le_sq₀ (norm_nonneg _) H0).mp
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two,vec2_apply0,vec2_apply1]
  nlinarith [sq_abs x,sq_abs y,mul_nonneg (abs_nonneg x) (abs_nonneg y)]
lemma vec2_sub (x y z w:ℝ):vec2 x y-vec2 z w=vec2 (x-z) (y-w):=by ext i; fin_cases i <;> rfl
lemma continuous_vec2:Continuous fun p:ℝ×ℝ=>vec2 p.1 p.2:=by
  apply Continuous.comp (g:=fun f:Fin 2→ℝ=>WithLp.toLp 2 f) (by fun_prop)
  apply continuous_pi; intro i; fin_cases i <;> fun_prop

structure Law (d:ℕ) where
  μ : Measure (E d)
  prob : IsProbabilityMeasure μ
  int1 : Integrable (fun x:E d=>x) μ
  int2 : Integrable (fun x:E d=>‖x‖^2) μ
  center : (∫ x:E d, x ∂μ) = 0
attribute [instance] Law.prob
@[ext] lemma Law.ext {d:ℕ} {P Q:Law d} (h:P.μ=Q.μ):P=Q:=by cases P; cases Q; cases h; rfl

def second {d:ℕ} (P:Law d):ℝ:=∫ x:E d,‖x‖^2 ∂P.μ
lemma second_nonneg {d:ℕ} (P:Law d):0≤second P:=integral_nonneg (fun _=>sq_nonneg _)
def mgf {d:ℕ} (P:Law d) (t:E d):ℝ:=∫ x,Real.exp ⟪t,x⟫_ℝ ∂P.μ

def IsCoupling {d:ℕ} (P Q:Law d) (joint:Measure (E d×E d)):Prop:=IsProbabilityMeasure joint ∧ Measure.map Prod.fst joint=P.μ ∧ Measure.map Prod.snd joint=Q.μ

def cost {d:ℕ} (joint:Measure (E d×E d)):ℝ:=Real.sqrt (∫ x:E d×E d,‖x.1-x.2‖^2 ∂joint)
def w2 {d:ℕ} (P Q:Law d):ℝ:=sInf {c:ℝ|∃ joint:Measure (E d×E d),IsCoupling P Q joint ∧ c=cost joint}

def zeroLaw (d:ℕ):Law d where
  μ:=Measure.dirac 0
  prob:=by infer_instance
  int1:=integrable_dirac (by simp)
  int2:=integrable_dirac (by simp)
  center:=by simp
lemma mgf_zero (d:ℕ) (t:E d):mgf (zeroLaw d) t=1:=by simp [mgf,zeroLaw]

-- Classical optimal transport facts for the ordinary Euclidean quadratic
-- Wasserstein metric (Villani, Optimal Transport 2009, Th.4.1, 6.9, 6.18).
-- This is NOT a contraction theorem for the split-tree recursion.
structure WassersteinFacts : Prop where
  nonneg : ∀ d (P Q:Law d),0≤w2 P Q
  zero_iff : ∀ d (P Q:Law d),w2 P Q=0 ↔ P=Q
  symmetry : ∀ d (P Q:Law d),w2 P Q=w2 Q P
  triangle : ∀ d (P Q R:Law d),w2 P R≤w2 P Q+w2 Q R
  optimal : ∀ d (P Q:Law d),∃ joint,IsCoupling P Q joint ∧ cost joint=w2 P Q
  cost_le : ∀ d (P Q:Law d) (joint:Measure (E d×E d)),IsCoupling P Q joint→w2 P Q≤cost joint
  complete : ∀ d (P:ℕ→Law d), (∀ ε:ℝ,0<ε→∃ N:ℕ,∀ n≥N,∀ m≥N,w2 (P n) (P m)<ε) →
    ∃ Q:Law d,Tendsto (fun n=>w2 (P n) Q) atTop (𝓝 0)
  weak : ∀ d (P:ℕ→Law d) (Q:Law d),Tendsto (fun n=>w2 (P n) Q) atTop (𝓝 0)→
    ∀ f:E d→ℝ,Continuous f→(∃ C:ℝ,∀ x,|f x|≤C)→Tendsto (fun n=>∫ x,f x ∂(P n).μ) atTop (𝓝 (∫ x,f x ∂Q.μ))

-- Probability integrals and centred square integrable random variables.
def L2norm {Ω:Type} [MeasurableSpace Ω] {d:ℕ} (μ:Measure Ω) (f:Ω→E d):ℝ:=Real.sqrt (∫ x,‖f x‖^2 ∂μ)
def L2OK {Ω:Type} [MeasurableSpace Ω] {d:ℕ} (μ:Measure Ω) (f:Ω→E d):Prop:=AEMeasurable f μ ∧ Integrable (fun x=>‖f x‖^2) μ

def L2Limit {Ω:Type} [MeasurableSpace Ω] {d:ℕ} (μ:Measure Ω) (f:ℕ→Ω→E d) (g:Ω→E d):Prop:=
    L2OK μ g ∧ (∀ n,L2OK μ (f n)) ∧ Tendsto (fun n=>L2norm μ (fun x=>f n x-g x)) atTop (𝓝 0)

-- Assumption package of generic L² probability-space identities, not
-- involving trees: complete L², Minkowski, dominated law continuity.
structure L2Facts : Prop where
  add_ok : ∀ {Ω:Type} [MeasurableSpace Ω] {d:ℕ} (μ:Measure Ω) (f g:Ω→E d),L2OK μ f→L2OK μ g→L2OK μ (fun x=>f x+g x)
  sub_ok : ∀ {Ω:Type} [MeasurableSpace Ω] {d:ℕ} (μ:Measure Ω) (f g:Ω→E d),L2OK μ f→L2OK μ g→L2OK μ (fun x=>f x-g x)
  triangle : ∀ {Ω:Type} [MeasurableSpace Ω] {d:ℕ} (μ:Measure Ω) (f g:Ω→E d),L2OK μ f→L2OK μ g→L2norm μ (fun x=>f x+g x)≤L2norm μ f+L2norm μ g
  congr : ∀ {Ω:Type} [MeasurableSpace Ω] {d:ℕ} (μ:Measure Ω) (f g:Ω→E d),f=ᵐ[μ]g→L2norm μ f=L2norm μ g
  unique : ∀ {Ω:Type} [MeasurableSpace Ω] {d:ℕ} (μ:Measure Ω) (f:ℕ→Ω→E d) (g h:Ω→E d),L2Limit μ f g→L2Limit μ f h→g=ᵐ[μ]h
  add_limit : ∀ {Ω:Type} [MeasurableSpace Ω] {d:ℕ} (μ:Measure Ω) (f g:ℕ→Ω→E d) (x y:Ω→E d),L2Limit μ f x→L2Limit μ g y→L2Limit μ (fun n w=>f n w+g n w) (fun w=>x w+y w)
  sub_limit : ∀ {Ω:Type} [MeasurableSpace Ω] {d:ℕ} (μ:Measure Ω) (f g:ℕ→Ω→E d) (x y:Ω→E d),L2Limit μ f x→L2Limit μ g y→L2Limit μ (fun n w=>f n w-g n w) (fun w=>x w-y w)
  const_limit : ∀ {Ω:Type} [MeasurableSpace Ω] {d:ℕ} (μ:Measure Ω) (f:Ω→E d),L2OK μ f→L2Limit μ (fun _=>f) f
  complete : ∀ {Ω:Type} [MeasurableSpace Ω] {d:ℕ} (μ:Measure Ω) (f:ℕ→Ω→E d), (∀ n,L2OK μ (f n))→(∀ ε:ℝ,0<ε→∃ N:ℕ,∀ n≥N,∀ m≥N,L2norm μ (fun x=>f n x-f m x)<ε)→∃ g,L2Limit μ f g
  norm_limit : ∀ {Ω:Type} [MeasurableSpace Ω] {d:ℕ} (μ:Measure Ω) (f:ℕ→Ω→E d) (g:Ω→E d),L2Limit μ f g→Tendsto (fun n=>L2norm μ (f n)) atTop (𝓝 (L2norm μ g))
  mean_limit : ∀ {Ω:Type} [MeasurableSpace Ω] {d:ℕ} (μ:Measure Ω),IsProbabilityMeasure μ→∀ (f:ℕ→Ω→E d) (g:Ω→E d),L2Limit μ f g→(∀ n,(∫ x,f n x ∂μ)=0)→(∫ x,g x ∂μ)=0
  map_law : ∀ {Ω:Type} [MeasurableSpace Ω] {d:ℕ} (μ:Measure Ω),IsProbabilityMeasure μ→∀ (f:Ω→E d),L2OK μ f→(∫ x,f x ∂μ)=0→∃ P:Law d,P.μ=Measure.map f μ
  law_of : ∀ {Ω:Type} [MeasurableSpace Ω] {d:ℕ} (μ:Measure Ω),IsProbabilityMeasure μ→∀ (f g:Ω→E d) (P Q:Law d),L2OK μ f→L2OK μ g→Measure.map f μ=P.μ→Measure.map g μ=Q.μ→w2 P Q≤L2norm μ (fun x=>f x-g x)
end SplitLimit
