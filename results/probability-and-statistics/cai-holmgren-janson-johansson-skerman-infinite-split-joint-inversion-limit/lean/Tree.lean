import RootAnalysis
import Affine
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

noncomputable section
open Filter Finset Set Real MeasureTheory
open scoped BigOperators Topology ENNReal InnerProductSpace
namespace SplitLimit

-- Actual preferential attachment tree: the vertices are inserted in
-- order 0,...,n−1. Every nonroot parent is an earlier vertex. Labels for
-- inversions are a fresh independently uniform permutation, not birth labels.
def validParent {n:ℕ} (p:Fin n→Fin n):Prop:=∀ j:Fin n,if j.val=0 then p j=j else (p j).val<j.val
def degreeBefore {n:ℕ} (p:Fin n→Fin n) (j i:Fin n):ℕ:= (univ.filter (fun k:Fin n=>0<k.val ∧ k.val<j.val ∧ p k=i)).card
def paWeight (a:ℝ) {n:ℕ} (p:Fin n→Fin n):ℝ:=by
  classical
  exact if validParent p then
  ∏ j:Fin n,if j.val=0 then 1 else (a*(degreeBefore p j (p j):ℝ)+gamma a)/((j.val:ℝ)-a) else 0

def strictAncestor {n:ℕ} (p:Fin n→Fin n) (i j:Fin n):Prop:=i≠j ∧ ∃ q∈range (n+1),0<q ∧ (p^[q]) j=i
def pathLength {n:ℕ} (p:Fin n→Fin n):ℕ:=by
  classical
  exact ((univ:Finset (Fin n×Fin n)).filter (fun (ij:Fin n×Fin n)=>strictAncestor p ij.1 ij.2)).card
def inversions {n:ℕ} (p:Fin n→Fin n) (label:Equiv.Perm (Fin n)):ℕ:=by
  classical
  exact ((univ:Finset (Fin n×Fin n)).filter (fun (ij:Fin n×Fin n)=>strictAncestor p ij.1 ij.2 ∧ label ij.2<label ij.1)).card

def rawPA (a:ℝ) (n:ℕ):Measure (E 2):=
  ∑ p:Fin n→Fin n,∑ lbl:Equiv.Perm (Fin n),ENNReal.ofReal (paWeight a p/(n.factorial:ℝ)) • Measure.dirac (vec2 (inversions p lbl) (pathLength p))
def ell (a:ℝ) (n:ℕ):ℝ:=∫ x:E 2,x 1 ∂rawPA a n
def invMean (a:ℝ) (n:ℕ):ℝ:=∫ x:E 2,x 0 ∂rawPA a n

def centeredMap (a:ℝ) (n:ℕ) (x:E 2):E 2:=vec2 ((x 0-x 1/2)/(n:ℝ)) ((x 1-ell a n)/(n:ℝ))
def normalizedPA (a:ℝ) (n:ℕ):Measure (E 2):=Measure.map (centeredMap a n) (rawPA a n)
def tripleMap (z:E 2):E 3:=vec3 (z 0+z 1/2) (z 0) (z 1)
def rawTriple (a:ℝ) (n:ℕ) (x:E 2):E 3:=vec3 ((x 0-invMean a n)/(n:ℝ)) ((x 0-x 1/2)/(n:ℝ)) ((x 1-ell a n)/(n:ℝ))
lemma triple_exact {a:ℝ} {n:ℕ} (h:invMean a n=ell a n/2) (x:E 2):tripleMap (centeredMap a n x)=rawTriple a n x:=by
  unfold tripleMap centeredMap rawTriple; rw [h]; ext i; fin_cases i <;> simp [vec2,vec3,PiLp.toLp_apply] <;> ring
lemma measurable_centeredMap (a:ℝ) (n:ℕ):Measurable (centeredMap a n):=by
  exact continuous_vec2.measurable.comp (by fun_prop : Measurable (fun x:E 2=>((x 0-x 1/2)/(n:ℝ),(x 1-ell a n)/(n:ℝ))))

-- The finite root branch recursion before centering or normalization. The
-- sum is over the actual occupied categories. Every finite tree has only
-- finitely many of them even for an infinite-dimensional split vector.
def rawKernel (a:ℝ) (m:ℕ):RootSpace→ℕ→Measure (E 2):=fun r i=>rawPA a (sizes m r i)
def rawCombine (m:ℕ) (w:RootSpace×(ℕ→E 2)):E 2:=
  vec2 ((rank m (U w.1):ℝ)+∑ i∈occupied (J w.1) m,(w.2 i) 0)
       ((m:ℝ)+∑ i∈occupied (J w.1) m,(w.2 i) 1)
def rawCenterChild (a:ℝ) (m:ℕ) (w:RootSpace×(ℕ→E 2)):RootSpace×(ℕ→E 2):=
    (w.1,fun i=>centeredMap a (sizes m w.1 i) (w.2 i))

-- Established source package only: finite-time distribution representation
-- Janson 2017 Th1.5, underlying independent branches, and fresh-uniform
-- label rank decomposition in Cai et al 2017 (one ball per vertex), with
-- Sulzbach 2016 Eq(1) mean expansion for all the same parameter cases.
-- This is about ACTUAL finite measures defined by PA transition weights;
-- no limiting law, entropy estimate, or target contraction is assumed.
structure TreeFacts : Prop where
  raw_prob : ∀ a,admissible a→∀ n,IsProbabilityMeasure (rawPA a n)
  raw_zero : ∀ a,rawPA a 0=Measure.dirac 0
  raw_one : ∀ a,rawPA a 1=Measure.dirac 0
  symmetry : ∀ a,admissible a→∀ n,invMean a n=ell a n/2
  centered_law : ∀ a,admissible a→∀ n,∃ P:Law 2,P.μ=normalizedPA a n
  mean_asymptotic : ∀ a,admissible a→∃ c:ℝ,Tendsto (residual (ell a) (gamma a) c) atTop (𝓝 0)
  raw_split : ∀ a,admissible a→∀ R:RootData a,∀ m,∃ joint:Measure (RootSpace×(ℕ→E 2)),
    CondProduct R.μ (rawKernel a m) joint ∧ AEMeasurable (rawCombine m) joint ∧ rawPA a (m+1)=Measure.map (rawCombine m) joint

lemma ell_zero (tf:TreeFacts) (a:ℝ):ell a 0=0:=by unfold ell; rw [tf.raw_zero]; simp
lemma ell_one (tf:TreeFacts) (a:ℝ):ell a 1=0:=by unfold ell; rw [tf.raw_one]; simp
lemma norm_zero (tf:TreeFacts) (a:ℝ):normalizedPA a 0=(zeroLaw 2).μ:=by
  unfold normalizedPA; rw [tf.raw_zero,Measure.map_dirac' (measurable_centeredMap a 0)]; simp [centeredMap,zeroLaw,vec2]; congr 1; ext i; fin_cases i <;> rfl
lemma norm_one (tf:TreeFacts) (a:ℝ):normalizedPA a 1=(zeroLaw 2).μ:=by
  unfold normalizedPA; rw [tf.raw_one,Measure.map_dirac' (measurable_centeredMap a 1)]; simp [centeredMap,zeroLaw,ell_one tf a,vec2]; congr 1; ext i; fin_cases i <;> rfl

-- Standard conditional-product projection for root- and coordinate-dependent
-- observation maps, and ordinary uniqueness of probability limits. This is
-- elementary finite-cylinder/Fubini bookkeeping, independent of the model.
structure ObservationFacts : Prop where
  project_dep : ∀ {A D:Type} [MeasurableSpace A] [MeasurableSpace D] (μ:Measure RootSpace) (κ:RootSpace→ℕ→Measure A)
      (joint:Measure (RootSpace×(ℕ→A))),CondProduct μ κ joint→∀ F:RootSpace→ℕ→A→D,
      (∀ i,Measurable (fun w:RootSpace×(ℕ→A)=>F w.1 i (w.2 i)))→
      CondProduct μ (fun r i=>Measure.map (F r i) (κ r i)) (Measure.map (fun w:RootSpace×(ℕ→A)=>(w.1,fun i=>F w.1 i (w.2 i))) joint)
  ae_limit : ∀ {Ω:Type} [MeasurableSpace Ω] {d:ℕ} (μ:Measure Ω),IsProbabilityMeasure μ→∀ (f:ℕ→Ω→E d) (g h:Ω→E d),
    L2Limit μ f g→(∀ᵐ w ∂μ,Tendsto (fun n=>f n w) atTop (𝓝 (h w)))→g=ᵐ[μ]h

lemma rawChild_meas (a:ℝ) (m i:ℕ):Measurable (fun w:RootSpace×(ℕ→E 2)=>centeredMap a (sizes m w.1 i) (w.2 i)):=by
  have hn:Measurable (fun w:RootSpace×(ℕ→E 2)=>(sizes m w.1 i:ℝ)):=(measurable_of_countable (fun n:ℕ=>(n:ℝ))).comp ((meas_sizes m i).comp measurable_fst)
  have he:Measurable (fun w:RootSpace×(ℕ→E 2)=>ell a (sizes m w.1 i)):=(measurable_of_countable (ell a)).comp ((meas_sizes m i).comp measurable_fst)
  have hx:Measurable (fun w:RootSpace×(ℕ→E 2)=>(w.2 i) 0):=by fun_prop
  have hy:Measurable (fun w:RootSpace×(ℕ→E 2)=>(w.2 i) 1):=by fun_prop
  exact continuous_vec2.measurable.comp (((hx.sub (hy.div_const 2)).div hn).prodMk ((hy.sub he).div hn))
end SplitLimit
