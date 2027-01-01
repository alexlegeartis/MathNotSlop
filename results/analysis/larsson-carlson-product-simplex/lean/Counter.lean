import Shell
import Product
import Tests
import Box
import Tails
import Mathlib.Analysis.PSeries
open scoped NNReal ENNReal BigOperators
open MeasureTheory Set Filter Topology Finset
namespace Carlson
noncomputable section

local instance (E:Set ℤ) (j:ℤ) : Decidable (j∈E) := Classical.propDecidable _
def unitMass (j:ℤ) : ℝ≥0 := if j=0 then 1 else 0
def geometricMass (j:ℤ) : ℝ≥0 := if 0≤j then (2:ℝ≥0)^(-(j:ℝ)) else 0
def geometricWeight (c:ℝ) (j:ℤ) : ℝ≥0 := (2:ℝ≥0)^(c*(j:ℝ))
def polyBase (j:ℤ) : ℝ≥0 := (1+|(j:ℝ)|).toNNReal
def polyWeight (a:ℝ) (j:ℤ) : ℝ≥0 := polyBase j^(-a)
lemma polyBase_coe (j:ℤ) : (polyBase j:ℝ)=1+|(j:ℝ)| := by
  exact Real.coe_toNNReal _ (add_nonneg zero_le_one (abs_nonneg _))
lemma polyBase_ge (j:ℤ) : 1≤polyBase j := by apply NNReal.coe_le_coe.mp; rw [polyBase_coe]; norm_num
lemma polyWeight_le {a:ℝ} (ha:0≤a) (j:ℤ) : polyWeight a j≤1 := by
  unfold polyWeight; simpa using NNReal.rpow_le_rpow_of_exponent_le (polyBase_ge j) (neg_nonpos.mpr ha)
lemma poly_summable {r:ℝ} (hr:1<r) : Summable (fun j:ℤ=>(polyBase j:ℝ)^(-r)) := by
  have hs : Summable (fun n:ℕ=>((n:ℝ)+1)^(-r)) :=
    (summable_nat_add_iff (f:=fun n:ℕ=>(n:ℝ)^(-r)) 1).2 (Real.summable_nat_rpow.mpr (by linarith)) |>.congr (by intro n; simp)
  rw [summable_int_iff_summable_nat_and_neg]
  constructor <;> simpa [polyBase_coe,abs_of_nonneg,add_comm] using hs
lemma geo_summable {r:ℝ} (hr:0<r) : Summable (fun j:ℤ=>if 0≤j then (2:ℝ)^(-r*(j:ℝ)) else 0) := by
  apply Summable.of_nonneg_of_le (f:=CarlsonTails.decay (r*Real.log 2))
  · intro j; split_ifs <;> positivity
  · intro j; split_ifs with hj
    · unfold CarlsonTails.decay; rw [abs_of_nonneg (by exact_mod_cast hj),Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]; apply Real.exp_le_exp.mpr; ring_nf; linarith
    · exact (Real.exp_pos _).le
  · exact CarlsonTails.decay_sum (mul_pos hr (Real.log_pos (by norm_num)))
lemma geometric_total : atomic geometricMass univ<∞ := by
  rw [atomic_apply]
  simp only [Set.indicator_univ]
  have hs := (geo_summable (show (0:ℝ)<1 by norm_num)).tsum_ofReal_lt_top
  convert hs using 2
  funext j
  by_cases hj:0≤j
  · simp only [geometricMass,hj,if_true,neg_mul,one_mul]
    rw [←ENNReal.ofReal_coe_nnreal,NNReal.coe_rpow]; norm_num
  · simp [geometricMass,hj]
lemma geometric_integrable {d c:ℝ} (hc:0≤c) (hcd:c<d) : L d (atomic geometricMass) (geometricWeight c)<∞ := by
  have hd := hc.trans_lt hcd
  rw [L_atomic hd]
  apply ENNReal.rpow_lt_top_of_nonneg hd.le
  have hs:= (geo_summable (show 0<1-c/d by exact sub_pos.mpr ((div_lt_iff₀ hd).2 (by simpa using hcd)))).tsum_ofReal_ne_top
  convert hs using 2
  funext j
  by_cases hj:0≤j
  · simp [geometricMass,geometricWeight,hj,←ENNReal.ofReal_coe_nnreal,NNReal.coe_rpow]
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (inv_nonneg.mpr hd.le),←ENNReal.ofReal_mul (by positivity),←Real.rpow_mul (by norm_num : (0:ℝ)≤2),←Real.rpow_add (by norm_num : (0:ℝ)<2)]
    congr 2; ring
  · simp [geometricMass,hj]
lemma poly_integrable {d a:ℝ} (hd:0≤d) (ha:d<a) : L d (atomic (fun _=>1)) (polyWeight a)<∞ := by
  rcases hd.eq_or_lt with he|he
  · rw [←he]
    exact ((L_sup_bound (μ:=atomic (fun _=>1)) (f:=polyWeight a) (H:=1)).2 (Eventually.of_forall (polyWeight_le (hd.trans ha.le)))).trans_lt ENNReal.coe_lt_top
  · rw [L_atomic he]
    apply ENNReal.rpow_lt_top_of_nonneg he.le
    have hs := (poly_summable (show 1<a/d by exact (lt_div_iff₀ he).2 (by simpa using ha))).tsum_ofReal_ne_top
    convert hs using 2
    funext j
    simp [polyWeight,←ENNReal.ofReal_coe_nnreal,NNReal.coe_rpow]
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (inv_nonneg.mpr he.le),←Real.rpow_mul (by positivity : 0≤(polyBase j:ℝ))]
    congr 2; ring
lemma unit_total : atomic unitMass univ=1 := by
  rw [atomic_apply]; simp only [Set.indicator_univ]
  rw [tsum_eq_single 0] <;> simp [unitMass]
lemma one_unit_integrable {d:ℝ} (hd:0≤d) : L d (atomic unitMass) (fun _=>1)<∞ := by
  have he := L_indicator (μ:=atomic unitMass) hd (E:=univ) MeasurableSet.univ (by rw [unit_total]; simp) 1
  simp [indic,unit_total] at he
  simp [he]

lemma const_weights_B (p:Params) (b:ℤ→ℝ≥0) : B p (discreteWeights (fun _=>1) (fun _=>1) b (fun _=>zero_lt_one) (fun _=>zero_lt_one))=b := by
  funext j; simp [B,discreteWeights]

def oneBadMass {k:ℕ} (i:Fin k) (v:Fin k) : ℤ→ℝ≥0 := if v=i then geometricMass else unitMass
def oneBadWeights {k:ℕ} (i:Fin k) (c:ℝ) (v:Fin k) : Weights ℤ :=
  discreteWeights (fun _=>1) (fun _=>1) (if v=i then geometricWeight c else fun _=>1) (fun _=>zero_lt_one) (fun _=>zero_lt_one)
lemma oneBad_hyp {p:Params} {k:ℕ} {s:Fin k→ℝ} (hs:∀ i,0≤s i) {i:Fin k} {c:ℝ}
    (hc:0≤c) (hcs:c<s i) : ∀ v, L (s v) (atomic (oneBadMass i v)) (B p (oneBadWeights i c v))<∞ ∧
      ∃ M:ℝ≥0,∀ m:ℤ, atomic (oneBadMass i v) (shell (oneBadWeights i c v) m)≤(M:ℝ≥0∞) := by
  intro v
  have ht : atomic (oneBadMass i v) univ<∞ := by by_cases h:v=i <;> simp [oneBadMass,h,geometric_total,unit_total]
  refine ⟨?_,(atomic (oneBadMass i v) univ).toNNReal,fun m=>by rw [ENNReal.coe_toNNReal ht.ne]; exact measure_mono (subset_univ _)⟩
  rw [oneBadWeights,const_weights_B]
  by_cases h:v=i
  · subst v; simp [oneBadMass,geometric_integrable hc hcs]
  · simp [oneBadMass,h,one_unit_integrable (hs v)]
/-- The special atomic products are enough to force the entire region. -/
def SpecialUniversal (p:Params) (k:ℕ) (s:Fin k→ℝ) : Prop :=
  ∀ (m:Fin k→ℤ→ℝ≥0) (w:Fin k→Weights ℤ),
    (∀ i, L (s i) (atomic (m i)) (B p (w i))<∞ ∧
      ∃ M:ℝ≥0,∀ j:ℤ,atomic (m i) (shell (w i) j)≤(M:ℝ≥0∞)) →
    Holds p (Measure.pi (fun i=>atomic (m i))) (productWeights w)

lemma special_of_universal {p:Params} {k:ℕ} {s:Fin k→ℝ} (h:Universal p k s) :
    SpecialUniversal p k s := by
  intro m w hw
  exact universal_special h (fun i=>atomic (m i)) w hw

lemma oneBad_fail {p:Params} {k:ℕ} {s:Fin k→ℝ} (hs:∀ i,0≤s i) {i:Fin k} (hi:p.dq<s i) : ¬SpecialUniversal p k s := by
  intro hu
  let c:ℝ := (p.dq+s i)/2
  have hqc : p.dq<c := by dsimp [c]; linarith
  have hcs : c<s i := by dsimp [c]; linarith
  have hc : 0≤c := p.dq_nonneg.trans hqc.le
  obtain ⟨A,hA⟩ := hu (oneBadMass i) (oneBadWeights i c) (oneBad_hyp hs hc hcs)
  obtain ⟨n,hn⟩:= exp_unbounded (sub_pos.mpr hqc) (A:ℝ)
  let x : Fin k→ℤ := fun v=>if v=i then (n:ℤ) else 0
  let E : Set (Fin k→ℤ):={x}
  have hm : Measure.pi (fun v=>atomic (oneBadMass i v)) E=(geometricMass (n:ℤ):ℝ≥0∞) := by
    unfold E; rw [product_atom_single,Finset.prod_eq_single i]
    · simp [oneBadMass,x]
    · intro v hv hvi; simp [oneBadMass,x,unitMass,hvi]
    · simp
  have ht : Measure.pi (fun v=>atomic (oneBadMass i v)) E≠0 := by
    rw [hm]
    apply ENNReal.coe_ne_zero.mpr
    rw [geometricMass,if_pos (Int.natCast_nonneg n)]
    exact (NNReal.rpow_pos (by norm_num : (0:ℝ≥0)<2)).ne'
  have hfin : Measure.pi (fun v=>atomic (oneBadMass i v)) E≠∞ := by rw [hm]; exact ENNReal.coe_ne_top
  have hw : (productWeights (oneBadWeights i c)).w x=geometricWeight c (n:ℤ) := by
    change (∏ v,(oneBadWeights i c v).w (x v))=geometricWeight c (n:ℤ)
    rw [Finset.prod_eq_single i]
    · simp [oneBadWeights,discreteWeights,x]
    · intro v hv hvi; simp [oneBadWeights,discreteWeights,x,hvi]
    · simp
  have H := indicator_test hA (E:=E) (measurableSet_singleton x) ht hfin
    (c:=geometricWeight c (n:ℤ)) (fun y hy=>by have : y=x:=hy; subst y; rw [hw])
    (fun y hy=>by simp [productWeights,oneBadWeights,discreteWeights])
    (fun y hy=>by simp [productWeights,oneBadWeights,discreteWeights])
  rw [hm,ENNReal.toNNReal_coe,geometricMass,if_pos (Int.natCast_nonneg n),geometricWeight,Int.cast_natCast,←NNReal.rpow_mul,←NNReal.rpow_add (by norm_num : (2:ℝ≥0)≠0),show c*(n:ℝ)+(-(n:ℝ))*p.dq=(n:ℝ)*(c-p.dq) by ring] at H
  have H' := NNReal.coe_le_coe.mpr H
  rw [NNReal.coe_rpow] at H'
  exact (not_le_of_gt hn) H'

/-- Coordinate weights of the lattice counterexample. -/
def latticeWeights (p:Params) (a:ℝ) : Weights ℤ :=
  discreteWeights (fun j=>(2:ℝ≥0)^((1-p.θ)*(j:ℝ))) (fun j=>(2:ℝ≥0)^(-p.θ*(j:ℝ))) (polyWeight a)
    (fun _=>NNReal.rpow_pos (by norm_num)) (fun _=>NNReal.rpow_pos (by norm_num))
lemma lattice_B (p:Params) (a:ℝ) : B p (latticeWeights p a)=polyWeight a := by
  funext j
  simp only [B,latticeWeights,discreteWeights,←NNReal.rpow_mul,←NNReal.rpow_add (by norm_num : (2:ℝ≥0)≠0)]
  rw [show (1-p.θ)*(j:ℝ)*p.θ+(-p.θ*(j:ℝ))*(1-p.θ)=0 by ring]; simp
lemma lattice_ratio (p:Params) (a:ℝ) (j:ℤ) : ratio (latticeWeights p a) j=(2:ℝ≥0)^(j:ℝ) := by
  simp only [ratio,latticeWeights,discreteWeights,div_eq_mul_inv,←NNReal.rpow_neg,←NNReal.rpow_add (by norm_num : (2:ℝ≥0)≠0)]
  congr 1; ring
lemma lattice_shell (p:Params) (a:ℝ) (m:ℤ) : shell (latticeWeights p a) m={m} := by
  ext j
  rw [shell_mem,lattice_ratio,Set.mem_singleton_iff]
  rw [←NNReal.coe_le_coe,←NNReal.coe_lt_coe]
  simp only [NNReal.coe_rpow,NNReal.coe_ofNat,Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ)<2),Real.rpow_lt_rpow_left_iff (by norm_num : (1:ℝ)<2)]
  exact_mod_cast (show (m≤j ∧ j<m+1)↔j=m by omega)
lemma prod_base_pow {ι:Type*} [Fintype ι] (u:ι→ℝ) (b:ℝ≥0) (hb:b≠0) :
    (∏ i,b^(u i))=b^(∑ i,u i) := by
  classical
  induction (univ:Finset ι) using Finset.induction_on with
  | empty=>simp
  | @insert i F hi ih=>rw [Finset.prod_insert hi,Finset.sum_insert hi,ih,NNReal.rpow_add hb]
lemma lattice_prod0 {k:ℕ} (p:Params) (a:Fin k→ℝ) (x:Fin k→ℤ) (hz:∑ i,x i=0) :
    (productWeights (fun i=>latticeWeights p (a i))).w0 x=1 := by
  simp only [productWeights,latticeWeights,discreteWeights]
  rw [prod_base_pow _ _ (by norm_num),←Finset.mul_sum,←Int.cast_sum,hz,Int.cast_zero,mul_zero,NNReal.rpow_zero]
lemma lattice_prod1 {k:ℕ} (p:Params) (a:Fin k→ℝ) (x:Fin k→ℤ) (hz:∑ i,x i=0) :
    (productWeights (fun i=>latticeWeights p (a i))).w1 x=1 := by
  simp only [productWeights,latticeWeights,discreteWeights]
  rw [prod_base_pow _ _ (by norm_num),←Finset.mul_sum,←Int.cast_sum,hz,Int.cast_zero,mul_zero,NNReal.rpow_zero]

lemma lattice_fail {p:Params} {k:ℕ} {s:Fin (k+1)→ℝ} (hs:∀ i,0≤s i)
    (hg:∑ i,s i < (k:ℝ)*p.dq) : ¬SpecialUniversal p (k+1) s := by
  intro hu
  let δ := ((k:ℝ)*p.dq-∑ i,s i)/(2*(k+1))
  have hd : 0<δ := by unfold δ; positivity
  let a:Fin (k+1)→ℝ:=fun i=>s i+δ
  have ha (i):s i<a i:=by dsimp [a]; linarith
  have hap (i):0<a i:=(hs i).trans_lt (ha i)
  have hsum : ∑ i,a i<(k:ℝ)*p.dq := by
    simp only [a,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ]
    have he:δ*(2*(k+1:ℝ))=(k:ℝ)*p.dq-∑ i,s i:=by dsimp [δ]; field_simp
    linarith
  have hyp : ∀ i,L (s i) (atomic (fun _=>1)) (B p (latticeWeights p (a i)))<∞ ∧
      ∃ M:ℝ≥0,∀ m:ℤ,atomic (fun _=>1) (shell (latticeWeights p (a i)) m)≤(M:ℝ≥0∞) := by
    intro i; refine ⟨?_,1,fun m=>by rw [lattice_shell,atomic_singleton]⟩
    rw [lattice_B]; exact poly_integrable (hs i) (ha i)
  obtain ⟨A,hA⟩ := hu (fun _=>fun _=>1) (fun i=>latticeWeights p (a i)) hyp
  let D:ℝ:=∑ i,a i
  have hδ:0<(k:ℝ)*p.dq-D := sub_pos.mpr hsum
  let C:ℝ≥0 := ((k+1:ℕ):ℝ≥0)^(-D)
  have hC:0<C := NNReal.rpow_pos (by positivity)
  obtain ⟨N,hN⟩ := rpow_unbounded hδ ((A:ℝ)/(C:ℝ))
  classical
  let F : Finset (Fin (k+1)→ℤ) := univ.image (CarlsonBox.point (k:=k) (N:=N))
  let E : Set (Fin (k+1)→ℤ) := (F:Set _)
  have hE : MeasurableSet E := F.measurableSet
  have hmass : Measure.pi (fun _ : Fin (k+1)=>atomic (fun _=>1)) E=((((N+1)^k:ℕ):ℝ≥0):ℝ≥0∞) := by
    unfold E; rw [product_atom_finite]; simp [F,CarlsonBox.size]
  have hpos : Measure.pi (fun _ : Fin (k+1)=>atomic (fun _=>1)) E≠0 := by rw [hmass]; positivity
  have hfin : Measure.pi (fun _ : Fin (k+1)=>atomic (fun _=>1)) E≠∞ := by rw [hmass]; exact ENNReal.coe_ne_top
  have H0 : ∀ x∈E,(productWeights (fun i=>latticeWeights p (a i))).w0 x=1 := by
    intro x hx; obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hx
    exact lattice_prod0 p a _ (CarlsonBox.zero y)
  have H1 : ∀ x∈E,(productWeights (fun i=>latticeWeights p (a i))).w1 x=1 := by
    intro x hx; obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hx
    exact lattice_prod1 p a _ (CarlsonBox.zero y)
  let base : ℝ≥0 := ((k+1:ℕ):ℝ≥0)*((N+1:ℕ):ℝ≥0)
  have bp : 0<base := by unfold base; positivity
  have low : ∀ x∈E,base^(-D)≤(productWeights (fun i=>latticeWeights p (a i))).w x := by
    intro x hx
    obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hx
    simp only [productWeights,latticeWeights,discreteWeights,polyWeight]
    have hh (i:Fin (k+1)) : polyBase (CarlsonBox.point y i)≤base := by
      apply NNReal.coe_le_coe.mp
      rw [polyBase_coe]
      have h := CarlsonBox.bound y i
      have he : |((CarlsonBox.point y i):ℝ)|≤(k:ℝ)*N := by exact_mod_cast h
      unfold base
      push_cast
      nlinarith [Nat.cast_nonneg (α:=ℝ) k,Nat.cast_nonneg (α:=ℝ) N]
    have eq: base^(-D)=∏ i,base^(-a i) := by
      rw [prod_base_pow _ _ bp.ne',Finset.sum_neg_distrib]
    rw [eq]
    exact Finset.prod_le_prod (fun i _=>zero_le) (fun i _=>NNReal.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le (polyBase_ge _)) (hh i) (neg_nonpos.mpr (hap i).le))
  have H := indicator_test hA hE hpos hfin low H0 H1
  rw [hmass,ENNReal.toNNReal_coe] at H
  have H' := NNReal.coe_le_coe.mpr H
  simp only [NNReal.coe_rpow,NNReal.coe_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one] at H'
  unfold base at H'
  simp only [NNReal.coe_mul,Nat.cast_add,Nat.cast_one] at H'
  push_cast at H'
  rw [Real.mul_rpow (by positivity) (by positivity),←Real.rpow_natCast_mul (by positivity : 0≤(N:ℝ)+1),mul_assoc,
    ←Real.rpow_add (by positivity : 0<(N:ℝ)+1),show -D+(k:ℝ)*p.dq=(k:ℝ)*p.dq-D by ring] at H'
  have he : (C:ℝ)=((k:ℝ)+1)^(-D) := by simp [C,NNReal.coe_rpow]
  rw [←he] at H'
  exact (not_lt_of_ge H') (by simpa [mul_comm] using (div_lt_iff₀ (show 0<(C:ℝ) from hC)).1 hN)

theorem special_necessity {p:Params} {k:ℕ} {s:Fin k→ℝ} (hs:∀ i,0≤s i) (h:SpecialUniversal p k s) : Region p k s := by
  refine ⟨fun i=>le_of_not_gt (fun hi=>oneBad_fail hs hi h),?_⟩
  by_contra! hbad
  cases k with
  | zero => simp at hbad; linarith [p.dq_nonneg]
  | succ k => exact lattice_fail hs (by simpa using hbad) h

theorem universal_necessity {p:Params} {k:ℕ} {s:Fin k→ℝ} (hs:∀ i,0≤s i) (h:Universal p k s) : Region p k s :=
  special_necessity hs (special_of_universal h)

theorem universal_iff (prior:LarssonSufficiency) (p:Params) (k:ℕ) (s:Fin k→ℝ) (hs:∀ i,0≤s i) :
    Universal p k s↔Region p k s := ⟨universal_necessity hs,prior p k s hs⟩
end
end Carlson
