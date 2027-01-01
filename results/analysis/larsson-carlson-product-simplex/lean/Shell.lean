import Multiplier
import Tails
open scoped NNReal ENNReal BigOperators
open MeasureTheory Set Filter Topology
namespace Carlson
noncomputable section
variable {α:Type} [MeasurableSpace α]

def ShellBound (p:Params) (μ:Measure α) (w:Weights α) (M:ℝ≥0) : Prop :=
  ∀ m:ℤ, Bound p.dq (μ.restrict (shell w m)) (B p w) M
def ShellTest (p:Params) (μ:Measure α) (w:Weights α) : Prop := ∃ M:ℝ≥0,ShellBound p μ w M

lemma shell_mem (w:Weights α) (m:ℤ) (x:α) : x∈shell w m ↔
    (2:ℝ≥0)^(m:ℝ)≤ratio w x ∧ ratio w x<(2:ℝ≥0)^((m:ℝ)+1) := by
  unfold shell
  simp only [Set.mem_ofPred_eq,←NNReal.rpow_intCast,Int.cast_add,Int.cast_one]
lemma shell_cover (w:Weights α) : (⋃ m:ℤ,shell w m)=Set.univ := by
  apply eq_univ_of_forall
  intro x
  let r : ℝ := ratio w x
  have hr : 0<r := ratio_pos w x
  let m:ℤ := ⌊Real.log r/Real.log 2⌋
  have hl := Real.log_pos (by norm_num : (1:ℝ)<2)
  have h0 : (m:ℝ)*Real.log 2≤Real.log r := (le_div_iff₀ hl).1 (Int.floor_le _)
  have h1 : Real.log r<((m:ℝ)+1)*Real.log 2 := (div_lt_iff₀ hl).1 (Int.lt_floor_add_one _)
  refine mem_iUnion.mpr ⟨m,(shell_mem w m x).2 ⟨?_,?_⟩⟩
  · apply NNReal.coe_le_coe.mp
    change (2:ℝ)^(m:ℝ)≤r
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),←Real.exp_log hr]
    exact Real.exp_le_exp.mpr (by linarith)
  · apply NNReal.coe_lt_coe.mp
    change r<(2:ℝ)^((m:ℝ)+1)
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),←Real.exp_log hr]
    exact Real.exp_lt_exp.mpr (by linarith)
lemma shell_disjoint (w:Weights α) : Pairwise (fun m n:ℤ=>Disjoint (shell w m) (shell w n)) := by
  intro m n hmn
  apply Set.disjoint_left.mpr
  intro x hm hn
  have hm' := (shell_mem w m x).1 hm
  have hn' := (shell_mem w n x).1 hn
  rcases lt_or_gt_of_ne hmn with hl|hl
  · have hh: (m:ℝ)+1≤(n:ℝ) := by exact_mod_cast (show m+1≤n by omega)
    have he:=NNReal.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ≥0)≤2) hh
    exact (not_lt_of_ge (he.trans hn'.1)) hm'.2 -- replaced below
  · have hh: (n:ℝ)+1≤(m:ℝ) := by exact_mod_cast (show n+1≤m by omega)
    have he:=NNReal.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ≥0)≤2) hh
    exact (not_lt_of_ge (he.trans hm'.1)) hn'.2

def C0 (p:Params) (m:ℤ) : ℝ≥0 := (2:ℝ≥0)^((1-p.θ)*((m:ℝ)+1))
def C1 (p:Params) (m:ℤ) : ℝ≥0 := (2:ℝ≥0)^(-p.θ*(m:ℝ))
def D0 (p:Params) (m:ℤ) : ℝ≥0 := (2:ℝ≥0)^(-(1-p.θ)*(m:ℝ))
def D1 (p:Params) (m:ℤ) : ℝ≥0 := (2:ℝ≥0)^(p.θ*((m:ℝ)+1))
lemma C0_pos (p:Params) (m:ℤ) : 0<C0 p m := NNReal.rpow_pos (by norm_num)
lemma C1_pos (p:Params) (m:ℤ) : 0<C1 p m := NNReal.rpow_pos (by norm_num)
lemma C_product (p:Params) (m:ℤ) : C0 p m^p.θ*C1 p m^(1-p.θ)=(2:ℝ≥0)^(p.θ*(1-p.θ)) := by
  unfold C0 C1
  rw [←NNReal.rpow_mul,←NNReal.rpow_mul,←NNReal.rpow_add (by norm_num : (2:ℝ≥0)≠0)]
  congr 1; ring
lemma upper0 (p:Params) (w:Weights α) (m:ℤ) {x:α} (hx:x∈shell w m) :
    ratio w x^(1-p.θ)≤C0 p m := by
  unfold C0; rw [mul_comm,NNReal.rpow_mul]
  exact NNReal.rpow_le_rpow ((shell_mem w m x).1 hx).2.le (sub_nonneg.mpr p.θ_lt.le)
lemma upper1 (p:Params) (w:Weights α) (m:ℤ) {x:α} (hx:x∈shell w m) :
    ratio w x^(-p.θ)≤C1 p m := by
  unfold C1; rw [mul_comm,NNReal.rpow_mul]
  exact NNReal.rpow_le_rpow_of_nonpos (NNReal.rpow_pos (by norm_num : (0:ℝ≥0)<2)) ((shell_mem w m x).1 hx).1 (neg_nonpos.mpr p.θ_pos.le)
lemma lower0 (p:Params) (w:Weights α) (m:ℤ) {x:α} (hx:x∈shell w m) : 1≤D0 p m*ratio w x^(1-p.θ) := by
  unfold D0; rw [show -(1-p.θ)*(m:ℝ)= -((m:ℝ)*(1-p.θ)) by ring,NNReal.rpow_neg,NNReal.rpow_mul]
  have h := NNReal.rpow_le_rpow ((shell_mem w m x).1 hx).1 (sub_nonneg.mpr p.θ_lt.le)
  let t:ℝ≥0 := ((2:ℝ≥0)^(m:ℝ))^(1-p.θ)
  have ht:0<t:= NNReal.rpow_pos (NNReal.rpow_pos (by norm_num))
  calc
    1 = t⁻¹*t := (inv_mul_cancel₀ ht.ne').symm
    _ ≤ t⁻¹*ratio w x^(1-p.θ) := by gcongr
lemma lower1 (p:Params) (w:Weights α) (m:ℤ) {x:α} (hx:x∈shell w m) : 1≤D1 p m*ratio w x^(-p.θ) := by
  unfold D1; rw [mul_comm p.θ,NNReal.rpow_mul,NNReal.rpow_neg]
  have h := NNReal.rpow_le_rpow ((shell_mem w m x).1 hx).2.le p.θ_pos.le
  have hp := NNReal.rpow_pos (p:=p.θ) (ratio_pos w x)
  calc
    1 = ratio w x^p.θ*(ratio w x^p.θ)⁻¹ := (mul_inv_cancel₀ hp.ne').symm
    _ ≤ _ := by gcongr

lemma restrict_mul_indicator {μ:Measure α} {E:Set α} (hE:MeasurableSet E) (d:ℝ) (g f:α→ℝ≥0) :
    L d μ (mulF g (E.indicator f))=L d (μ.restrict E) (mulF g f) := by
  rw [L_restrict hE]
  apply L_congr; intro x; by_cases h:x∈E <;> simp [mulF,h]
lemma upper_norm {p:Params} {μ:Measure α} {w:Weights α} {m:ℤ} {r:ℝ} {f:α→ℝ≥0} {H:ℝ≥0}
    (h:Bound r (μ.restrict (shell w m)) f H) :
    Bound r (μ.restrict (shell w m)) (mulF (shellWeights p w).w0 f) (C0 p m*H) ∧
    Bound r (μ.restrict (shell w m)) (mulF (shellWeights p w).w1 f) (C1 p m*H) := by
  unfold Bound at *
  constructor
  · refine (L_mono_ae (g:=fun x=>C0 p m*f x) ?_).trans ((L_const_mul _).trans (by push_cast; gcongr))
    change ∀ᵐ x ∂μ.restrict (shell w m), mulF (shellWeights p w).w0 f x ≤ C0 p m*f x
    rw [ae_restrict_iff' (shell_measurable w m)]
    exact Eventually.of_forall (fun x hx=>by simp only [mulF,shellWeights,powF]; gcongr; exact upper0 p w m hx)
  · refine (L_mono_ae (g:=fun x=>C1 p m*f x) ?_).trans ((L_const_mul _).trans (by push_cast; gcongr))
    change ∀ᵐ x ∂μ.restrict (shell w m), mulF (shellWeights p w).w1 f x ≤ C1 p m*f x
    rw [ae_restrict_iff' (shell_measurable w m)]
    exact Eventually.of_forall (fun x hx=>by simp only [mulF,shellWeights,powF]; gcongr; exact upper1 p w m hx)

lemma lower_norm {p:Params} {μ:Measure α} {w:Weights α} {m:ℤ} {r:ℝ} {f:α→ℝ≥0} {H0 H1:ℝ≥0}
    (h0:Bound r μ (mulF (shellWeights p w).w0 f) H0)
    (h1:Bound r μ (mulF (shellWeights p w).w1 f) H1) :
    Bound r (μ.restrict (shell w m)) f (D0 p m*H0) ∧ Bound r (μ.restrict (shell w m)) f (D1 p m*H1) := by
  unfold Bound at *
  constructor
  · refine (L_mono_ae (g:=fun x=>D0 p m*(mulF (shellWeights p w).w0 f x)) ?_).trans ((L_const_mul _).trans ?_)
    · change ∀ᵐ x ∂μ.restrict (shell w m), f x≤D0 p m*mulF (shellWeights p w).w0 f x
      rw [ae_restrict_iff' (shell_measurable w m)]
      exact Eventually.of_forall (fun x hx=>by simp only [mulF,shellWeights,powF,←mul_assoc]; exact le_mul_of_one_le_left zero_le (lower0 p w m hx))
    · push_cast; gcongr; exact (L_restrict_le (shell w m)).trans h0
  · refine (L_mono_ae (g:=fun x=>D1 p m*(mulF (shellWeights p w).w1 f x)) ?_).trans ((L_const_mul _).trans ?_)
    · change ∀ᵐ x ∂μ.restrict (shell w m), f x≤D1 p m*mulF (shellWeights p w).w1 f x
      rw [ae_restrict_iff' (shell_measurable w m)]
      exact Eventually.of_forall (fun x hx=>by simp only [mulF,shellWeights,powF,←mul_assoc]; exact le_mul_of_one_le_left zero_le (lower1 p w m hx))
    · push_cast; gcongr; exact (L_restrict_le (shell w m)).trans h1
lemma equal_recip (p:Params) (h:p.d0=p.d1) : p.d=p.d0+p.dq := by unfold Params.dq; rw [←h]; ring

lemma equal_necessity_const (mp:BanachMultiplierPrior) (p:Params) (μ:Measure α) [SigmaFinite μ]
    (w:Weights α) (he:p.d0=p.d1) (A:ℝ≥0) : TestBound p μ (shellWeights p w) A→ShellBound p μ w (A*(2:ℝ≥0)^(p.θ*(1-p.θ))) := by
  intro hA m
  apply mult_necessity mp p.d0_nonneg p.dq_nonneg (B_measurable p w)
  intro f hf H hH hB
  let E := shell w m
  have hE := shell_measurable w m
  obtain ⟨b0,b1⟩ := upper_norm (p:=p) (w:=w) (m:=m) hB
  have eq0 := restrict_mul_indicator (μ:=μ) hE p.d0 (shellWeights p w).w0 f
  have eq1 := restrict_mul_indicator (μ:=μ) hE p.d1 (shellWeights p w).w1 f
  have eqT := restrict_mul_indicator (μ:=μ) hE p.d (shellWeights p w).w f
  have H' := hA (E.indicator f) (hf.indicator hE) (C0 p m*H) (C1 p m*H)
    (mul_pos (C0_pos p m) hH) (mul_pos (C1_pos p m) hH)
    (by unfold Bound at *; rw [eq0]; exact b0)
    (by unfold Bound at *; rw [eq1,←he]; exact b1)
  unfold Bound at *
  rw [eqT] at H'
  rw [←equal_recip p he]
  refine H'.trans_eq ?_
  congr 1
  rw [NNReal.mul_rpow,NNReal.mul_rpow]
  calc
    _ = A*(C0 p m^p.θ*C1 p m^(1-p.θ))*(H^p.θ*H^(1-p.θ)) := by ring
    _ = _ := by rw [C_product,←NNReal.rpow_add hH.ne',show p.θ+(1-p.θ)=1 by ring,NNReal.rpow_one]

lemma equal_necessity (mp:BanachMultiplierPrior) (p:Params) (μ:Measure α) [SigmaFinite μ]
    (w:Weights α) (he:p.d0=p.d1) : Holds p μ (shellWeights p w)→ShellTest p μ w := by
  rintro ⟨A,hA⟩
  exact ⟨_,equal_necessity_const mp p μ w he A hA⟩

lemma shell_norm_sum {p:Params} {μ:Measure α} {w:Weights α} {g:α→ℝ≥0} (hd:0<p.d) :
    L p.d μ g^(1/p.d)=∑' m:ℤ,(L p.d (μ.restrict (shell w m)) g)^(1/p.d) := by
  simp_rw [L_integral hd,←ENNReal.rpow_mul,show p.d*(1/p.d)=1 by field_simp,ENNReal.rpow_one]
  rw [←lintegral_iUnion (shell_measurable w) (shell_disjoint w),shell_cover,Measure.restrict_univ]

lemma equal_suff_pos_uniform (p:Params) (he:p.d0=p.d1) (hd:0<p.d) :
    ∃ C:ℝ≥0, ∀ (μ:Measure α) (w:Weights α) (M:ℝ≥0), ShellBound p μ w M → TestBound p μ (shellWeights p w) (M*C) := by
  obtain ⟨C,hC,hTail⟩:=CarlsonTails.dyadic p.θ_pos p.θ_lt (one_div_pos.mpr hd)
  refine ⟨C.toNNReal^p.d,?_⟩
  intro μ w M hM
  intro f hf H0 H1 hH0 hH1 h0 h1
  rw [←he] at h1
  let n (m:ℤ) := L p.d (μ.restrict (shell w m)) (mulF (B p w) f)
  have bnd (m:ℤ) : n m≤(↑(M*(D0 p m*H0)):ℝ≥0∞) ∧ n m≤(↑(M*(D1 p m*H1)):ℝ≥0∞) := by
    obtain ⟨b0,b1⟩:=lower_norm (m:=m) h0 h1
    have H := L_mul (μ:=μ.restrict (shell w m)) p.dq_nonneg p.d0_nonneg (B_measurable p w) hf
    rw [add_comm,←equal_recip p he] at H
    have H' : L p.dq (μ.restrict (shell w m)) (B p w)≤(M:ℝ≥0∞) := hM m
    constructor
    · exact H.trans (by rw [ENNReal.coe_mul]; exact mul_le_mul' H' b0)
    · exact H.trans (by rw [ENNReal.coe_mul]; exact mul_le_mul' H' b1)
  have hfin (m): n m≠∞:=((bnd m).1.trans_lt ENNReal.coe_lt_top).ne
  have b0 (m): (n m).toReal≤(2:ℝ)^(-(1-p.θ)*(m:ℝ))*((M:ℝ)*H0) := by
    have H:=ENNReal.toReal_mono (ENNReal.coe_ne_top : (↑(M*(D0 p m*H0)):ℝ≥0∞)≠∞) (bnd m).1
    simpa [D0,NNReal.coe_rpow,mul_assoc,mul_comm,mul_left_comm] using H
  have b1 (m): (n m).toReal≤(2:ℝ)^(p.θ*((m:ℝ)+1))*((M:ℝ)*H1) := by
    have H:=ENNReal.toReal_mono (ENNReal.coe_ne_top : (↑(M*(D1 p m*H1)):ℝ≥0∞)≠∞) (bnd m).2
    simpa [D1,NNReal.coe_rpow,mul_assoc,mul_comm,mul_left_comm] using H
  by_cases hM0:M=0
  · have hz (m):n m=0 := by apply le_antisymm; simpa [hM0] using (bnd m).1; exact zero_le
    unfold Bound; change L p.d μ (mulF (B p w) f)≤_
    have H:=shell_norm_sum (w:=w) (g:=mulF (B p w) f) hd (μ:=μ)
    change L p.d μ (mulF (B p w) f)^(1/p.d)=∑'m:ℤ,(n m)^(1/p.d) at H
    have HH : L p.d μ (mulF (B p w) f)^(1/p.d)=0 := by
      rw [show (fun m:ℤ=>n m^(1/p.d))=(fun _=>0) from funext (fun m=>by rw [hz m,ENNReal.zero_rpow_of_pos (one_div_pos.mpr hd)]),tsum_zero] at H
      exact H
    have H0 := congrArg (fun x:ℝ≥0∞=>x^p.d) HH
    rw [←ENNReal.rpow_mul,show (1/p.d)*p.d=1 by field_simp,ENNReal.rpow_one,ENNReal.zero_rpow_of_pos hd] at H0
    simp [hM0,H0]
  · have hMp:0<M:=pos_iff_ne_zero.mpr hM0
    obtain ⟨hs,hb⟩:=hTail ((M:ℝ)*H0) ((M:ℝ)*H1) (by positivity) (by positivity) (fun m=>(n m).toReal)
      (fun _=>ENNReal.toReal_nonneg) b0 b1
    have hsum_eq : (∑'m:ℤ,(n m)^(1/p.d)) = ENNReal.ofReal (∑'m:ℤ,(n m).toReal^(1/p.d)) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _=>by positivity) hs]
      congr 1; funext m
      rw [←ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (one_div_nonneg.mpr hd.le),ENNReal.ofReal_toReal (hfin m)]
    have hb' : (∑'m:ℤ,(n m)^(1/p.d))≤ENNReal.ofReal (C * (((M:ℝ)*H0)^(1/p.d*p.θ)*((M:ℝ)*H1)^(1/p.d*(1-p.θ)))) := by
      rw [hsum_eq]; exact ENNReal.ofReal_le_ofReal hb
    unfold Bound; change L p.d μ (mulF (B p w) f)≤_
    have H := shell_norm_sum (w:=w) (g:=mulF (B p w) f) hd (μ:=μ)
    have hh := ENNReal.rpow_le_rpow hb' hd.le
    change ((∑'m:ℤ,(L p.d (μ.restrict (shell w m)) (mulF (B p w) f))^(1/p.d))^p.d)≤_ at hh
    rw [←H,←ENNReal.rpow_mul,show (1/p.d)*p.d=1 by field_simp,ENNReal.rpow_one] at hh
    refine hh.trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hd.le,←ENNReal.ofReal_coe_nnreal]
    congr 1
    simp only [NNReal.coe_mul,NNReal.coe_rpow,Real.toNNReal_of_nonneg hC.le]
    rw [Real.mul_rpow hC.le (by positivity),Real.mul_rpow (by positivity) (by positivity),
      ←Real.rpow_mul (by positivity : 0≤(M:ℝ)*H0),←Real.rpow_mul (by positivity : 0≤(M:ℝ)*H1),
      show (1/p.d*p.θ)*p.d=p.θ by field_simp,show (1/p.d*(1-p.θ))*p.d=1-p.θ by field_simp,
      Real.mul_rpow (by positivity) (by positivity),Real.mul_rpow (by positivity) (by positivity)]
    rw [show C^p.d*((M:ℝ)^p.θ*(H0:ℝ)^p.θ*((M:ℝ)^(1-p.θ)*(H1:ℝ)^(1-p.θ)))=
      C^p.d*((M:ℝ)^p.θ*(M:ℝ)^(1-p.θ))*(H0:ℝ)^p.θ*(H1:ℝ)^(1-p.θ) by ring,
      ←Real.rpow_add (show 0<(M:ℝ) from hMp),show p.θ+(1-p.θ)=1 by ring,Real.rpow_one]
    change C^p.d*(M:ℝ)*(H0:ℝ)^p.θ*(H1:ℝ)^(1-p.θ)=(M:ℝ)*C^p.d*(H0:ℝ)^p.θ*(H1:ℝ)^(1-p.θ)
    ring

lemma equal_suff_pos (p:Params) (μ:Measure α) (w:Weights α) (he:p.d0=p.d1) (hd:0<p.d)
    {M:ℝ≥0} (hM:ShellBound p μ w M) : Holds p μ (shellWeights p w) := by
  obtain ⟨C,hC⟩:=equal_suff_pos_uniform (α:=α) p he hd
  exact ⟨M*C,hC μ w M hM⟩

lemma equal_suff_zero_const (p:Params) (μ:Measure α) (w:Weights α) (he:p.d0=p.d1) (hd:p.d=0)
    {M:ℝ≥0} (hM:ShellBound p μ w M) : TestBound p μ (shellWeights p w) M := by
  have hd0:p.d0=0 := by linarith [equal_recip p he,p.dq_nonneg,p.d0_nonneg]
  have hd1:p.d1=0 := he ▸ hd0
  have hq:p.dq=0 := by linarith [equal_recip p he]
  have hB : ∀ᵐ x ∂μ,B p w x≤M := by
    have H (m:ℤ) : ∀ᵐ x ∂μ.restrict (shell w m), B p w x≤M := by
      apply L_sup_bound.mp; rw [←hq]; exact hM m
    have HH := (ae_restrict_iUnion_iff (μ:=μ) (shell w) (fun x=>B p w x≤M)).2 H
    rwa [shell_cover,Measure.restrict_univ] at HH
  intro f hf H0 H1 h0 h1 b0 b1
  rw [hd0] at b0; rw [hd1] at b1; rw [hd]
  apply L_sup_bound.mpr
  filter_upwards [hB,L_sup_bound.mp b0,L_sup_bound.mp b1] with x hx h0x h1x
  have H := mul_le_mul' (NNReal.rpow_le_rpow h0x p.θ_pos.le) (NNReal.rpow_le_rpow h1x (sub_nonneg.mpr p.θ_lt.le))
  simp only [mulF,shellWeights,powF,NNReal.mul_rpow,←NNReal.rpow_mul] at H
  have HH : ratio w x^((1-p.θ)*p.θ)*f x^p.θ*(ratio w x^(-p.θ*(1-p.θ))*f x^(1-p.θ))=f x := by
    rw [show ratio w x^((1-p.θ)*p.θ)*f x^p.θ*(ratio w x^(-p.θ*(1-p.θ))*f x^(1-p.θ))=
      (ratio w x^((1-p.θ)*p.θ)*ratio w x^(-p.θ*(1-p.θ)))*(f x^p.θ*f x^(1-p.θ)) by ring,
      ←NNReal.rpow_add (ratio_pos w x).ne',←NNReal.rpow_add_of_nonneg _ p.θ_pos.le (sub_nonneg.mpr p.θ_lt.le),
      show (1-p.θ)*p.θ + -p.θ*(1-p.θ)=0 by ring,show p.θ+(1-p.θ)=1 by ring]
    simp
  rw [HH] at H
  exact (mul_le_mul' hx H).trans_eq (by ring)

lemma equal_suff_zero (p:Params) (μ:Measure α) (w:Weights α) (he:p.d0=p.d1) (hd:p.d=0)
    {M:ℝ≥0} (hM:ShellBound p μ w M) : Holds p μ (shellWeights p w) :=
    ⟨M,equal_suff_zero_const p μ w he hd hM⟩

theorem equal_fixed (mp:BanachMultiplierPrior) (p:Params) (μ:Measure α) [SigmaFinite μ] (w:Weights α) (he:p.d0=p.d1) :
    Holds p μ w↔ShellTest p μ w := by
  rw [shell_normalize p μ w]
  refine ⟨equal_necessity mp p μ w he,?_⟩
  rintro ⟨M,hM⟩
  rcases p.d_nonneg.eq_or_lt with h|h
  · exact equal_suff_zero p μ w he h.symm hM
  · exact equal_suff_pos p μ w he h hM

end
end Carlson
