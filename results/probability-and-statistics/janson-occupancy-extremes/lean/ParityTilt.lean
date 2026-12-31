import Tilt
import ParityFinite
open scoped BigOperators ENNReal NNReal Topology
open Filter Set Function Finset
namespace Janson
noncomputable section

theorem parity_tiltOK {t : ℝ} (ht : 0<t) (ht1 : t<1) : TiltOK parityW t := by
  refine ⟨ht,?_⟩
  apply (summable_geometric_of_lt_one ht.le ht1).of_nonneg_of_le
  · intro k; exact mul_nonneg (parity_nonneg k) (pow_nonneg ht.le _)
  · intro k; unfold parityW; split_ifs <;> simp [pow_nonneg ht.le]

theorem parity_phi_bounds {t : ℝ} (ht : 0<t) (ht2 : t≤1/2) :
    1≤Phi parityW t ∧ Phi parityW t≤2 := by
  have ht1 : t<1 := by linarith
  have h := (parity_tiltOK ht ht1).2
  constructor
  · have H := h.le_tsum 0 (fun k _ => mul_nonneg (parity_nonneg k) (pow_nonneg ht.le _))
    simpa [Phi,parityW] using H
  · unfold Phi
    have H := h.tsum_le_tsum (fun k => by unfold parityW; split_ifs <;> simp [pow_nonneg ht.le]) (summable_geometric_of_lt_one ht.le ht1)
    rw [tsum_geometric_of_lt_one ht.le ht1] at H
    apply H.trans
    rw [← one_div]
    exact (div_le_iff₀ (by linarith : 0<1-t)).mpr (by linarith)

def parityTilt (t : ℝ) (ht : 0<t) (ht1 : t<1) : DLaw ℕ :=
  tilt parityW parity_nonneg (by norm_num [parityW]) t (parity_tiltOK ht ht1)

theorem parity_mean_lower {t : ℝ} (ht : 0<t) (ht2 : t≤1/2) :
    ENNReal.ofReal (t^2)≤meanE (parityTilt t ht (by linarith)) := by
  have hΦ := parity_phi_bounds ht ht2
  have H := ENNReal.le_tsum (f:=fun k : ℕ => (k:ℝ≥0∞)*(parityTilt t ht (by linarith) k)) 2
  have E : ((2:ℕ):ℝ≥0∞)*(parityTilt t ht (by linarith) 2) = ENNReal.ofReal (2*(t^2/Phi parityW t)) := by
    unfold parityTilt
    rw [tilt_mass]
    norm_num [parityW]
  have H' : t^2≤2*(t^2/Phi parityW t) := by
    rw [← mul_div_assoc]
    exact (le_div_iff₀ (by linarith : 0<Phi parityW t)).mpr (by nlinarith [sq_nonneg t,mul_le_mul_of_nonneg_right hΦ.2 (sq_nonneg t)])
  unfold meanE
  exact (ENNReal.ofReal_le_ofReal H').trans (E ▸ H)

theorem geom_tail (t : ℝ) (ht : 0≤t) (ht1 : t<1) (K : ℕ) :
    (∑' k : ℕ,if K≤k then t^k else 0)=t^K/(1-t) := by
  have hsum : Summable (fun k : ℕ => if K≤k then t^k else 0) :=
    (summable_geometric_of_lt_one ht ht1).of_nonneg_of_le
      (fun k => by split_ifs <;> positivity)
      (fun k => by split_ifs <;> simp [pow_nonneg ht])
  rw [← hsum.sum_add_tsum_nat_add K]
  have H : (∑ k ∈ range K, if K≤k then t^k else 0)=0 := by
    apply sum_eq_zero
    intro k hk
    have hk' := mem_range.mp hk
    simp [show ¬K≤k by omega]
  rw [H,zero_add]
  simp only [show ∀ k : ℕ, K≤k+K by omega,if_true,pow_add,div_eq_mul_inv]
  rw [tsum_mul_right,tsum_geometric_of_lt_one ht ht1]
  ring

theorem parity_tail_upper {t : ℝ} (ht : 0<t) (ht2 : t≤1/2) :
    (parityTilt t ht (by linarith)).prob {k | 3≤k}≤ENNReal.ofReal (2*t^3) := by
  have hΦ := parity_phi_bounds ht ht2
  have H (k : ℕ) : parityTilt t ht (by linarith) k≤ENNReal.ofReal (t^k) := by
    unfold parityTilt
    rw [tilt_mass]
    apply ENNReal.ofReal_le_ofReal
    by_cases hk:k=1
    · rw [show parityW k=0 by simp [parityW,hk]]
      simp [pow_nonneg ht.le]
    · rw [show parityW k=1 by simp [parityW,hk],one_mul]
      exact div_le_self (pow_nonneg ht.le _) hΦ.1
  classical
  unfold DLaw.prob
  refine le_trans (ENNReal.tsum_le_tsum (g:=fun k : ℕ => ENNReal.ofReal (if 3≤k then t^k else 0)) ?_) ?_
  · intro k
    by_cases h : 3≤k
    · simp [h,H k]
    · simp [h]
  · rw [← ENNReal.ofReal_tsum_of_nonneg]
    · rw [geom_tail t ht.le (by linarith)]
      exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ (by linarith : 0<1-t)).mpr (by nlinarith [pow_nonneg ht.le 3,mul_le_mul_of_nonneg_left ht2 (pow_nonneg ht.le 3)]))
    · intro k; split_ifs <;> positivity
    · exact (summable_geometric_of_lt_one ht.le (by linarith)).of_nonneg_of_le
        (fun k => by split_ifs <;> positivity)
        (fun k => by split_ifs <;> simp [pow_nonneg ht.le])

/-- Known Janson Lemma 3.1, Lemma 4.2 and Lemma 12.2, only existence of the
    tilted-law mean parameter at an interior radius. No extremes assertion. -/
def TiltInteriorPrior : Prop :=
  ∀ (w : ℕ→ℝ) (hw : ∀ k,0≤w k) (h0 : 0<w 0),
    (∃ d : ℕ,0<d∧0<w d) → ∀ (r : ℝ) (hr : TiltOK w r),
    (∃ s : ℝ,r<s∧TiltOK w s) → ∀ lmb : ℝ,0<lmb →
    ENNReal.ofReal lmb<meanE (tilt w hw h0 r hr) →
    ∃ (t : ℝ) (ht : TiltOK w t), t<r ∧ meanE (tilt w hw h0 t ht)=ENNReal.ofReal lmb

theorem parity_parameter (prior : TiltInteriorPrior) {lmb : ℝ} (hl : 0<lmb) (hl' : lmb<1/4) :
    ∃ (t : ℝ) (ht : 0<t) (ht2 : t<1/2), meanE (parityTilt t ht (by linarith))=ENNReal.ofReal lmb := by
  have H := parity_mean_lower (t:=1/2) (by norm_num) le_rfl
  have E : ENNReal.ofReal lmb<meanE (parityTilt (1/2) (by norm_num) (by norm_num)) := by
    apply lt_of_lt_of_le _ H
    apply (ENNReal.ofReal_lt_ofReal_iff (by norm_num : 0<(1/2:ℝ)^2)).mpr
    norm_num; linarith
  obtain ⟨t,ht,ht2,hm⟩ := prior parityW parity_nonneg (by norm_num [parityW]) ⟨2,by norm_num,by norm_num [parityW]⟩
    (1/2) (parity_tiltOK (by norm_num) (by norm_num)) ⟨3/4,by norm_num,parity_tiltOK (by norm_num) (by norm_num)⟩ lmb hl E
  exact ⟨t,ht.1,ht2,hm⟩

def pm (j : ℕ) := 2*j+3
def pn (j : ℕ) := (pm j)^4
theorem pm_pos (j : ℕ) : 0<pm j := by unfold pm; omega
theorem pm_gt_one (j : ℕ) : 1<pm j := by unfold pm; omega

theorem parity_parameters (prior : TiltInteriorPrior) :
    ∀ j : ℕ, ∃ (t : ℝ) (ht : 0<t) (ht2 : t<1/2),
      meanE (parityTilt t ht (by linarith))=ENNReal.ofReal ((pm j:ℝ)/(pn j:ℝ)) := by
  intro j
  have hm : (3:ℝ)≤pm j := by exact_mod_cast (show 3≤pm j by unfold pm; omega)
  have hn : (pn j:ℝ)=(pm j:ℝ)^4 := by simp [pn]
  have hm0 : (0:ℝ)<pm j := by linarith
  have H : (pm j:ℝ)/(pn j:ℝ)<1/4 := by
    rw [hn,div_lt_iff₀ (pow_pos hm0 _)]
    nlinarith [mul_le_mul_of_nonneg_right (show (3:ℝ)≤pm j from hm) (show (0:ℝ)≤(pm j:ℝ)^3 by positivity),pow_le_pow_left₀ (by norm_num : (0:ℝ)≤3) hm 3]
  exact parity_parameter prior (div_pos hm0 (by rw [hn]; positivity)) H

theorem independent_parity_bound (j : ℕ) {t : ℝ} (ht : 0<t) (ht2 : t<1/2)
    (hmean : meanE (parityTilt t ht (by linarith))=ENNReal.ofReal ((pm j:ℝ)/(pn j:ℝ))) :
    (((iid (parityTilt t ht (by linarith)) (pn j)).prob {x | ∃ i : Fin (pn j),3≤x i}).toReal)^2 ≤ 4/(pm j:ℝ) := by
  have H := iid_union (parityTilt t ht (by linarith)) (pn j) {k : ℕ | 3≤k}
  have T := parity_tail_upper ht ht2.le
  have H' := H.trans (mul_le_mul_right T (pn j:ℝ≥0∞))
  have hm0 : (0:ℝ)<pm j := by exact_mod_cast pm_pos j
  have hn : (pn j:ℝ)=(pm j:ℝ)^4 := by simp [pn]
  have hmeanL := parity_mean_lower ht ht2.le
  rw [hmean] at hmeanL
  have htL : t^2≤(pm j:ℝ)/(pn j:ℝ) := (ENNReal.ofReal_le_ofReal_iff (div_nonneg hm0.le (by rw [hn]; positivity))).mp hmeanL
  have htL' : t^2≤1/(pm j:ℝ)^3 := by
    rw [hn] at htL
    convert htL using 1
    field_simp
  have H'' : ((iid (parityTilt t ht (by linarith)) (pn j)).prob {x | ∃ i : Fin (pn j),3≤x i}).toReal≤(pn j:ℝ)*(2*t^3) := by
    have hfin : (pn j:ℝ≥0∞)*ENNReal.ofReal (2*t^3)≠⊤ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
    have E := ENNReal.toReal_mono hfin H'
    simpa only [Set.mem_setOf_eq,ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_ofReal (by positivity : 0≤2*t^3)] using E
  apply le_trans (pow_le_pow_left₀ ENNReal.toReal_nonneg H'' 2)
  rw [hn]
  have H3 := pow_le_pow_left₀ (sq_nonneg t) htL' 3
  have H4 := mul_le_mul_of_nonneg_left H3 (show 0≤4*(pm j:ℝ)^8 by positivity)
  calc
    _ = (4*(pm j:ℝ)^8)*(t^2)^3 := by ring
    _ ≤ _ := H4
    _ = _ := by field_simp

end
end Janson

