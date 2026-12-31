import Good
import TopFromRecord
import Count
open scoped BigOperators ENNReal NNReal Topology
open Filter Set Function Finset
namespace Janson
noncomputable section

def conditionalRecord {P : ℕ→DLaw ℕ} {K : ℝ} (hK : 0<K) (n m : ℕ) (hm : sumMass (P n) n m≠0) : DLaw (Fin n→ℕ) :=
  push (cond (iid (markedLaw (splitRows P K hK n)) n) (sumEvent m) (by rwa [marked_sum_prob])) recordMap

theorem density_good {P : ℕ→DLaw ℕ} {p : DLaw ℕ} {g : ℕ} (R : RegularRows P p g)
    {K : ℝ} (hK : 0<K) (n m : ℕ) (hn : 0<n) (hm : sumMass (P n) n m≠0)
    (z : Fin n→ℕ) (hw : revealedSum z≤m) (η : ℝ) (hη : 0<η) (hη1 : η≤1)
    (hden : |Real.sqrt n*(sumMass (P n) n m).toReal-LLTConstant p g| < LLTConstant p g*η/4)
    (hnum : |recMassNorm P K hK n (revealedCount z) (m-revealedSum z)-LLTConstant p g| < LLTConstant p g*η/4) :
    recRows P K hK n z≤conditionalRecord (P:=P) hK n m hm z+
      ENNReal.ofReal η*recRows P K hK n z := by
  let c := LLTConstant p g
  let s := splitRows P K hK n
  let pp := recRows P K hK n
  let qq := conditionalRecord (P:=P) hK n m hm
  let A := (sumMass (P n) n m).toReal
  let B := (sumMass s.low (n-revealedCount z) (m-revealedSum z)).toReal
  have hc : 0<c := LLTConstant_pos R
  have Hs := Real.sqrt_pos.mpr (show (0:ℝ)<n by exact_mod_cast hn)
  have hcη : c*η≤c := by nlinarith [mul_le_mul_of_nonneg_left hη1 hc.le]
  have hA := (abs_lt.mp hden)
  have hB := (abs_lt.mp hnum)
  change -(c*η/4)<Real.sqrt n*A-c ∧ Real.sqrt n*A-c<c*η/4 at hA
  change -(c*η/4)<Real.sqrt n*B-c ∧ Real.sqrt n*B-c<c*η/4 at hB
  have HA : c/2≤Real.sqrt n*A := by linarith
  have Htie : Real.sqrt n*A≤Real.sqrt n*B+η*(Real.sqrt n*A) := by
    have H := mul_le_mul_of_nonneg_left HA hη.le
    linarith
  have Hab : A≤B+η*A := by
    apply (mul_le_mul_iff_right₀ Hs).mp
    rw [show Real.sqrt n*(B+η*A)=Real.sqrt n*B+η*(Real.sqrt n*A) by ring]
    exact Htie
  have hA0 : 0<A := ENNReal.toReal_pos hm (prob_ne_top _ _)
  have Hqq : (qq z).toReal=(pp z).toReal*B/A := by
    unfold qq conditionalRecord
    rw [marked_cond_record,if_pos hw]
    rw [ENNReal.toReal_div,ENNReal.toReal_mul]
    have Hcnt : missingCount z=n-revealedCount z := by have H := counts_add z; omega
    rw [Hcnt]
    rfl
  have Hqq' : (qq z).toReal=(pp z).toReal*B/A := Hqq
  change pp z≤qq z+ENNReal.ofReal η*pp z
  apply (ENNReal.toReal_le_toReal (pp.ne_top z) (ENNReal.add_ne_top.mpr ⟨qq.ne_top z,ENNReal.mul_ne_top ENNReal.ofReal_ne_top (pp.ne_top z)⟩)).mp
  rw [ENNReal.toReal_add (qq.ne_top z) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (pp.ne_top z)),
    ENNReal.toReal_mul,ENNReal.toReal_ofReal hη.le,Hqq']
  have HR : 1-η≤B/A := (le_div_iff₀ hA0).mpr (by nlinarith)
  have E := mul_le_mul_of_nonneg_left HR (show 0≤(pp z).toReal from ENNReal.toReal_nonneg)
  rw [← mul_div_assoc] at E
  nlinarith

theorem recordTV_limit (hLLT : LLTPrior) {P : ℕ→DLaw ℕ} {p : DLaw ℕ} {g : ℕ} (R : RegularRows P p g)
    {K : ℝ} (hK : 0<K) (m : ℕ→ℕ) (hdiv : ∀ n,g∣m n)
    (hm : ∀ n,sumMass (P n) n (m n)≠0)
    (hc : Tendsto (centralOffset P m) atTop (𝓝 0))
    {den : ℝ} (hd : 0<den) (hdens : Tendsto (fun n=>(m n:ℝ)/(n:ℝ)) atTop (𝓝 den))
    (ε : ℝ) (he : 0<ε) (he1 : ε≤1) :
    ∀ᶠ n in atTop,TVClose (recRows P K hK n) (conditionalRecord (P:=P) hK n (m n) (hm n)) (ENNReal.ofReal ε) := by
  let η := ε/3
  have hη : 0<η := by dsimp [η]; positivity
  have hη1 : η≤1 := by dsimp [η]; linarith
  obtain ⟨B,hB⟩ := exists_nat_gt (K/η)
  have HB : K/((B:ℝ)+1)≤η := by
    have H := (div_lt_iff₀ hη).mp hB
    exact (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  obtain ⟨e,hepos,he0,hW⟩ := diagonal_zero (badW (P:=P) hK) (fun d hd=>badW_zero R hK d hd)
  have hw0 := good_sum_le (P:=P) hK g B e he0 m hd hdens
  have hWin := winRec_zero R hK m hc B e he0
  have hllt := uniform_deleted_LLT hLLT R hK m hdiv hc B (winRec P K hK m B e) hWin
    (LLTConstant p g*η/4) (div_pos (mul_pos (LLTConstant_pos R) hη) (by norm_num))
  have hden := hLLT P p g R id m size_same hdiv hc
  have hd0 := Metric.tendsto_nhds.mp hden (LLTConstant p g*η/4) (div_pos (mul_pos (LLTConstant_pos R) hη) (by norm_num))
  filter_upwards [hw0,hllt,hd0,hW.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hη)),eventually_gt_atTop (0:ℕ)] with n hwm hl hd' hW' hn
  let G := GoodRec (P:=P) hK g B e n
  have H : ∀ z∈G, recRows P K hK n z≤conditionalRecord (P:=P) hK n (m n) (hm n) z+
       ENNReal.ofReal η*recRows P K hK n z := by
    intro z hz
    have hw := hwm z hz
    have Hdiv := Nat.dvd_sub (hdiv n) hz.2.2
    have Hoffset := good_offset_bound hK g B e m n hn z hz hw
    have hnum := hl _ _ hz.1 Hdiv Hoffset
    have hden' : |Real.sqrt n*(sumMass (P n) n (m n)).toReal-LLTConstant p g|<LLTConstant p g*η/4 := by simpa [Real.dist_eq,id] using hd'
    exact density_good R hK n (m n) hn (hm n) z hw η hη hη1 hden' hnum
  have HTV := tv_good_record _ _ G (ENNReal.ofReal η) H
  apply tv_mono HTV
  have HG : (recRows P K hK n).prob Gᶜ≤ENNReal.ofReal η+ENNReal.ofReal η :=
    (good_prob_bound R hK n B e).trans (add_le_add (ENNReal.ofReal_le_ofReal HB) hW'.le)
  calc
    _ ≤ ENNReal.ofReal η+(ENNReal.ofReal η+ENNReal.ofReal η) := add_le_add_right HG _
    _ = _ := by
      rw [← ENNReal.ofReal_add hη.le hη.le,← ENNReal.ofReal_add hη.le (add_nonneg hη.le hη.le)]
      congr 1; dsimp [η]; ring

end
end Janson

