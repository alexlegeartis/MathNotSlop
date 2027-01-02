import Boundary

noncomputable section
open Set Filter MeasureTheory Topology
open scoped Classical
namespace AV

theorem den_bounds {s x : ℝ} (hs : 0<s) (h1 : s≤1) (hx : |x|≤Real.pi+1/2) :
    (s+|x|)/7 ≤ ‖den268 (rot x) s‖ ∧ ‖den268 (rot x) s‖≤s+|x| := by
  have hw : ‖rot x‖≤1 := (rot_norm x).le
  have h := lower268 hw hs h1
  have hch := chord268 hx
  change |x|/3≤‖1-rot x‖ at hch
  have hr := h.1.trans (Complex.re_le_norm _)
  constructor
  · linarith
  · have eq : den268 (rot x) s = (1-rot x)+(s:ℂ)*rot x := by unfold den268; ring
    rw [eq]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,rot_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs,norm_sub_rev]
    have hl := Real.norm_exp_I_mul_ofReal_sub_one_le (x := x)
    change ‖rot x-1‖≤‖x‖ at hl
    rw [Real.norm_eq_abs] at hl
    linarith

theorem log_den_diff {s x : ℝ} (hs : 0<s) (h1 : s≤1) (hx : |x|≤Real.pi+1/2) :
    |Real.log ‖den268 (rot x) s‖-Real.log (s+|x|)|≤Real.log 7 := by
  have h := den_bounds hs h1 hx
  have hp : 0<s+|x| := by positivity
  have hd : 0<‖den268 (rot x) s‖ := by linarith
  have hlow := Real.log_le_log (div_pos hp (by norm_num : (0:ℝ)<7)) h.1
  rw [Real.log_div hp.ne' (by norm_num : (7:ℝ)≠0)] at hlow
  have hup := Real.log_le_log hd h.2
  exact abs_le.mpr ⟨by linarith, by linarith [Real.log_nonneg (by norm_num : (1:ℝ)≤7)]⟩

theorem clipped_log {d e x : ℝ} (he : 0<e) (hed : e≤d) :
    0≤Real.log ((d+|x|)/(e+|x|))-Real.log (base d e x) ∧
    Real.log ((d+|x|)/(e+|x|))-Real.log (base d e x)≤Real.log 2 := by
  have hp : 0<e+|x| := by positivity
  have hd : 0<d := he.trans_le hed
  have hmax : max d (e+|x|) ≤ d+|x| := max_le (by linarith [abs_nonneg x]) (by linarith)
  have hmax' : d+|x|≤2*max d (e+|x|) := by
    linarith [le_max_left d (e+|x|),le_max_right d (e+|x|)]
  have heq : base d e x = max d (e+|x|)/(e+|x|) := by
    rw [base,← max_div_div_right hp.le,div_self hp.ne',max_comm]
  rw [heq,Real.log_div (by positivity : d+|x|≠0) hp.ne',
    Real.log_div (by exact (lt_of_lt_of_le hd (le_max_left _ _)).ne') hp.ne']
  have hl := Real.log_le_log (hd.trans_le (le_max_left d (e+|x|))) hmax
  have hu := Real.log_le_log (by positivity : 0<d+|x|) hmax'
  rw [Real.log_mul (by norm_num : (2:ℝ)≠0) (hd.trans_le (le_max_left d _)).ne'] at hu
  constructor <;> linarith

theorem atom_compare (j : ℕ) {t : ℝ} (ht : t∈arc) :
    |(atom j (sample 1 t)).re-hj j t|≤2*Real.log 7+Real.log 2 ∧
    |(atom j (sample 1 t)).im|≤2*Real.pi := by
  have hx : |t-θ j|≤Real.pi+1/2 := abs_le.mpr ⟨by linarith [ht.1,θ_le j],by linarith [ht.2,θ_pos j]⟩
  have hδ := log_den_diff (δ_pos j) (δ_lt_one j).le hx
  have hε := log_den_diff (ε_pos j) (ε_lt_one j).le hx
  have hm := clipped_log (x:=t-θ j) (ε_pos j) (ε_lt_δ j).le
  have hp : 0<ε j+|t-θ j| := add_pos_of_pos_of_nonneg (ε_pos j) (abs_nonneg _)
  rw [Real.log_div ((add_pos_of_pos_of_nonneg (δ_pos j) (abs_nonneg _)).ne') hp.ne'] at hm
  unfold atom
  rw [rotate_sample]
  simp only [sample,Complex.ofReal_one,one_mul,A,Complex.sub_re,Complex.sub_im,Complex.log_re,Complex.log_im]
  change |Real.log ‖den268 (rot (t-θ j)) (δ j)‖ -
    Real.log ‖den268 (rot (t-θ j)) (ε j)‖ - hj j t|≤_ ∧ _
  have h2 := abs_le.mp hδ
  have h3 := abs_le.mp hε
  change 0 ≤ _ - _ - hj j t ∧ _ - _ - hj j t ≤ _ at hm
  constructor
  · apply abs_le.mpr
    constructor <;> linarith [h2.1,h2.2,h3.1,h3.2,hm.1,hm.2,Real.log_nonneg (by norm_num : (1:ℝ)≤2)]
  · refine (abs_sub _ _).trans ?_
    have h := add_le_add (Complex.abs_arg_le_pi (den268 (rot (t-θ j)) (δ j)))
      (Complex.abs_arg_le_pi (den268 (rot (t-θ j)) (ε j)))
    change |(den268 (rot (t-θ j)) (δ j)).arg|+|(den268 (rot (t-θ j)) (ε j)).arg|≤_
    linarith

theorem boundary_tail {t : ℝ} (ht : t∈arc) {j : ℕ} (hj : t∈E j) :
    ‖boundary t-atom j (sample 1 t)‖≤Ctail := by
  let f : ℕ → ℂ := fun i => if i=j then 0 else atom i (sample 1 t)
  have hle (i : ℕ) : ‖f i‖≤tailBound i := by
    by_cases h : i=j
    · simp [f,h,tail_pos]
    · simp only [f,if_neg h]
      exact off_E_bound i zero_le_one le_rfl ht (fun hi => h (unique_E hi hj))
  have hs : Summable (fun i => ‖f i‖) := tail_summable.of_nonneg_of_le (fun i => norm_nonneg _) hle
  have hsum : (fun i => atom i (sample 1 t)) =
      (fun i => f i + if i=j then atom j (sample 1 t) else 0) := by
    funext i; by_cases h:i=j <;> simp [f,h]
  have hi : Summable (fun i : ℕ => if i=j then atom j (sample 1 t) else 0) := by
    apply summable_of_ne_finset_zero (s := {j})
    intro i hi; simp at hi; simp [hi]
  have hone : (∑' i : ℕ, if i=j then atom j (sample 1 t) else 0)=atom j (sample 1 t) := by
    rw [tsum_eq_single j]
    · simp
    · intro i hi; simp [hi]
  unfold boundary symbol
  rw [hsum,hs.of_norm.tsum_add hi,hone,add_sub_cancel_right]
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum hle tail_summable)

def Kcompare := Ctail+2*Real.log 7+Real.log 2+2*Real.pi
theorem Kcompare_pos : 0≤Kcompare := by
  unfold Kcompare
  linarith [Ctail_nonneg,Real.log_nonneg (by norm_num : (1:ℝ)≤7),Real.log_nonneg (by norm_num : (1:ℝ)≤2),Real.pi_pos]

theorem compare_boundary {t : ℝ} (ht : t∈arc) :
    |(boundary t).re-H t|≤Kcompare ∧ |(boundary t).im|≤Kcompare := by
  have h0 := Ctail_nonneg
  have h7 := Real.log_nonneg (by norm_num : (1:ℝ)≤7)
  have h2 := Real.log_nonneg (by norm_num : (1:ℝ)≤2)
  have hp := Real.pi_pos
  by_cases h : ∃ j, t∈E j
  · obtain ⟨j,hj'⟩ := h
    have hg := atom_compare j ht
    have hn := boundary_tail ht hj'
    rw [H_at hj']
    have hr := (Complex.abs_re_le_norm (boundary t-atom j (sample 1 t))).trans hn
    have hi := (Complex.abs_im_le_norm (boundary t-atom j (sample 1 t))).trans hn
    rw [Complex.sub_re] at hr; rw [Complex.sub_im] at hi
    constructor <;> unfold Kcompare
    · calc |(boundary t).re-hj j t| ≤ |(boundary t).re-(atom j (sample 1 t)).re|+
          |(atom j (sample 1 t)).re-hj j t| := abs_sub_le _ _ _
        _ ≤ _ := by linarith [hg.1]
    · calc |(boundary t).im| ≤ |(boundary t).im-(atom j (sample 1 t)).im|+|(atom j (sample 1 t)).im| := by
            have hh : (boundary t).im = ((boundary t).im-(atom j (sample 1 t)).im)+(atom j (sample 1 t)).im := by ring
            exact (congrArg abs hh).le.trans (abs_add_le _ _)
        _ ≤ _ := by linarith [hg.2]
  · rw [H_off (by simpa only [not_exists] using h),sub_zero]
    have hn := norm_bound_off zero_le_one le_rfl ht (by simpa only [not_exists] using h)
    exact ⟨(Complex.abs_re_le_norm _).trans (hn.trans (by unfold Kcompare; linarith)),
      (Complex.abs_im_le_norm _).trans (hn.trans (by unfold Kcompare; linarith))⟩
end AV
