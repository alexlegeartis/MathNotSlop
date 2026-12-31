import Threshold

namespace ST
open Set Filter
open scoped Topology
noncomputable section

theorem ratio_top_radius {μ : ℝ} (hμ : 0<μ) :
    Tendsto (fun r : ℝ => ratio μ (r^2)) atTop (𝓝 (rightRatio μ)) := by
  let G := fun r : ℝ => r^2*F (r^2)
  have hg : Tendsto G atTop (𝓝 1) := by
    have hh := M_large_limit (μ:=1) (by norm_num)
    norm_num [S,F,G] at hh ⊢
    exact hh
  have hp := ((Real.continuousAt_rpow_const 1 μ (Or.inl one_ne_zero)).tendsto.comp hg)
  have hp' : Tendsto (fun r => (G r)^μ) atTop (𝓝 1) := by simpa [Function.comp_def] using hp
  have hm := M_large_limit hμ
  have h := (hm.div hp' one_ne_zero).const_mul ((Real.Gamma (1+μ))^2/2)
  unfold rightRatio
  have h' : Tendsto (fun r : ℝ => ((Real.Gamma (1+μ))^2/2)*((r^2)^μ*S (1+μ) r/(G r)^μ))
    atTop (𝓝 ((Real.Gamma (1+μ))^2/(2*μ))) := by
    change Tendsto (fun r : ℝ => ((Real.Gamma (1+μ))^2/2)*((r^2)^μ*S (1+μ) r/(G r)^μ)) atTop (𝓝 ((Real.Gamma (1+μ))^2/2*((1/μ)/1))) at h
    simpa only [div_one,div_div_eq_mul_div,div_eq_mul_inv,mul_assoc,mul_inv,one_mul,mul_one,inv_one] using h
  apply h'.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with r hr
  unfold G S ratio
  rw [Real.mul_rpow (sq_nonneg r) (F_pos (sq_nonneg r)).le]
  have hrp := Real.rpow_pos_of_pos (sq_pos_of_pos (show 0<r by linarith)) μ
  have hFp := Real.rpow_pos_of_pos (F_pos (sq_nonneg r)) μ
  field_simp [hrp.ne',hFp.ne']

def ratioSet (μ : ℝ) : Set ℝ := ratio μ '' Ioi 0

def sharp (μ : ℝ) : ℝ := if μ<1 then leftRatio μ else if μ=1 then 1/2 else rightRatio μ

theorem sharp_left_bound (hA : StrictConcaveOn ℝ U (Real.log ∘ A))
    {μ x : ℝ} (hμ : 0<μ) (hμ1 : μ<1) (hx : 0<x) : ratio μ x<leftRatio μ := by
  rw [← ratio_zero hμ]
  exact ratio_strict_anti hA hμ hμ1 (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx.le) hx

theorem sharp_right_bound (hA : StrictConcaveOn ℝ U (Real.log ∘ A))
    {μ x : ℝ} (hμ : 1<μ) (hx : 0≤x) : ratio μ x<rightRatio μ := by
  have h := ratio_strict_mono hA hμ
  have hbound : ratio μ (x+1)≤rightRatio μ := by
    apply ge_of_tendsto (ratio_top_radius (by linarith : 0<μ))
    filter_upwards [eventually_gt_atTop (max 1 (x+1))] with r hr
    have hr' : 1<r := (le_max_left _ _).trans_lt hr
    have hxr : x+1<r^2 := by
      have hh := (le_max_right 1 (x+1)).trans_lt hr
      nlinarith
    exact (h (mem_Ici.mpr (by linarith : 0≤x+1)) (mem_Ici.mpr (sq_nonneg r)) hxr).le
  exact (h (mem_Ici.mpr hx) (mem_Ici.mpr (by linarith : 0≤x+1)) (by linarith)).trans_le hbound

theorem sharp_isLUB (hA : StrictConcaveOn ℝ U (Real.log ∘ A)) {μ : ℝ} (hμ : 0<μ) :
    IsLUB (ratioSet μ) (sharp μ) := by
  rcases lt_trichotomy μ 1 with hm|rfl|hm
  · rw [sharp,if_pos hm]
    constructor
    · rintro _ ⟨x,hx,rfl⟩
      exact (sharp_left_bound hA hμ hm hx).le
    · intro b hb
      apply le_of_tendsto (ratio_limit_zero hμ)
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact hb ⟨x,hx,rfl⟩
  · simp only [sharp,lt_irrefl,if_false,if_true]
    constructor
    · rintro _ ⟨x,hx,rfl⟩
      rw [ratio_one (show 0<x from hx).le]
    · intro b hb
      have hh := hb ⟨1,by norm_num,rfl⟩
      rw [ratio_one (by norm_num)] at hh
      exact hh
  · rw [sharp,if_neg (not_lt_of_ge hm.le),if_neg hm.ne']
    constructor
    · rintro _ ⟨x,hx,rfl⟩
      exact (sharp_right_bound hA hm (show 0<x from hx).le).le
    · intro b hb
      apply le_of_tendsto (ratio_top_radius hμ)
      filter_upwards [eventually_gt_atTop (1:ℝ)] with r hr
      exact hb ⟨r^2,sq_pos_of_pos (show 0<r by linarith),rfl⟩

theorem sharp_sup (hA : StrictConcaveOn ℝ U (Real.log ∘ A)) {μ : ℝ} (hμ : 0<μ) :
    sSup (ratioSet μ)=sharp μ :=
  (sharp_isLUB hA hμ).csSup_eq ⟨ratio μ 1,⟨1,by norm_num,rfl⟩⟩

theorem sharp_not_attained (hA : StrictConcaveOn ℝ U (Real.log ∘ A))
    {μ x : ℝ} (hμ : 0<μ) (hμ1 : μ≠1) (hx : 0<x) :
    ratio μ x<sharp μ := by
  rcases lt_or_gt_of_ne hμ1 with hm|hm
  · simpa [sharp,hm] using sharp_left_bound hA hμ hm hx
  · simpa [sharp,not_lt_of_ge hm.le,hm.ne'] using sharp_right_bound hA hm hx.le

/-- Literal inequality (4.5) on its entire domain, not an abstract surrogate. -/
def Valid (μ : ℝ) : Prop :=
  ∀ r>0, (S 2 r)^μ > (Real.Gamma (1+μ))^2*M (1+μ) (r^2)/2

theorem valid_equiv_ratio {μ : ℝ} (hμ : 0<μ) :
    Valid μ ↔ ∀ x>0, ratio μ x<1 := by
  have hiff (x : ℝ) (hx : 0<x) :
      ratio μ x<1 ↔ (F x)^μ > (Real.Gamma (1+μ))^2*M (1+μ) x/2 := by
    unfold ratio
    rw [div_lt_iff₀ (mul_pos (by norm_num) (Real.rpow_pos_of_pos (F_pos hx.le) μ))]
    constructor <;> intro h <;> linarith
  constructor
  · intro h x hx
    apply (hiff x hx).2
    have hr := Real.sqrt_pos.2 hx
    specialize h (Real.sqrt x) hr
    unfold S F at *
    simpa [Real.sq_sqrt hx.le] using h
  · intro h r hr
    have hh := (hiff (r^2) (sq_pos_of_pos hr)).1 (h _ (sq_pos_of_pos hr))
    exact hh

theorem valid_iff_sharp (hA : StrictConcaveOn ℝ U (Real.log ∘ A)) {μ : ℝ} (hμ : 0<μ) :
    Valid μ ↔ sharp μ≤1 := by
  rw [valid_equiv_ratio hμ]
  constructor
  · intro hv
    exact (sharp_isLUB hA hμ).2 (by rintro _ ⟨x,hx,rfl⟩; exact (hv x hx).le)
  · intro hs x hx
    by_cases h : μ=1
    · subst μ; rw [ratio_one hx.le]; norm_num
    · exact (sharp_not_attained hA hμ h hx).trans_le hs

theorem classification_at_cutoff (hA : StrictConcaveOn ℝ U (Real.log ∘ A))
    {z μ : ℝ} (hz : z∈Ioo (0:ℝ) 1) (hz0 : Llog z=0) (hμ : 0<μ) :
    Valid μ ↔ z≤μ ∧ μ≤2 := by
  rw [valid_iff_sharp hA hμ]
  rcases lt_trichotomy μ 1 with hm|rfl|hm
  · rw [sharp,if_pos hm]
    have hs := cutoff_sign hz hz0 hμ hm.le
    have he : leftRatio z=1 := Real.log_injOn_pos (left_pos hz.1) (by norm_num) (by simpa [Llog] using hz0)
    constructor
    · intro hh
      exact ⟨le_of_not_gt (fun h => not_lt_of_ge hh (hs.1 h)),by linarith⟩
    · rintro ⟨h,_⟩
      rcases eq_or_lt_of_le h with rfl|h
      · rw [he]
      · exact (hs.2 h).le
  · norm_num [sharp,hz.2.le]
  · rw [sharp,if_neg (not_lt_of_ge hm.le),if_neg hm.ne']
    have hs := right_sign hm.le
    constructor
    · intro hh
      exact ⟨hz.2.le.trans hm.le,le_of_not_gt (fun h => not_lt_of_ge hh (hs.2 h))⟩
    · rintro ⟨_,h⟩
      rcases eq_or_lt_of_le h with rfl|h
      · rw [right_two]
      · exact (hs.1 h).le

theorem classification (hA : StrictConcaveOn ℝ U (Real.log ∘ A)) :
    ∃! z : ℝ, z∈Ioo 0 1 ∧
      (Real.Gamma (1+z))^2*zeta (1+2*z)=(2*zeta 3)^z ∧
      ∀ μ>0, (Valid μ ↔ z≤μ ∧ μ≤2) := by
  obtain ⟨z,hz,huniq⟩ := cutoff_unique
  refine ⟨z,⟨hz.1,hz.2,fun μ hμ=>classification_at_cutoff hA hz.1 ((root_equiv hz.1.1).2 hz.2) hμ⟩,?_⟩
  intro t ht
  exact huniq t ⟨ht.1,ht.2.1⟩

end
end ST
