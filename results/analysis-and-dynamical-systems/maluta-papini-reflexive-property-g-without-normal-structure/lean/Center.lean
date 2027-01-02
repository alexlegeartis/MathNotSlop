import Norm
noncomputable section
open scoped BigOperators InnerProductSpace
open Set
namespace MP
variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {e : I → H} (he : Orthonormal ℝ e)
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
def mid (x y : V) : V := (1/2:ℝ) • (x+y)
lemma mid_eq {x y : V} : mid x y = (1/2:ℝ) • x + (1/2:ℝ) • y := by
  simp [mid,smul_add]
lemma mid_mem {S : Set V} (hc : Convex ℝ S) {x y : V} (hx : x∈S) (hy : y∈S) :
    mid x y ∈ S := by
  rw [mid_eq]
  exact hc hx hy (by norm_num) (by norm_num) (by norm_num)
lemma sub_mid (a x y : V) : a - mid x y = mid (a-x) (a-y) := by
  unfold mid
  rw [show a - x + (a-y) = (a+a)-(x+y) by abel, smul_sub, ← two_smul ℝ,
      smul_smul]
  norm_num
lemma norm_mid (x y : H) : ‖mid x y‖ ≤ (‖x‖+‖y‖)/2 := by
  rw [mid,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : 0 ≤ (1/2:ℝ))]
  linarith [norm_add_le x y]
lemma mid_sq (x y : H) :
    ‖mid x y‖^2 = (‖x‖^2+‖y‖^2)/2 - ‖x-y‖^2/4 := by
  rw [mid,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : 0 ≤ (1/2:ℝ))]
  linarith [parallelogram_law_with_norm ℝ x y, show ((1/2:ℝ)*‖x+y‖)^2 = ‖x+y‖^2/4 by ring]
lemma gap_mid {a x y : H} {M : ℝ} (hM : 0 < M) (hx : ‖a-x‖ ≤ M)
    (hy : ‖a-y‖ ≤ M) :
    ‖a-mid x y‖ ≤ M - ‖x-y‖^2/(8*M) := by
  have B : ‖a-mid x y‖ ≤ M := by rw [sub_mid]; linarith [norm_mid (a-x) (a-y)]
  have heq : ‖a-mid x y‖^2 = (‖a-x‖^2+‖a-y‖^2)/2 - ‖x-y‖^2/4 := by
    rw [sub_mid,mid_sq,show a-x-(a-y) = -(x-y) by abel,norm_neg]
  have hS : ‖a-mid x y‖^2 ≤ M^2 - ‖x-y‖^2/4 := by
    nlinarith [norm_nonneg (a-x),norm_nonneg (a-y)]
  apply (le_sub_iff_add_le).2
  have hP := mul_le_mul_of_nonneg_left (show M+‖a-mid x y‖ ≤ 2*M by linarith)
    (sub_nonneg.mpr B)
  have hQ : ‖x-y‖^2 ≤ 8*M*(M-‖a-mid x y‖) := by nlinarith
  have hR : ‖x-y‖^2/(8*M) ≤ M-‖a-mid x y‖ := (div_le_iff₀ (by positivity)).2 (by nlinarith)
  linarith
lemma mid_fst (x y : H × ℝ) : (mid x y).1 = mid x.1 y.1 := rfl
lemma mid_snd (x y : H × ℝ) : (mid x y).2 = mid x.2 y.2 := rfl
include he
lemma center_H {C : Set (H × ℝ)} {D : ℝ} (hD : 0 < D) (hne : C.Nonempty)
    (hc : Convex ℝ C) (diam : ∀ a ∈ C, ∀ b ∈ C, N e (a-b) ≤ D) :
    ∃ c ∈ C, ∃ r < D, ∀ a∈C, ‖a.1-c.1‖/2 ≤ r := by
  classical
  by_cases hx : ∃ p∈C, ∃ q∈C, p.1 ≠ q.1
  · obtain ⟨p,hp,q,hq,hpq⟩ := hx
    refine ⟨mid p q,mid_mem hc hp hq,D-‖p.1-q.1‖^2/(32*D),?_,?_⟩
    · have h : 0 < ‖p.1-q.1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hpq)
      have : 0 < ‖p.1-q.1‖^2/(32*D) := by positivity
      linarith
    · intro a ha
      have h1 := (N_le_iff he _ _).1 (diam a ha p hp)
      have h2 := (N_le_iff he _ _).1 (diam a ha q hq)
      simp only [Prod.fst_sub] at h1 h2
      have B := gap_mid (a:=a.1) (x:=p.1) (y:=q.1) (M:=2*D) (by positivity) (by linarith [h1.1]) (by linarith [h2.1])
      rw [mid_fst]
      have hE : ‖p.1-q.1‖^2/(8*(2*D)) = 2*(‖p.1-q.1‖^2/(32*D)) := by ring
      rw [hE] at B; linarith
  · push_neg at hx
    obtain ⟨p,hp⟩ := hne
    refine ⟨p,hp,0,hD,?_⟩
    intro a ha; simp [hx a ha p hp]
lemma center_T {C : Set (H × ℝ)} {D : ℝ} (hD : 0 < D) (hne : C.Nonempty)
    (hc : Convex ℝ C) (diam : ∀ a ∈ C, ∀ b ∈ C, N e (a-b) ≤ D) :
    ∃ c ∈ C, ∃ r < D, ∀ a∈C, |a.2-c.2| ≤ r := by
  classical
  by_cases hx : ∃ p∈C, ∃ q∈C, p.2 ≠ q.2
  · obtain ⟨p,hp,q,hq,hpq⟩ := hx
    refine ⟨mid p q,mid_mem hc hp hq,D-‖p.2-q.2‖^2/(8*D),?_,?_⟩
    · have h : 0 < ‖p.2-q.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hpq)
      have : 0 < ‖p.2-q.2‖^2/(8*D) := by positivity
      linarith
    · intro a ha
      have h1 := (N_le_iff he _ _).1 (diam a ha p hp)
      have h2 := (N_le_iff he _ _).1 (diam a ha q hq)
      simp only [Prod.snd_sub] at h1 h2
      have B := gap_mid (a:=a.2) (x:=p.2) (y:=q.2) (M:=D) hD
        (by simpa [Real.norm_eq_abs] using h1.2.1) (by simpa [Real.norm_eq_abs] using h2.2.1)
      simpa [mid_snd, Real.norm_eq_abs] using B
  · push_neg at hx
    obtain ⟨p,hp⟩ := hne
    refine ⟨p,hp,0,hD,?_⟩
    intro a ha; simp [hx a ha p hp]
omit he in
def GoodCenter (C : Set (H × ℝ)) (D : ℝ) (c : H × ℝ) :=
  ∃ r < D, ∀ a∈C, ‖a.1-c.1‖/2 ≤ r ∧ |a.2-c.2| ≤ r
lemma good_center {C : Set (H × ℝ)} {D : ℝ} (hD : 0 < D) (hne : C.Nonempty)
    (hc : Convex ℝ C) (diam : ∀ a ∈ C, ∀ b ∈ C, N e (a-b) ≤ D) :
    ∃ c ∈ C, GoodCenter C D c := by
  obtain ⟨x,hx,r,hr,hxr⟩ := center_H he hD hne hc diam
  obtain ⟨y,hy,s,hs,hys⟩ := center_T he hD hne hc diam
  refine ⟨mid x y,mid_mem hc hx hy,max ((D+r)/2) ((D+s)/2),max_lt (by linarith) (by linarith),?_⟩
  intro a ha
  have hxD := (N_le_iff he _ _).1 (diam a ha x hx)
  have hyD := (N_le_iff he _ _).1 (diam a ha y hy)
  simp only [Prod.fst_sub,Prod.snd_sub] at hxD hyD
  constructor
  · rw [mid_fst,sub_mid]
    apply le_trans _ (le_max_left _ _)
    linarith [norm_mid (a.1-x.1) (a.1-y.1),hxr a ha,hyD.1]
  · rw [mid_snd,sub_mid,← Real.norm_eq_abs]
    apply le_trans _ (le_max_right _ _)
    have H := norm_mid (a.2-x.2) (a.2-y.2)
    simp only [Real.norm_eq_abs] at H ⊢
    linarith [hys a ha,hxD.2.1]
lemma mix_good {C : Set (H × ℝ)} {D : ℝ} {x y : H × ℝ}
    (diam : ∀ a∈C, ∀ b∈C, N e (a-b) ≤ D) (hx : x∈C) (hy : GoodCenter C D y) :
    GoodCenter C D (mid x y) := by
  obtain ⟨r,hr,hyr⟩ := hy
  refine ⟨(D+r)/2,by linarith,?_⟩
  intro a ha
  have H := (N_le_iff he _ _).1 (diam a ha x hx)
  simp only [Prod.fst_sub,Prod.snd_sub] at H
  constructor
  · rw [mid_fst,sub_mid]
    linarith [norm_mid (a.1-x.1) (a.1-y.1),H.1,(hyr a ha).1]
  · rw [mid_snd,sub_mid,← Real.norm_eq_abs]
    have B := norm_mid (a.2-x.2) (a.2-y.2)
    simp only [Real.norm_eq_abs] at B ⊢
    linarith [B,H.2.1,(hyr a ha).2]
end MP
