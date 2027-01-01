import HilbertModel
import OuterSmooth
open Set Metric Filter Topology
open scoped ENNReal ContDiff
namespace BG
noncomputable section
variable (p : ℝ≥0∞) [Fact (1≤p)]
def S_i (D : MaxData) (g : Gaps p.toReal) (i : ℕ) (x : H) :=
  mix D ‖x‖ (M p g i x)
def N_i (D : MaxData) (g : Gaps p.toReal) (i : ℕ) (x : H) :=
  outer D ‖x‖ (M p g i x)

lemma S_nonneg (D : MaxData) (g : Gaps p.toReal) (i : ℕ) (x : H) :
    0≤S_i p D g i x := mix_nonneg D (norm_nonneg _) (M_nonneg p g i x)
lemma S_add (D : MaxData) (g : Gaps p.toReal) (i : ℕ) (x y : H) :
    S_i p D g i (x+y)≤S_i p D g i x+S_i p D g i y := by
  unfold S_i
  exact (mix_mono D (norm_add_le _ _) (M_add p g i x y) (norm_nonneg _) (M_nonneg p g i _)).trans
    (mix_add D (norm_nonneg _) (norm_nonneg _) (M_nonneg p g i _) (M_nonneg p g i _))
lemma S_hom (D : MaxData) (g : Gaps p.toReal) (i : ℕ) (a : ℝ) (x : H) :
    S_i p D g i (a•x) = |a| * S_i p D g i x := by
  unfold S_i
  rw [norm_smul,Real.norm_eq_abs,M_hom,mix_hom D (abs_nonneg _)]
lemma N_sq (D : MaxData) (g : Gaps p.toReal) (i : ℕ) (x : H) :
    (N_i p D g i x)^2=‖x‖^2+(S_i p D g i x)^2 := by
  unfold N_i outer S_i
  rw [abs_of_nonneg (norm_nonneg x),abs_of_nonneg (M_nonneg p g i x),eu2_sq]
lemma N_nonneg (D : MaxData) (g : Gaps p.toReal) (i : ℕ) (x : H) :
    0≤N_i p D g i x := outer_nonneg ..
lemma N_ge (D : MaxData) (g : Gaps p.toReal) (i : ℕ) (x : H) :
    ‖x‖≤N_i p D g i x := by unfold N_i; simpa using outer_ge_left D ‖x‖ (M p g i x)
lemma N_baseline_ge (D : MaxData) (g : Gaps p.toReal) (i : ℕ) (x : H) :
    eu2 ‖x‖ ‖x‖≤N_i p D g i x := by
  unfold N_i outer
  rw [abs_of_nonneg (norm_nonneg x),abs_of_nonneg (M_nonneg p g i x)]
  exact eu2_mono (le_refl _) (mix_ge D (norm_nonneg _) (M_nonneg p g i x)).1 (norm_nonneg _) (norm_nonneg _)
lemma N_add (D : MaxData) (g : Gaps p.toReal) (i : ℕ) (x y : H) :
    N_i p D g i (x+y)≤N_i p D g i x+N_i p D g i y := by
  unfold N_i
  exact (outer_mono D (norm_add_le _ _) (M_add p g i x y) (norm_nonneg _) (M_nonneg p g i _)).trans
    (outer_add D _ _ _ _)
lemma N_hom (D : MaxData) (g : Gaps p.toReal) (i : ℕ) (a : ℝ) (x : H) :
    N_i p D g i (a•x) = |a| * N_i p D g i x := by
  unfold N_i; rw [norm_smul,Real.norm_eq_abs,M_hom,outer_hom,abs_abs]
lemma eu2_le_sum {a b : ℝ} (ha : 0≤a) (hb : 0≤b) : eu2 a b≤a+b := by
  have hh := eu2_add a 0 0 b
  simp only [add_zero,zero_add,eu2,zero_pow (by decide : (2:ℕ)≠0),
    Real.sqrt_sq_eq_abs,abs_of_nonneg ha,abs_of_nonneg hb] at hh
  exact hh
lemma N_upper (hp : 0<p.toReal) (D : MaxData) (g : Gaps p.toReal) (i : ℕ) (x : H) :
    N_i p D g i x≤4*‖x‖ := by
  unfold N_i outer
  rw [abs_of_nonneg (norm_nonneg x),abs_of_nonneg (M_nonneg p g i x)]
  have h := eu2_le_sum (norm_nonneg x) (mix_nonneg D (norm_nonneg x) (M_nonneg p g i x))
  have hM := M_bound p hp g i x
  have hM' : M p g i x≤(11/10)*‖x‖ := by linarith [coord_le x 0,coord_le x (i+1)]
  have hS := mix_upper D (norm_nonneg x) (M_nonneg p g i x)
  linarith [mul_le_mul_of_nonneg_left hM' (by norm_num : 0≤(104/100:ℝ)),norm_nonneg x]

def rawNorm (D : MaxData) (g : Gaps p.toReal) (x : H) : ℝ :=
  sSup (Set.range fun i=>N_i p D g i x)
lemma raw_bdd (hp : 0<p.toReal) (D : MaxData) (g : Gaps p.toReal) (x : H) :
    BddAbove (range fun i=>N_i p D g i x) := ⟨4*‖x‖,by rintro _ ⟨i,rfl⟩; exact N_upper p hp D g i x⟩
lemma N_le_raw (hp : 0<p.toReal) (D : MaxData) (g : Gaps p.toReal) (i : ℕ) (x : H) :
    N_i p D g i x≤rawNorm p D g x := le_csSup (raw_bdd p hp D g x) (mem_range_self i)
lemma raw_le (D : MaxData) (g : Gaps p.toReal) (x : H) {a : ℝ}
    (h : ∀ i, N_i p D g i x≤a) : rawNorm p D g x≤a := by
  exact csSup_le (range_nonempty _) (by rintro _ ⟨i,rfl⟩; exact h i)
lemma raw_bounds (hp : 0<p.toReal) (D : MaxData) (g : Gaps p.toReal) (x : H) :
    ‖x‖≤rawNorm p D g x ∧ rawNorm p D g x≤4*‖x‖ :=
  ⟨(N_ge p D g 0 x).trans (N_le_raw p hp D g 0 x),raw_le p D g x (fun i=>N_upper p hp D g i x)⟩
lemma raw_add (hp : 0<p.toReal) (D : MaxData) (g : Gaps p.toReal) (x y : H) :
    rawNorm p D g (x+y)≤rawNorm p D g x+rawNorm p D g y :=
  raw_le p D g _ fun i=>(N_add p D g i x y).trans
    (add_le_add (N_le_raw p hp D g i x) (N_le_raw p hp D g i y))
lemma raw_hom (hp : 0<p.toReal) (D : MaxData) (g : Gaps p.toReal) (t : ℝ) (x : H) :
    rawNorm p D g (t•x) = |t| * rawNorm p D g x := by
  by_cases ht : t=0
  · subst t
    have H := raw_bounds p hp D g 0
    simp at H ⊢
    linarith
  have ht' := abs_pos.mpr ht
  apply le_antisymm
  · apply raw_le
    intro i
    rw [N_hom p D g i]
    exact mul_le_mul_of_nonneg_left (N_le_raw p hp D g i x) ht'.le
  · rw [mul_comm]
    apply (le_div_iff₀ ht').1
    apply raw_le
    intro i
    apply (le_div_iff₀ ht').2
    rw [mul_comm,←N_hom p D g i]
    exact N_le_raw p hp D g i (t•x)
theorem raw_isNorm (hp : 0<p.toReal) (D : MaxData) (g : Gaps p.toReal) :
    IsNormFn (rawNorm p D g) := by
  refine ⟨fun x=>(norm_nonneg x).trans (raw_bounds p hp D g x).1,?_ ,raw_hom p hp D g,raw_add p hp D g⟩
  intro x; constructor
  · intro hx; have h := (raw_bounds p hp D g x).1; rw [hx] at h; exact norm_eq_zero.mp (le_antisymm h (norm_nonneg _))
  · rintro rfl
    have h := raw_bounds p hp D g 0
    simp at h; linarith

lemma N_inactive (hp : 0<p.toReal) (D : MaxData) (g : Gaps p.toReal) (i : ℕ) (x : H)
    (hx : |x (i+1)| ≤ (4/5:ℝ)*‖x‖) : N_i p D g i x=eu2 ‖x‖ ‖x‖ := by
  have h := M_bound p hp g i x
  have hM : (105/100:ℝ)*M p g i x≤‖x‖ := by
    linarith [coord_le x 0,mul_le_mul_of_nonneg_left h (by norm_num : 0≤(105/100:ℝ)),norm_nonneg x]
  unfold N_i outer
  rw [abs_of_nonneg (norm_nonneg x),abs_of_nonneg (M_nonneg p g i x),mix_left D (M_nonneg p g i x) hM]
lemma raw_eq_single (hp : 0<p.toReal) (D : MaxData) (g : Gaps p.toReal) (i : ℕ) (x : H)
    (h : ∀ j≠i, |x (j+1)| ≤ (4/5:ℝ)*‖x‖) :
    rawNorm p D g x=N_i p D g i x := by
  refine le_antisymm (raw_le p D g x ?_) (N_le_raw p hp D g i x)
  intro j
  by_cases he : j=i
  · simp [he]
  · rw [N_inactive p hp D g j x (h j he)]
    exact N_baseline_ge p D g i x

/-- Uniform local selection of a single possible active index. Adapted from
    the coordinator's IV-2128 support, with indices shifted to positive coordinates. -/
lemma unique_large (x : H) :
    ∃ i : ℕ, ∀ j≠i, |x (j+1)| ≤ (3/4:ℝ)*‖x‖ := by
  by_cases h : ∃ i : ℕ, (3/4:ℝ)*‖x‖ < |x (i+1)|
  · obtain ⟨i,hi⟩ := h
    refine ⟨i,?_⟩
    intro j hji
    by_contra! hbig
    have ha := pow_lt_pow_left₀ hi (by positivity) (by decide : (2:ℕ)≠0)
    have hb := pow_lt_pow_left₀ hbig (by positivity) (by decide : (2:ℕ)≠0)
    nlinarith [coords_sq x (show i+1≠j+1 by omega)]
  · push_neg at h
    exact ⟨0,fun j _=>h j⟩
lemma locally_one_large (x : H) (hx : x≠0) :
    ∃ i : ℕ, ∀ y : H, ‖y-x‖<‖x‖/40 → ∀ j≠i,
      |y (j+1)| < (4/5:ℝ)*‖y‖ := by
  obtain ⟨i,hi⟩ := unique_large x
  refine ⟨i,?_⟩
  intro y hy j hj
  have hb := coord_le (y-x) (j+1)
  change |y (j+1)-x (j+1)| ≤ ‖y-x‖ at hb
  have hc := norm_sub_norm_le x y
  rw [norm_sub_rev] at hc
  linarith [hi j hj,abs_sub_abs_le_abs_sub (y (j+1)) (x (j+1)),norm_pos_iff.mpr hx]
theorem raw_local (hp : 0<p.toReal) (D : MaxData) (g : Gaps p.toReal) (x : H) (hx : x≠0) :
    ∃ i, ∀ y : H, ‖y-x‖<‖x‖/40 → rawNorm p D g y=N_i p D g i y := by
  obtain ⟨i,hi⟩ := locally_one_large x hx
  exact ⟨i,fun y hy=>raw_eq_single p hp D g i y fun j hj=>(hi y hy j hj).le⟩

def UC_fn {X : Type*} [AddCommGroup X] [Module ℝ X] (N : X→ℝ) : Prop :=
  ∀ ε : ℝ, 0<ε → ∃ δ : ℝ, 0<δ ∧ ∀ x y, N x=1 → N y=1 → ε≤N (x-y) →
    N ((1/2:ℝ)•(x+y))≤1-δ

lemma N_mid_sq (D : MaxData) (g : Gaps p.toReal) (i : ℕ) (x y : H) :
    (N_i p D g i ((1/2:ℝ)•(x+y)))^2 ≤
      ((N_i p D g i x)^2+(N_i p D g i y)^2)/2-‖x-y‖^2/4 := by
  have hs : S_i p D g i ((1/2:ℝ)•(x+y))≤(S_i p D g i x+S_i p D g i y)/2 := by
    rw [S_hom,abs_of_nonneg (by norm_num : 0≤(1/2:ℝ))]
    linarith [S_add p D g i x y]
  have hs2 := pow_le_pow_left₀ (S_nonneg p D g i ((1/2:ℝ)•(x+y))) hs 2
  have hPara := parallelogram_law_with_norm ℝ x y
  rw [N_sq,N_sq,N_sq,norm_smul,Real.norm_of_nonneg (by norm_num : 0≤(1/2:ℝ))]
  nlinarith [sq_nonneg (S_i p D g i x-S_i p D g i y)]
theorem raw_uc (hp : 0<p.toReal) (D : MaxData) (g : Gaps p.toReal) :
    UC_fn (rawNorm p D g) := by
  intro ε he
  refine ⟨ε^2/128,by positivity,?_⟩
  intro x y hx hy hd
  have he' : ε/4≤‖x-y‖ := by linarith [(raw_bounds p hp D g (x-y)).2]
  have he2 := pow_le_pow_left₀ (by positivity : 0≤ε/4) he' 2
  apply raw_le
  intro i
  have h1 := N_le_raw p hp D g i x
  have h2 := N_le_raw p hp D g i y
  rw [hx] at h1
  rw [hy] at h2
  have h12 := pow_le_pow_left₀ (N_nonneg p D g i x) h1 2
  have h22 := pow_le_pow_left₀ (N_nonneg p D g i y) h2 2
  have hh := N_mid_sq p D g i x y
  have hn := N_nonneg p D g i ((1/2:ℝ)•(x+y))
  have hnorm1 : N_i p D g i ((1/2:ℝ)•(x+y))≤1 := by
    rw [N_hom,abs_of_nonneg (by norm_num : 0≤(1/2:ℝ))]
    linarith [N_add p D g i x y]
  have hmul := mul_nonneg (sub_nonneg.mpr hnorm1) (sub_nonneg.mpr hnorm1)
  nlinarith
end
end BG
