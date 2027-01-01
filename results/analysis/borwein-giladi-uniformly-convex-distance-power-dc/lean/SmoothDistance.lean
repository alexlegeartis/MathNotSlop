import SmoothNorm
open Set Metric
open scoped ENNReal ContDiff
namespace BG
noncomputable section
variable (p : ℝ≥0∞) [Fact (1≤p)]
def K : ℝ := 1+(103/100)^2
def R : ℝ := Real.sqrt K
lemma K_pos : 0<K := by norm_num [K]
lemma R_pos : 0<R := Real.sqrt_pos.2 K_pos
lemma R_sq : R^2=K := Real.sq_sqrt K_pos.le

def renorm (D : MaxData) (g : Gaps p.toReal) (x : H) := rawNorm p D g x/R
lemma renorm_nonneg (hp : 0<p.toReal) (D : MaxData) (g : Gaps p.toReal) (x : H) :
    0≤renorm p D g x := div_nonneg ((raw_isNorm p hp D g).1 x) R_pos.le
lemma renorm_sq (D : MaxData) (g : Gaps p.toReal) (x : H) :
    (renorm p D g x)^2=(rawNorm p D g x)^2/K := by rw [renorm,div_pow,R_sq]

def hdvec {p : ℝ} (g : Gaps p) (t : ℝ) (i : ℕ) : H := t•e 0-hpoint g i
lemma hdvec_eq {p : ℝ} (g : Gaps p) (t : ℝ) (i : ℕ) :
    hdvec g t i=(t-g.t i)•e 0-e (i+1) := by
  unfold hdvec hpoint; rw [sub_smul]; abel
lemma hdvec_0 {p : ℝ} (g : Gaps p) (t : ℝ) (i : ℕ) : hdvec g t i 0=t-g.t i := by
  rw [hdvec_eq]; change (t-g.t i)*e 0 0-e (i+1) 0=t-g.t i
  simp [e_ne (by omega : 0≠i+1)]
lemma hdvec_i {p : ℝ} (g : Gaps p) (t : ℝ) (i : ℕ) : hdvec g t i (i+1)= -1 := by
  rw [hdvec_eq]; change (t-g.t i)*e 0 (i+1)-e (i+1) (i+1)= -1
  simp [e_ne (by omega : i+1≠0)]
lemma hdvec_j {p : ℝ} (g : Gaps p) (t : ℝ) {i j : ℕ} (hj : j≠i) : hdvec g t i (j+1)=0 := by
  rw [hdvec_eq]; change (t-g.t i)*e 0 (j+1)-e (i+1) (j+1)=0
  simp [e_ne (by omega : j+1≠0),e_ne (by omega : j+1≠i+1)]
lemma hdvec_norm_sq {p : ℝ} (g : Gaps p) (t : ℝ) (i : ℕ) :
    ‖hdvec g t i‖^2=1+(t-g.t i)^2 := by
  rw [hdvec_eq]
  have ho : inner ℝ ((t-g.t i)•e 0) (e (i+1))=0 := by
    rw [real_inner_smul_left,e_orth (by omega : i+1≠0),mul_zero]
  rw [norm_sub_sq_real,ho,norm_smul,Real.norm_eq_abs,e_norm,e_norm,mul_one,sq_abs]
  ring

lemma M_hdvec_pow (hp : 0<p.toReal) (g : Gaps p.toReal) (t : ℝ) (i : ℕ) :
    (M p g i (hdvec g t i))^p.toReal =
      1-(tau g i)^p.toReal+(((t-g.t i)/10)^2+(tau g i)^2)^(p.toReal/2) := by
  rw [M_formula p hp,hdvec_0,hdvec_i,abs_neg,abs_one,Real.one_rpow,mul_one,mul_neg_one,neg_sq]
  have ht := (Real.rpow_le_rpow_iff (tau_pos g i).le (by norm_num) hp).2 (tau_small g i).le
  rw [Real.one_rpow] at ht
  rw [←Real.rpow_mul (by positivity [sub_nonneg.mpr ht]),div_mul_cancel₀ _ hp.ne',Real.rpow_one]

lemma M_hdvec_ge (hp : 0<p.toReal) (g : Gaps p.toReal) (t : ℝ) (i : ℕ) :
    1≤M p g i (hdvec g t i) := by
  have H := M_hdvec_pow p hp g t i
  have h := Real.rpow_le_rpow (show 0≤(tau g i)^2 by positivity)
    (show (tau g i)^2≤((t-g.t i)/10)^2+(tau g i)^2 by nlinarith [sq_nonneg ((t-g.t i)/10)])
    (show 0≤p.toReal/2 by positivity)
  have he : ((tau g i)^2)^(p.toReal/2)=(tau g i)^p.toReal := by
    rw [←Real.rpow_natCast,←Real.rpow_mul (tau_pos g i).le]
    norm_num only [Nat.cast_ofNat]; rw [show (2:ℝ)*(p.toReal/2)=p.toReal by ring]
  rw [he] at h
  apply (Real.rpow_le_rpow_iff (by norm_num : 0≤(1:ℝ)) (M_nonneg p g i _) hp).1
  rw [Real.one_rpow,H]; linarith
lemma M_hdvec_at_center (hp : 0<p.toReal) (g : Gaps p.toReal) (i : ℕ) :
    M p g i (hdvec g (g.t i) i)=1 := by
  have H := M_hdvec_pow p hp g (g.t i) i
  simp only [sub_self,zero_div,zero_pow (by decide : (2:ℕ)≠0),zero_add] at H
  have he : ((tau g i)^2)^(p.toReal/2)=(tau g i)^p.toReal := by
    rw [←Real.rpow_natCast,←Real.rpow_mul (tau_pos g i).le]
    norm_num only [Nat.cast_ofNat]; rw [show (2:ℝ)*(p.toReal/2)=p.toReal by ring]
  rw [he,sub_add_cancel] at H
  apply le_antisymm ?_ (M_hdvec_ge p hp g _ i)
  apply (Real.rpow_le_rpow_iff (M_nonneg p g i _) (by norm_num : 0≤(1:ℝ)) hp).1
  rw [H,Real.one_rpow]

lemma hdvec_raw_sq (hp : 0<p.toReal) (D : MaxData) (g : Gaps p.toReal) {t : ℝ}
    (ht : 0≤t) (ht1 : t≤1/100) (i : ℕ) :
    (rawNorm p D g (hdvec g t i))^2 = 1+(t-g.t i)^2+
      (103/100)^2*(M p g i (hdvec g t i))^2 := by
  have he := raw_eq_single p hp D g i (hdvec g t i) (fun j hj => by rw [hdvec_j g t hj,abs_zero]; positivity)
  rw [he,N_sq,hdvec_norm_sq]
  have hdiff : |t-g.t i| ≤ 1/100 := by rw [abs_le]; constructor <;> linarith [g.t_pos i,g.t_small i]
  have hh : ‖hdvec g t i‖≤101/100 := by
    have hh2 := pow_le_pow_left₀ (abs_nonneg _) hdiff 2
    rw [sq_abs] at hh2
    have hs := hdvec_norm_sq g t i
    by_contra! hbad
    have HH := pow_lt_pow_left₀ hbad (by norm_num : 0≤(101/100:ℝ)) (by decide : (2:ℕ)≠0)
    nlinarith
  have hM := M_hdvec_ge p hp g t i
  have hML : ‖hdvec g t i‖≤(101/100)*M p g i (hdvec g t i) := by linarith
  rw [S_i,mix_right D (norm_nonneg _) (M_nonneg p g i _) hML,mul_pow]

lemma renorm_hdvec_ge_one (hp : 0<p.toReal) (D : MaxData) (g : Gaps p.toReal) {t : ℝ}
    (ht : 0≤t) (ht1 : t≤1/100) (i : ℕ) :
    1≤renorm p D g (hdvec g t i) := by
  have hh := M_hdvec_ge p hp g t i
  have hs := pow_le_pow_left₀ (by norm_num : 0≤(1:ℝ)) hh 2
  have hsq := hdvec_raw_sq p hp D g ht ht1 i
  have hN := renorm_sq p D g (hdvec g t i)
  rw [hsq] at hN
  have hN' : 1≤(renorm p D g (hdvec g t i))^2 := by
    rw [hN]
    apply (le_div_iff₀ K_pos).2
    norm_num [K] at *
    nlinarith [sq_nonneg (t-g.t i)]
  by_contra! hbad
  have H := pow_lt_pow_left₀ hbad (renorm_nonneg p hp D g _) (by decide : (2:ℕ)≠0)
  exact (not_lt_of_ge hN') (by simpa only [one_pow] using H)
lemma renorm_hdvec_center (hp : 0<p.toReal) (D : MaxData) (g : Gaps p.toReal) (i : ℕ) :
    renorm p D g (hdvec g (g.t i) i)=1 := by
  have hh := renorm_sq p D g (hdvec g (g.t i) i)
  rw [hdvec_raw_sq p hp D g (g.t_pos i).le (g.t_small i).le,M_hdvec_at_center p hp,sub_self] at hh
  have he : (renorm p D g (hdvec g (g.t i) i))^2=1 := by
    rw [hh]; simp only [zero_pow (by decide : (2:ℕ)≠0),add_zero,one_pow,mul_one]
    rw [←K,div_self K_pos.ne']
  exact (sq_eq_sq₀ (renorm_nonneg p hp D g _) (by norm_num)).1 (by simpa using he)

lemma M_mid_gap (hp : 1<p.toReal) (g : Gaps p.toReal) (i j : ℕ) :
    1+(g.ell j/20)^p.toReal/2 ≤ (M p g i (hdvec g (g.mid j) i))^p.toReal := by
  let d := g.mid j-g.t i
  let A := |d|/10
  have hA : 0≤A := by positivity
  have hA' : 0<A := by have H := g.mid_sep j i; change g.ell j/2≤|d| at H; unfold A; exact div_pos ((show 0<g.ell j/2 by positivity [g.ell_pos j]).trans_le H) (by norm_num)
  have hsep : g.ell j/20≤A := by unfold A; linarith [g.mid_sep j i]
  have ht : tau g i≤A/2 := by
    have H := tau_mid_sep g i j
    change 500*tau g i≤|d| at H
    unfold A; linarith [tau_pos g i]
  have hτ := Real.rpow_le_rpow (tau_pos g i).le ht (by linarith : 0≤p.toReal)
  rw [show A/2=A*(1/2:ℝ) by ring,Real.mul_rpow hA (by norm_num)] at hτ
  have hhalf : (1/2:ℝ)^p.toReal≤1/2 := by
    have H := Real.rpow_le_rpow_of_exponent_ge (by norm_num : 0<(1/2:ℝ)) (by norm_num) hp.le
    simpa using H
  have hτ' : (tau g i)^p.toReal≤A^p.toReal/2 := by
    have H := mul_le_mul_of_nonneg_left hhalf (Real.rpow_nonneg hA p.toReal)
    linarith
  have hr := Real.rpow_le_rpow (show 0≤A^2 by positivity)
    (show A^2≤(d/10)^2+(tau g i)^2 by
      unfold A; rw [div_pow, sq_abs,div_pow]; linarith [sq_nonneg (tau g i)])
    (show 0≤p.toReal/2 by positivity)
  have hE : (A^2)^(p.toReal/2)=A^p.toReal := by
    rw [←Real.rpow_natCast,←Real.rpow_mul hA]
    norm_num only [Nat.cast_ofNat]; rw [show (2:ℝ)*(p.toReal/2)=p.toReal by ring]
  rw [hE] at hr
  have hG := Real.rpow_le_rpow (show 0≤g.ell j/20 by positivity [g.ell_pos j]) hsep (by linarith : 0≤p.toReal)
  rw [M_hdvec_pow p (by linarith : 0<p.toReal)]
  change 1+(g.ell j/20)^p.toReal/2≤1-(tau g i)^p.toReal+((d/10)^2+(tau g i)^2)^(p.toReal/2)
  linarith

def gapC (p : ℝ≥0∞) : ℝ := ((103/100)^2/(2*K))*(1/20:ℝ)^p.toReal
lemma gapC_pos (p : ℝ≥0∞) : 0<gapC p := by unfold gapC; positivity [K_pos]
lemma gapC_le_one (hp : 0<p.toReal) : gapC p≤1 := by
  have h := Real.rpow_le_rpow (by norm_num : 0≤(1/20:ℝ)) (by norm_num : (1/20:ℝ)≤1) hp.le
  rw [Real.one_rpow] at h
  unfold gapC K
  norm_num at *; linarith
lemma renorm_mid_gap (hp : 1<p.toReal) (hp2 : p.toReal<2) (D : MaxData) (g : Gaps p.toReal) (i j : ℕ) :
    Real.sqrt (1+gapC p*(g.ell j)^p.toReal) ≤ renorm p D g (hdvec g (g.mid j) i) := by
  have hp0 : 0<p.toReal := by linarith
  have hM := M_mid_gap p hp g i j
  have hm := Real.rpow_le_rpow_of_exponent_le (M_hdvec_ge p hp0 g (g.mid j) i) hp2.le
  rw [Real.rpow_two] at hm
  have hmid : g.mid j≤1/100 := by unfold Gaps.mid; linarith [g.t_small j,g.t_small (j+1)]
  have hs := renorm_sq p D g (hdvec g (g.mid j) i)
  rw [hdvec_raw_sq p hp0 D g (g.mid_pos j).le hmid i] at hs
  have hM' := (hM.trans hm)
  have he : (g.ell j/20)^p.toReal=(1/20:ℝ)^p.toReal*(g.ell j)^p.toReal := by
    rw [show g.ell j/20=(1/20:ℝ)*g.ell j by ring,Real.mul_rpow (by norm_num) (g.ell_pos j).le]
  rw [he] at hM'
  apply (Real.sqrt_le_iff).2
  refine ⟨renorm_nonneg p hp0 D g _,?_⟩
  rw [hs]
  apply (le_div_iff₀ K_pos).2
  unfold gapC K
  norm_num
  nlinarith [sq_nonneg (g.mid j-g.t i)]

/-- True distance functional for a norm given as a function. -/
def distFn (N : H→ℝ) (C : Set H) (x : H) : ℝ :=
  sInf ((fun c=>N (x-c)) '' C)
lemma distFn_le {N : H→ℝ} {C : Set H} (hn : ∀ x, 0≤N x) {c : H} (hc : c∈C) (x : H) :
    distFn N C x≤N (x-c) := by
  apply csInf_le
  · exact ⟨0,by rintro _ ⟨z,hz,rfl⟩; exact hn _⟩
  · exact ⟨c,hc,rfl⟩
lemma le_distFn {N : H→ℝ} {C : Set H} (hne : C.Nonempty) (x : H) {r : ℝ}
    (h : ∀ c∈C, r≤N (x-c)) : r≤distFn N C x := by
  apply le_csInf (hne.image _) _
  rintro _ ⟨c,hc,rfl⟩
  exact h c hc
lemma hdist_centers (hp : 0<p.toReal) (D : MaxData) (g : Gaps p.toReal) (i : ℕ) :
    distFn (renorm p D g) (hC g) (g.t i•e 0)=1 := by
  apply le_antisymm
  · have hh := distFn_le (renorm_nonneg p hp D g) (mem_range_self i : hpoint g i∈hC g) (g.t i•e 0)
    exact hh.trans (renorm_hdvec_center p hp D g i).le
  · apply le_distFn (hC_nonempty g)
    rintro _ ⟨j,rfl⟩
    exact renorm_hdvec_ge_one p hp D g (g.t_pos i).le (g.t_small i).le j
lemma hdist_mid (hp : 1<p.toReal) (hp2 : p.toReal<2) (D : MaxData) (g : Gaps p.toReal) (j : ℕ) :
    Real.sqrt (1+gapC p*(g.ell j)^p.toReal) ≤ distFn (renorm p D g) (hC g) (g.mid j•e 0) := by
  apply le_distFn (hC_nonempty g)
  rintro _ ⟨i,rfl⟩
  exact renorm_mid_gap p hp hp2 D g i j

theorem hilbert_no_dc (hp : 1<p.toReal) (hp2 : p.toReal<2) (D : MaxData) (g : Gaps p.toReal)
    {α : ℝ} (ha : 0<α) :
    ¬LocalDC (fun x : H => (distFn (renorm p D g) (hC g) x)^α) 0 := by
  intro hd
  have hp0 : 0<p.toReal := by linarith
  have hd' := line_restrict (e_norm 0) hd
  let F : ℝ→ℝ := fun t => (distFn (renorm p D g) (hC g) (t•e 0))^α
  have hv n : F (g.t n)=1 := by simp [F,hdist_centers p hp0 D g n]
  obtain ⟨c,hc,hc'⟩ := pow_linear_lower (show 0<α/2 by positivity)
  have hmid n : 1+(c*gapC p)*(g.ell n)^p.toReal≤F (g.mid n) := by
    have hg : 0<g.ell n := g.ell_pos n
    have hs : (g.ell n)^p.toReal≤1 := by
      have hh := Real.rpow_le_rpow hg.le (by linarith [ell_small g n] : g.ell n≤1) hp0.le
      simpa using hh
    have hx : gapC p*(g.ell n)^p.toReal≤1 :=
      (mul_le_mul_of_nonneg_right (gapC_le_one p hp0) (Real.rpow_nonneg hg.le _)).trans (by simpa using hs)
    have he := hc' _ (by positivity [gapC_pos p]) hx
    have hh := Real.rpow_le_rpow (Real.sqrt_nonneg _) (hdist_mid p hp hp2 D g n) ha.le
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul (by positivity [gapC_pos p]),show (1/2:ℝ)*α=α/2 by ring] at hh
    rw [←mul_assoc] at he
    exact he.trans hh
  exact gap_obstruction g F hv (mul_pos hc (gapC_pos p)) hmid hd'

end
end BG
