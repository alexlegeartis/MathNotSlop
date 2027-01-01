import Kernel
open Filter Set
open scoped Topology
noncomputable section
namespace HJ
def Band (h : ℕ → ℝ → ℝ) (c β : ℝ) : Prop :=
  ∃ K : ℕ, ∀ k≥K, ∀ t, 0≤t → t≤c*(k:ℝ) → h k t≤β

def EarlyZero (h : ℕ → ℝ → ℝ) (c : ℝ) : Prop :=
  ∀ ε>0, Band h c ε

def EarlySuper (h : ℕ → ℝ → ℝ) (c : ℝ) : Prop :=
  ∀ B>0, ∃ K : ℕ, ∀ k≥K, ∀ t, 0≤t → t≤c*(k:ℝ) → h k t≤Real.exp (-(B*(k:ℝ)))

lemma pow_small {a δ : ℝ} (ha : 0≤a) (ha1 : a<1) (hδ : 0<δ) :
    ∃ J : ℕ, ∀ j≥J, a^j≤δ := by
  have H := (tendsto_pow_atTop_nhds_zero_of_lt_one ha ha1).eventually (Iio_mem_nhds hδ)
  obtain ⟨J,hJ⟩ := eventually_atTop.mp H
  exact ⟨J, fun j hj => le_of_lt (hJ j hj)⟩

lemma exp_cut (m : ℕ) {γ : ℝ} (hγ : 0<γ) :
    ∃ T : ℝ, 0≤T ∧ ∀ u≥T, (m:ℝ)*Real.exp (-u)≤γ := by
  have H := (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (m:ℝ))
  rw [mul_zero] at H
  obtain ⟨T,hT⟩ := eventually_atTop.mp (H.eventually (Iio_mem_nhds hγ))
  exact ⟨max 0 T, le_max_left .., fun u hu => le_of_lt (hT u ((le_max_right ..).trans hu))⟩

lemma Nat_div_partition {d k : ℕ} (hd : 2≤d) :
    k/d≤k ∧ d*(k/d)≤k ∧ k/ d≤k-k/d ∧ k<d*(k/d+1) := by
  have H := Nat.div_mul_le_self k d
  rw [mul_comm] at H
  have Hd : k/d ≤ k := Nat.div_le_self _ _
  have H2 : 2*(k/d)≤k := le_trans (Nat.mul_le_mul_right (k/d) hd) H
  have H3 : k%d<d := Nat.mod_lt _ (by omega)
  have H4 := Nat.mod_add_div k d
  refine ⟨Hd,H, by omega, ?_⟩
  rw [Nat.mul_add, Nat.mul_one]
  omega

lemma choose_stride {c c' : ℝ} (hc : 0<c) (hcc : c<c') :
    ∃ d : ℕ, 2≤d ∧ ∀ k : ℕ, c*(k:ℝ)≤c'*((k-k/d:ℕ):ℝ) := by
  obtain ⟨d,hd⟩ := exists_nat_gt (max 2 (c'/(c'-c)))
  have hd2 : 2≤d := by
    have H : (2:ℝ)<d := (le_max_left ..).trans_lt hd
    exact_mod_cast H.le
  have hd' : c' < (d:ℝ)*(c'-c) := by
    have H := (le_max_right (2:ℝ) (c'/(c'-c))).trans_lt hd
    have H' := (div_lt_iff₀ (sub_pos.mpr hcc)).mp H
    simpa [mul_comm] using H'
  refine ⟨d,hd2,fun k => ?_⟩
  obtain ⟨H1,H2,_,_⟩ := Nat_div_partition (k:=k) hd2
  have h2 : (d:ℝ)*(k/d:ℕ)≤k := by exact_mod_cast H2
  have h3 := mul_le_mul_of_nonneg_right hd'.le (show 0≤((k/d:ℕ):ℝ) by positivity)
  have h4 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hcc.le)
  rw [Nat.cast_sub H1]
  nlinarith only [h3,h4]

lemma large_parts {d : ℕ} (hd : 2≤d) (J : ℕ) :
    ∀ k≥d*J, J≤k/d ∧ J≤k-k/d := by
  intro k hk
  have h1 : J≤k/d := (Nat.le_div_iff_mul_le (by omega : 0<d)).2 (by simpa [mul_comm] using hk)
  exact ⟨h1,h1.trans (Nat_div_partition (k:=k) hd).2.2.1⟩

lemma Recurrence.iterate_bound {m f h} (R : Recurrence m f h)
    {j0 r : ℕ} {S T b a E : ℝ}
    (hb : 0≤b) (ha : 0≤a) (ha1 : a≤1) (hE : 0≤E)
    (hband : ∀ i≤r, ∀ t, 0≤t → t≤S → h (j0+i) t≤b)
    (hcut : ∀ u≥T, b+(m:ℝ)*Real.exp (-u)≤a)
    (hsmall : ∀ i<r, ∀ u, 0≤u → u<T → bracket m (h (j0+i) u) (Real.exp (-u))≤E) :
    ∀ i≤r, ∀ t, 0≤t → t≤S → h (j0+i) t≤max (a^i) E := by
  intro i
  induction i with
  | zero =>
    intro hi t ht htS
    simpa using (R.le_one j0 ht).trans (le_max_left (1:ℝ) E)
  | succ i ih =>
    intro hi t ht htS
    rw [show j0+(i+1)=j0+i+1 by omega, R.step (j0+i) t ht]
    apply conv_le R.density (R.kernel_meas (j0+i)) (by positivity)
    intro u hu hut
    have hi' : i≤r := by omega
    refine ⟨bracket_nonneg _ (R.nonneg _ _ hu) (by positivity), ?_⟩
    by_cases hT : u<T
    · exact (hsmall i (by omega) u hu hT).trans (le_max_right ..)
    · have hB := hband i hi' u hu (hut.trans htS)
      have hd : h (j0+i) u+(m:ℝ)*Real.exp (-u)≤a := by linarith [hcut u (le_of_not_gt hT)]
      have H := bracket_contraction R.hm (R.nonneg _ _ hu) (le_of_lt (Real.exp_pos _))
        (R.sum_le_one _ _ hu) hd
      apply H.trans
      have hI := ih hi' u hu (hut.trans htS)
      apply (mul_le_mul_of_nonneg_left hI ha).trans
      by_cases hmax : a^i≤E
      · rw [max_eq_right hmax]
        exact (by nlinarith [mul_le_mul_of_nonneg_right ha1 hE] : a*E≤E).trans (le_max_right ..)
      · rw [max_eq_left (le_of_not_ge hmax), pow_succ]
        exact (le_of_eq (mul_comm a (a^i))).trans (le_max_left ..)

lemma Recurrence.iterate_small {m f h} (R : Recurrence m f h)
    {j0 r : ℕ} {S T b a p : ℝ}
    (hb : 0≤b) (ha : 0≤a) (ha1 : a≤1)
    (hp : 0<p) (hp1 : p≤1)
    (hband : ∀ i≤r, ∀ t, 0≤t → t≤S → h (j0+i) t≤b)
    (hcut : ∀ u≥T, b+(m:ℝ)*Real.exp (-u)≤a) :
    ∀ t, 0≤t → t≤S →
      h (j0+r) t≤max (a^r) ((m:ℝ)*Real.exp (((m:ℝ)/p)*T)*p^j0) := by
  have hmpos : 0<(m:ℝ) := by exact_mod_cast (show 0<m by have := R.hm; omega)
  let lam := (m:ℝ)/p
  have hlam : 0<lam := div_pos hmpos hp
  have hratio : (m:ℝ)/lam=p := by dsimp [lam]; field_simp
  have H := R.small_exp hlam
  rw [hratio] at H
  apply R.iterate_bound (r:=r) hb ha ha1 (by positivity) hband hcut ?_ r le_rfl
  intro i hi u hu hut
  apply (bracket_linear _ (R.nonneg _ _ hu) (le_of_lt (Real.exp_pos _))
    (R.sum_le_one _ _ hu)).trans
  have H1 := H (j0+i) u hu
  apply (mul_le_mul_of_nonneg_left H1 hmpos.le).trans
  have hpw := pow_le_pow_of_le_one hp.le hp1 (show j0≤j0+i by omega)
  have hex := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hut.le hlam.le)
  have hM := mul_le_mul hpw hex (le_of_lt (Real.exp_pos _)) (by positivity : 0≤p^j0)
  dsimp [lam] at hM ⊢
  nlinarith only [mul_le_mul_of_nonneg_left hM hmpos.le]
end HJ
