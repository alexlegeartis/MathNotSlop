import Nodes
open Filter Set
open scoped Topology
noncomputable section
namespace QB

theorem bounded_choice {P : ℕ → ℕ → Prop} (N : ℕ) (h : ∀ i≤N, ∃ m, ∀ j≥m, P i j) :
    ∃ m, ∀ i≤N, ∀ j≥m, P i j := by
  induction N with
  | zero =>
    obtain ⟨m,hm⟩ := h 0 (by omega)
    refine ⟨m,fun i hi j hj => ?_⟩
    have he : i=0 := by omega
    subst i
    exact hm j hj
  | succ N ih =>
    obtain ⟨m,hm⟩ := ih (fun i hi => h i (by omega))
    obtain ⟨m',hm'⟩ := h (N+1) (by omega)
    refine ⟨max m m',fun i hi j hj => ?_⟩
    by_cases hI : i≤N
    · exact hm i hI j (le_trans (le_max_left ..) hj)
    · have : i=N+1 := by omega
      subst i; exact hm' j (le_trans (le_max_right ..) hj)

theorem invPow_eventually_lt {q : ℝ} (hq : 1<q) {ε : ℝ} (hε : 0<ε) :
    ∃ N, ∀ n≥N, invPow q n < ε :=
  eventually_atTop.1 ((invPow_tendsto hq).eventually_lt_const hε)

theorem node_zero_limit {q : ℝ} (hq : 1<q) (k : ℕ) : Tendsto (fun n => node q n k) atTop (𝓝 0) := by
  have h : Tendsto (fun n => (q^k-1)*invPow q n/(1-invPow q n)) atTop (𝓝 ((q^k-1)*0/(1-0))) :=
    (tendsto_const_nhds.mul (invPow_tendsto hq)).div (tendsto_const_nhds.sub (invPow_tendsto hq)) (by norm_num)
  simp only [mul_zero,sub_zero,zero_div] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have hq0 : q ≠ 0 := by linarith
  have hpn := ne_of_gt (hp q hq n (by omega))
  have hpow : q^n ≠ 0 := pow_ne_zero _ hq0
  have hden := ne_of_gt (sub_pos.mpr (invPow_lt_one hq (show 0<n by omega)))
  unfold node invPow at *
  simp only [inv_pow] at *
  field_simp [hpn,hpow,hden]

def gap (q : ℝ) (k e : ℕ) : ℝ := q^k * invPow q e - (q^k-1)

theorem boundedFirst {q : ℝ} (hq : 1<q) : ∃ K, ∀ k d e : ℕ, 0<k → 0<d → 0<e →
    node q (k+d) k ≤ invPow q (d+e) → k≤K := by
  have hqinv : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq
  obtain ⟨N,hN⟩ := invPow_eventually_lt hq (sub_pos.mpr hqinv)
  refine ⟨N,fun k d e hk hd he h => ?_⟩
  have hm := (node_bounds hq hk hd).1
  have hde : invPow q (d+e) ≤ invPow q (d+1) := (invPow_strictAnti hq).antitone (by omega)
  have H := lt_of_lt_of_le (lt_of_lt_of_le hm h) hde
  have hh : invPow q (d+1) = invPow q d * q⁻¹ := by simp [invPow,pow_add]
  rw [hh] at H
  have H' := lt_of_mul_lt_mul_left H (le_of_lt (invPow_pos hq d))
  by_contra! hK
  have := hN k (by omega)
  linarith

theorem boundedE {q : ℝ} (hq : 1<q) (K : ℕ) : ∃ E, ∀ k≤K, 0<k → ∀ e, 0<gap q k e → e≤E := by
  have H : ∀ k≤K, ∃ N, ∀ e≥N, 0<k → gap q k e≤0 := by
    intro k hk
    by_cases h0 : k=0
    · exact ⟨0,fun e he h => by omega⟩
    obtain ⟨N,hN⟩ := invPow_eventually_lt hq (div_pos (hp q hq k (by omega)) (by positivity : 0<q^k))
    refine ⟨N,fun e he h => ?_⟩
    have he' := (lt_div_iff₀ (by positivity : 0<q^k)).1 (hN e he)
    unfold gap; linarith
  obtain ⟨N,hN⟩ := bounded_choice K H
  refine ⟨N,fun k hk hk0 e h => ?_⟩
  by_contra! h'; exact (not_lt_of_ge (hN k hk e (by omega) hk0)) h

theorem boundedH_single {q : ℝ} (hq : 1<q) (k : ℕ) {D : ℝ} (hD : 0<D) :
    ∃ H, ∀ n h : ℕ, k<n → D=node q n k+(1-node q n k)*invPow q h → h≤H := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((node_zero_limit hq k).eventually_lt_const (show 0<D/2 by linarith))
  obtain ⟨H,hH⟩ := invPow_eventually_lt hq (show 0<D/2 by linarith)
  have hf : ∀ n≤N, ∃ J, ∀ h≥J, k<n → D≠node q n k+(1-node q n k)*invPow q h := by
    intro n hn
    by_cases hk : k<n
    · by_cases hle : D≤node q n k
      · exact ⟨0,fun h hh hk' heq => by nlinarith [mul_pos (sub_pos.mpr (node_lt_one hq hk')) (invPow_pos hq h)]⟩
      · obtain ⟨J,hJ⟩ := invPow_eventually_lt hq (show 0<D-node q n k by linarith)
        refine ⟨J,fun h hh hk' heq => ?_⟩
        have h1 := hJ h hh
        have h2 := node_nonneg hq n k
        have h3 := invPow_pos hq h
        nlinarith [mul_nonneg h2 h3.le]
    · exact ⟨0,fun h hh hk' => False.elim (hk hk')⟩
  obtain ⟨J,hJ⟩ := bounded_choice N hf
  refine ⟨max H J,fun n h hkn heq => ?_⟩
  by_contra! hbad
  by_cases hn : N≤n
  · have H1 := hN n hn
    have H2 := hH h (by omega)
    have H3 := node_nonneg hq n k
    nlinarith [mul_nonneg H3 (le_of_lt (invPow_pos hq h))]
  · exact hJ n (by omega) h (by omega) hkn heq

theorem boundedH {q : ℝ} (hq : 1<q) (K E : ℕ) : ∃ H, ∀ k≤K, ∀ e≤E, 0<gap q k e →
    ∀ n h : ℕ, k<n → gap q k e=node q n k+(1-node q n k)*invPow q h → h≤H := by
  have H : ∀ k≤K, ∃ H, ∀ h≥H, ∀ e≤E, 0<gap q k e → ∀ n, k<n →
      gap q k e≠node q n k+(1-node q n k)*invPow q h := by
    intro k hk
    have aux : ∀ e≤E, ∃ J, ∀ h≥J, 0<gap q k e → ∀ n, k<n →
        gap q k e≠node q n k+(1-node q n k)*invPow q h := by
      intro e he
      by_cases hd : 0<gap q k e
      · obtain ⟨J,hJ⟩ := boundedH_single hq k hd
        exact ⟨J+1,fun h hh hd' n hn heq => by have := hJ n h hn heq; omega⟩
      · exact ⟨0,fun h hh hd' => False.elim (hd hd')⟩
    obtain ⟨J,hJ⟩ := bounded_choice E aux
    exact ⟨J,fun h hh e he => hJ e he h hh⟩
  obtain ⟨H,hH⟩ := bounded_choice K H
  exact ⟨H,fun k hk e he hd n h hn heq => by by_contra! hbad; exact hH k hk h (by omega) e he hd n hn heq⟩

theorem boundedOverlap {q : ℝ} (hq : 1<q) (K E : ℕ) : ∃ L, ∀ k≤K, ∀ e≤E, 0<gap q k e →
    ∀ l, gap q k e=invPow q l → l≤L := by
  have H : ∀ k≤K, ∃ H, ∀ l≥H, ∀ e≤E, 0<gap q k e → gap q k e ≠ invPow q l := by
    intro k hk
    have aux : ∀ e≤E, ∃ J, ∀ l≥J, 0<gap q k e → gap q k e ≠ invPow q l := by
      intro e he
      by_cases hd : 0<gap q k e
      · obtain ⟨J,hJ⟩ := invPow_eventually_lt hq hd
        exact ⟨J,fun l hl hd' => ne_of_gt (hJ l hl)⟩
      · exact ⟨0,fun l hl hd' => False.elim (hd hd')⟩
    obtain ⟨J,hJ⟩ := bounded_choice E aux
    exact ⟨J,fun l hl e he => hJ e he l hl⟩
  obtain ⟨L,hL⟩ := bounded_choice K H
  exact ⟨L,fun k hk e he hd l heq => by by_contra! hbad; exact hL k hk l (by omega) e he hd heq⟩

-- Index comparison and gap algebra for an actual collision.
theorem collision_data {q : ℝ} (hq : 1<q) {n m k l : ℕ}
    (hn : 0<k) (hk : k<n) (hl0 : 0<l) (hl : l<m) (hnm : n<m)
    (heq : node q n k = node q m l) :
    ∃ d e h : ℕ, 0<d ∧ 0<e ∧ 0<h ∧ n=k+d ∧ m=n+h ∧ l+e=k+h ∧
      node q n k < invPow q (d+e) ∧
      gap q k e = node q n k+(1-node q n k)*invPow q h := by
  have hkl : k<l := by
    by_contra! HH
    have h1 := node_fixed_k_anti hq hn (show 0<n by omega) hnm
    have h2 : node q m l ≤ node q m k := (div_le_div_iff_of_pos_right (hp q hq m (by omega))).2
      (sub_le_sub_right (pow_le_pow_right₀ (le_of_lt hq) HH) _)
    linarith
  let d := n-k
  let d' := m-l
  have hnd : n=k+d := by omega
  have hmd : m=l+d' := by omega
  have hd : 0<d := by omega
  have hd' : 0<d' := by omega
  have hdd : d<d' := by
    by_contra! HH
    have H := node_fixed_d_mono hq hd hkl
    have H2 : node q (l+d) l ≤ node q (l+d') l := by
      by_cases hE : d=d'
      · rw [hE]
      · exact (node_fixed_k_anti hq hl0 (by omega) (by omega)).le
    rw [←hnd] at H
    rw [←hmd] at H2
    linarith
  let e := d'-d
  let h := m-n
  have hE : d'=d+e := by omega
  have hle : l+e=k+h := by omega
  have hnm' : m=n+h := by omega
  have hb : node q n k < invPow q (d+e) := by
    have H := (node_bounds hq hl0 hd').2
    rw [←hmd,hE,←heq] at H
    exact H
  refine ⟨d,e,h,hd,by omega,by omega,hnd,hnm',hle,hb,?_⟩
  have hq0 : q ≠ 0 := by linarith
  have hpN := ne_of_gt (hp q hq n (by omega))
  have hpM := ne_of_gt (hp q hq m (by omega))
  have hpow : q^k*q^h=q^l*q^e := by rw [←pow_add,←pow_add,hle]
  have hx : node q n k*(q^n-1)=q^k-1 := div_mul_cancel₀ _ hpN
  have hy : node q n k*(q^m-1)=q^l-1 := by rw [heq]; exact div_mul_cancel₀ _ hpM
  rw [hnm',pow_add] at hy
  have hqe : q^k*invPow q e=q^l*invPow q h := by
    unfold invPow; simp only [inv_pow]
    field_simp [pow_ne_zero _ hq0]
    nlinarith
  unfold gap
  rw [hqe]
  unfold invPow; simp only [inv_pow]
  field_simp [pow_ne_zero _ hq0]
  nlinarith [congrArg (fun x : ℝ => x*q^h) hx]

end QB
