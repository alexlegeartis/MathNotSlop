import Collision
open Filter Set
open scoped Topology
noncomputable section
namespace QB

theorem overlap_data {q : ℝ} (hq : 1<q) {n k l : ℕ} (hk0 : 0<k) (hk : k<n)
    (heq : node q n k = invPow q l) :
    ∃ d e : ℕ, 0<d ∧ 0<e ∧ n=k+d ∧ l=d+e ∧
      gap q k e = invPow q l := by
  let d := n-k
  have hd : 0<d := by omega
  have hnd : n=k+d := by omega
  have H := (node_bounds hq hk0 hd).2
  rw [←hnd,heq] at H
  have hdl : d<l := by
    by_contra! h
    exact (not_lt_of_ge ((invPow_strictAnti hq).antitone h)) H
  let e := l-d
  have hle : l=d+e := by omega
  refine ⟨d,e,hd,by omega,hnd,hle,?_⟩
  have hq0 : q ≠ 0 := by linarith
  have hx : node q n k*(q^n-1)=q^k-1 := div_mul_cancel₀ _ (ne_of_gt (hp q hq n (by omega)))
  have hh : q^n*invPow q l=q^k*invPow q e := by
    rw [hnd,hle]; unfold invPow; simp only [pow_add,inv_pow]
    field_simp [pow_ne_zero _ hq0]
  rw [heq] at hx
  unfold gap
  nlinarith

-- A common bound for both indices of each repeated interior sample, and
-- for the level of any interior sample that lies in the limiting grid.
theorem collision_bound {q : ℝ} (hq : 1<q) : ∃ M : ℕ,
    (∀ n m k l : ℕ, 0<k → k<n → 0<l → l<m → n<m →
       node q n k=node q m l → k≤M ∧ l≤M) ∧
    (∀ n k l : ℕ, 0<k → k<n → node q n k=invPow q l → n≤M ∧ l≤M) := by
  obtain ⟨K,hK⟩ := boundedFirst hq
  obtain ⟨E,hE⟩ := boundedE hq K
  obtain ⟨H,hH⟩ := boundedH hq K E
  obtain ⟨L,hL⟩ := boundedOverlap hq K E
  refine ⟨K+H+L,?_,?_⟩
  · intro n m k l hk0 hk hl0 hl hnm heq
    obtain ⟨d,e,h,hd,he,hh,hnd,hm',hle,hb,hg⟩ := collision_data hq hk0 hk hl0 hl hnm heq
    have hb' : k≤K := hK k d e hk0 hd he (by rw [←hnd]; exact hb.le)
    have hp : 0<gap q k e := by
      rw [hg]
      have hp1 := node_pos hq (show 0<n by omega) hk0
      exact add_pos_of_pos_of_nonneg hp1 (mul_nonneg (sub_nonneg.mpr (node_le_one hq hk.le)) (invPow_pos hq h).le)
    have he' := hE k hb' hk0 e hp
    have hh' := hH k hb' e he' hp n h hk hg
    omega
  · intro n k l hk0 hk heq
    obtain ⟨d,e,hd,he,hnd,hle,hg⟩ := overlap_data hq hk0 hk heq
    have hb' : k≤K := hK k d e hk0 hd he (by rw [←hnd,←hle,heq])
    have hp : 0<gap q k e := hg ▸ invPow_pos hq l
    have he' := hE k hb' hk0 e hp
    have hl := hL k hb' e he' hp l hg
    omega

end QB
