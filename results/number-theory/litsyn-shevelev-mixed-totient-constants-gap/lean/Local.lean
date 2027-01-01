import Base

noncomputable section
open scoped BigOperators Topology
open Filter Finset

namespace LS

def r (p : ℝ) (k : ℕ) : ℝ := (p^k - 1) / (p^(k+1) - 1)

def q (p : ℝ) (k j : ℕ) : ℝ := p^((k+1)^j)

def loss (p : ℝ) (k j : ℕ) : ℝ := (r (q p k j) k)^2

def localF (p : ℝ) (k : ℕ) : ℝ := ∏' j : ℕ, (1-loss p k j)

def low (p : ℝ) : ℝ := 1-1/p^2

def L (p : ℝ) : ℝ := (1-1/(p+1)^2)*(1-1/(p^4-1))

def U (p : ℝ) : ℝ := 1 - ((p+1)/(p^2+p+1))^2

theorem pow_base_gt_one {p : ℝ} (hp : 1 < p) {n : ℕ} (hn : 0 < n) :
    1 < p^n := by
  exact one_lt_pow₀ hp (Nat.ne_of_gt hn)

theorem q_ge_p {p : ℝ} (hp : 2 ≤ p) {k : ℕ} (hk : 0 < k) (j : ℕ) :
    p ≤ q p k j := by
  unfold q
  calc
    p = p^1 := by simp
    _ ≤ p^((k+1)^j) := pow_le_pow_right₀ (by linarith) (Nat.one_le_pow j (k+1) (by omega))

theorem r_nonneg {p : ℝ} (hp : 2 ≤ p) {k : ℕ} (hk : 0 < k) : 0 ≤ r p k := by
  unfold r
  exact div_nonneg (by linarith [pow_base_gt_one (by linarith : 1 < p) hk])
    (by linarith [pow_base_gt_one (by linarith : 1 < p) (by omega : 0 < k+1)])

theorem r_le_inv {p : ℝ} (hp : 2 ≤ p) {k : ℕ} (hk : 0 < k) : r p k ≤ 1/p := by
  have hp0 : 0 < p := by linarith
  have hd : 0 < p^(k+1)-1 := by
    linarith [pow_base_gt_one (by linarith : 1 < p) (by omega : 0 < k+1)]
  unfold r
  rw [div_le_div_iff₀ hd hp0, pow_succ]
  nlinarith

theorem r_one {p : ℝ} (hp : 2 ≤ p) : r p 1 = 1/(p+1) := by
  have h1 : p^2 - 1 ≠ 0 := by nlinarith
  have h2 : p+1 ≠ 0 := by linarith
  unfold r
  norm_num [pow_one]
  field_simp
  <;> ring

theorem r_ge_second {p : ℝ} (hp : 2 ≤ p) {k : ℕ} (hk : 2 ≤ k) :
    (p+1)/(p^2+p+1) ≤ r p k := by
  have hden : 0 < p^(k+1)-1 := by
    linarith [pow_base_gt_one (by linarith : 1 < p) (by omega : 0 < k+1)]
  have hpol : 0 < p^2+p+1 := by positivity
  have hpow : p^2 ≤ p^k := pow_le_pow_right₀ (by linarith) hk
  unfold r
  rw [div_le_div_iff₀ hpol hden, pow_succ]
  nlinarith

theorem loss_nonneg (p : ℝ) (k j : ℕ) : 0 ≤ loss p k j := sq_nonneg _

theorem loss_le_inv_sq {p : ℝ} (hp : 2 ≤ p) {k : ℕ} (hk : 0 < k) (j : ℕ) :
    loss p k j ≤ 1/(q p k j)^2 := by
  have hq : 2 ≤ q p k j := hp.trans (q_ge_p hp hk j)
  have hr0 := r_nonneg hq hk
  have hr := r_le_inv hq hk
  have hs : (r (q p k j) k)^2 ≤ (1/q p k j)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hr) (add_nonneg hr0 (by positivity : 0 ≤ 1/q p k j))]
  simpa only [loss, div_pow, one_pow] using hs

theorem loss_le_one {p : ℝ} (hp : 2 ≤ p) {k : ℕ} (hk : 0 < k) (j : ℕ) :
    loss p k j ≤ 1 := by
  have hq : 2 ≤ q p k j := hp.trans (q_ge_p hp hk j)
  have hq' : 0 < (q p k j)^2 := by positivity
  exact (loss_le_inv_sq hp hk j).trans (by
    rw [div_le_iff₀ hq']; nlinarith)

theorem local_multipliable {p : ℝ} (hp : 2 ≤ p) {k : ℕ} (hk : 0 < k) :
    Multipliable (fun j : ℕ => 1-loss p k j) :=
  bounded_multipliable _ (fun j => sub_nonneg.mpr (loss_le_one hp hk j))
    (fun j => by linarith [loss_nonneg p k j])

theorem local_nonneg_le_one {p : ℝ} (hp : 2 ≤ p) {k : ℕ} (hk : 0 < k) :
    0 ≤ localF p k ∧ localF p k ≤ 1 :=
  tprod_nonneg_le_one (fun j => sub_nonneg.mpr (loss_le_one hp hk j))
    (fun j => by linarith [loss_nonneg p k j])

theorem exponent_bound {b : ℕ} (hb : 2 ≤ b) (j : ℕ) :
    b*(j+1) ≤ b^(j+1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ]
    calc
      b*(j+1+1) ≤ (b*(j+1))*b := by
        have h : j+1+1 ≤ (j+1)*b := by
          calc
            j+1+1 ≤ (j+1)*2 := by omega
            _ ≤ (j+1)*b := Nat.mul_le_mul_left _ hb
        simpa [Nat.mul_assoc] using Nat.mul_le_mul_left b h
      _ ≤ b^(j+1)*b := Nat.mul_le_mul_right _ ih

theorem tail_loss_bound {p : ℝ} (hp : 2 ≤ p) {k : ℕ} (hk : 0 < k) (j : ℕ) :
    loss p k (j+1) ≤ (1/(p^(k+1))^2)^(j+1) := by
  have hq : 2 ≤ q p k (j+1) := hp.trans (q_ge_p hp hk (j+1))
  have hpow : (p^(k+1))^(j+1) ≤ q p k (j+1) := by
    unfold q
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by linarith)
      (exponent_bound (by omega : 2 ≤ k+1) j)
  calc
    loss p k (j+1) ≤ 1/(q p k (j+1))^2 := loss_le_inv_sq hp hk _
    _ ≤ 1/((p^(k+1))^(j+1))^2 := by
      apply div_le_div_of_nonneg_left (by norm_num)
      · positivity
      · nlinarith [mul_nonneg (sub_nonneg.mpr hpow)
          (add_nonneg (show 0 ≤ q p k (j+1) by linarith) (by positivity : 0 ≤ (p^(k+1))^(j+1)))]
    _ = (1/(p^(k+1))^2)^(j+1) := by
      simp only [div_pow, one_pow, ← pow_mul]
      rw [show (k+1)*(j+1)*2 = (k+1)*2*(j+1) by ac_rfl]

theorem geometric_bound (a : ℝ) (ha : 1 < a) (s : Finset ℕ) :
    ∑ j ∈ s, (1/a)^(j+1) ≤ 1/(a-1) := by
  have ha0 : 0 < a := by linarith
  have hr0 : 0 ≤ 1/a := by positivity
  have hr1 : 1/a < 1 := by rwa [div_lt_iff₀ ha0, one_mul]
  have hs : Summable (fun j : ℕ => (1/a)^j) := summable_geometric_of_lt_one hr0 hr1
  have hs' : Summable (fun j : ℕ => (1/a)^(j+1)) := by
    simpa only [pow_succ] using hs.mul_right (1/a)
  have he : (∑' j : ℕ, (1/a)^(j+1)) = 1/(a-1) := by
    simp only [pow_succ, tsum_mul_right, tsum_geometric_of_lt_one hr0 hr1]
    have hne : a ≠ 0 := ne_of_gt ha0
    have hne' : a-1 ≠ 0 := by linarith
    have hne'' : 1-1/a ≠ 0 := by linarith
    field_simp
    <;> ring
  rw [← he]
  exact hs'.sum_le_tsum s (fun j _ => by positivity)

theorem tail_lower {p : ℝ} (hp : 2 ≤ p) {k : ℕ} (hk : 0 < k) :
    1-1/((p^(k+1))^2-1) ≤ ∏' j : ℕ, (1-loss p k (j+1)) := by
  apply one_sub_sum_bound_le_tprod
  · intro j; exact loss_nonneg _ _ _
  · intro j; exact loss_le_one hp hk _
  · intro s
    have ha : 1 < (p^(k+1))^2 := by
      have hh := pow_base_gt_one (by linarith : 1 < p) (by omega : 0 < k+1)
      nlinarith
    exact (Finset.sum_le_sum (fun j _ => tail_loss_bound hp hk j)).trans
      (geometric_bound ((p^(k+1))^2) ha s)

theorem local_split {p : ℝ} (hp : 2 ≤ p) {k : ℕ} (hk : 0 < k) :
    localF p k = (1-r p k ^ 2) * (∏' j : ℕ, (1-loss p k (j+1))) := by
  have htail := bounded_multipliable (fun j : ℕ => 1-loss p k (j+1))
    (fun j => sub_nonneg.mpr (loss_le_one hp hk _))
    (fun j => by linarith [loss_nonneg p k (j+1)])
  have h : HasProd (fun j : ℕ => 1-loss p k j)
      ((1-loss p k 0)*(∏' j : ℕ, (1-loss p k (j+1)))) :=
    HasProd.zero_mul htail.hasProd
  rw [localF, h.tprod_eq]
  have hzero : loss p k 0 = r p k ^ 2 := by simp [loss, q]
  rw [hzero]

theorem local_upper_first {p : ℝ} (hp : 2 ≤ p) {k : ℕ} (hk : 0 < k) :
    localF p k ≤ 1-r p k ^ 2 := by
  simpa [localF, loss, q] using tprod_le_finite ({0} : Finset ℕ)
    (f := fun j => 1-loss p k j)
    (fun j => sub_nonneg.mpr (loss_le_one hp hk j))
    (fun j => by linarith [loss_nonneg p k j])

theorem local_lower_first_tail {p : ℝ} (hp : 2 ≤ p) {k : ℕ} (hk : 0 < k) :
    (1-r p k ^ 2)*(1-1/((p^(k+1))^2-1)) ≤ localF p k := by
  rw [local_split hp hk]
  apply mul_le_mul_of_nonneg_left (tail_lower hp hk)
  have h0 := loss_le_one hp hk 0
  simpa [loss, q, sub_nonneg] using h0

theorem lower_slack {p : ℝ} (hp : 2 ≤ p) {k : ℕ} (hk : 0 < k) :
    r p k ^ 2 + 1/((p^(k+1))^2-1) ≤ 1/p^2 := by
  let z := p^(k+1)
  have hz : p ≤ z := by
    change p ≤ p^(k+1)
    simpa using (pow_le_pow_right₀ (by linarith : 1 ≤ p) (by omega : 1 ≤ k+1))
  have hp0 : 0 < p := by linarith
  have hz1 : 0 < z-1 := by linarith
  have hz2 : 0 < z^2-1 := by nlinarith
  have hr := r_le_inv hp hk
  have hr0 := r_nonneg hp hk
  have hdiff : 1/p - r p k = (p-1)/(p*(z-1)) := by
    have hz' : z-1 ≠ 0 := ne_of_gt hz1
    unfold r
    change 1/p-(p^k-1)/(z-1) = _
    field_simp
    dsimp [z]
    ring
  have hsq : (1/p)^2 - (r p k)^2 ≥ (1/p-r p k)*(1/p) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hr) hr0]
  have htail : 1/(z^2-1) ≤ (p-1)/(p*(z-1))*(1/p) := by
    have hzpow : p^2 ≤ z := by
      dsimp [z]
      exact pow_le_pow_right₀ (by linarith) (by omega)
    have hmul : p^2 ≤ (p-1)*(z+1) := by
      nlinarith [mul_nonneg (show 0 ≤ p-2 by linarith) (show 0 ≤ z+1 by linarith)]
    have hrewrite : (p-1)/(p*(z-1))*(1/p) = (p-1)/(p^2*(z-1)) := by
      field_simp [ne_of_gt hp0, ne_of_gt hz1]
    rw [hrewrite, div_le_div_iff₀ hz2 (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hmul) (show 0 ≤ z-1 by linarith)]
  rw [hdiff] at hsq
  have h := htail.trans hsq
  rw [div_pow, one_pow] at h
  linarith

theorem local_ge_low {p : ℝ} (hp : 2 ≤ p) {k : ℕ} (hk : 0 < k) :
    low p ≤ localF p k := by
  have hz : 1 < (p^(k+1))^2 := by
    have hh := pow_base_gt_one (by linarith : 1 < p) (by omega : 0 < k+1)
    nlinarith
  have h0 : 0 ≤ 1/((p^(k+1))^2-1) := by positivity
  have h := local_lower_first_tail hp hk
  have hh := lower_slack hp hk
  unfold low
  nlinarith [mul_nonneg (sq_nonneg (r p k)) h0]

theorem local_one_ge_L {p : ℝ} (hp : 2 ≤ p) : L p ≤ localF p 1 := by
  have h := local_lower_first_tail hp (k := 1) (by norm_num)
  rw [r_one hp] at h
  norm_num at h
  simpa [L, ← pow_mul] using h

theorem local_one_le_first {p : ℝ} (hp : 2 ≤ p) :
    localF p 1 ≤ 1-1/(p+1)^2 := by
  have h := local_upper_first hp (k := 1) (by norm_num)
  rw [r_one hp, div_pow, one_pow] at h
  exact h

theorem local_ge2_le_U {p : ℝ} (hp : 2 ≤ p) {k : ℕ} (hk : 2 ≤ k) :
    localF p k ≤ U p := by
  have h := local_upper_first hp (k := k) (by omega)
  have hr := r_ge_second hp hk
  have h0 := r_nonneg hp (k := k) (by omega)
  have ha : 0 ≤ (p+1)/(p^2+p+1) := by positivity
  unfold U
  nlinarith [mul_nonneg (sub_nonneg.mpr hr) (add_nonneg h0 ha)]

theorem low_le_U {p : ℝ} (hp : 2 ≤ p) : low p ≤ U p := by
  have h := local_ge_low hp (k := 2) (by norm_num)
  exact h.trans (local_ge2_le_U hp (k := 2) (by norm_num))

end LS
