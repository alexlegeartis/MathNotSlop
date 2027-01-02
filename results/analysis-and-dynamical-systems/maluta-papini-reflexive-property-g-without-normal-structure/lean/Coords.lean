import Base
import Mathlib.Data.Fin.Tuple.Embedding
open scoped BigOperators InnerProductSpace
open Set Filter Topology
namespace MP
variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Infinite I]
lemma pad_gt {e : I → H} (he : Orthonormal ℝ e) (x : H) {k : ℕ}
    (u : Fin k ↪ I) {a : ℝ} (ha : a < F e u x) (R : ℕ) :
    ∃ m ≥ R, ∃ v : Fin m ↪ I, a < F e v x := by
  induction R with
  | zero => exact ⟨k,Nat.zero_le _,u,ha⟩
  | succ R ih =>
    obtain ⟨m,hm,v,hv⟩ := ih
    let d := F e v x - a
    have hd : 0 < d := sub_pos.mpr hv
    have hsmall : ∀ᶠ i in cofinite, ‖inner ℝ (e i) x‖^2 < d^2 :=
      (he.inner_products_summable x).tendsto_cofinite_zero.eventually
        (gt_mem_nhds (pow_pos hd 2))
    have hout : ∀ᶠ i in cofinite, i ∉ range v :=
      (finite_range v).compl_mem_cofinite
    obtain ⟨i,hi,ho⟩ := (hsmall.and hout).exists
    have hl : -d < coord e x i := by
      rw [Real.norm_eq_abs,sq_abs,real_inner_comm] at hi
      unfold coord
      nlinarith
    refine ⟨m+1,Nat.succ_le_succ hm,Fin.Embedding.snoc v ho,?_⟩
    have eq : F e (Fin.Embedding.snoc v ho) x = F e v x + weight m * coord e x i := by
      unfold F
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.Embedding.snoc_castSucc,Fin.Embedding.snoc_last,Fin.val_castSucc,Fin.val_last]
    rw [eq]
    have l := mul_lt_mul_of_pos_left hl (weight_pos m)
    have b := mul_le_mul_of_nonneg_right (weight_le m) hd.le
    dsimp [d] at l b
    linarith

lemma bessel_at {e : I → H} (he : Orthonormal ℝ e) {k : ℕ} (u : Fin k ↪ I) (x : H) :
    ∑ j : Fin k, (coord e x (u j))^2 ≤ ‖x‖^2 := by
  have H := (he.comp u u.injective).sum_inner_products_le (s := Finset.univ) x
  simpa [coord, Real.norm_eq_abs, sq_abs, real_inner_comm, Function.comp_def] using H
lemma small_rank {e : I → H} (he : Orthonormal ℝ e) {m R : ℕ} (hR : R ≤ m)
    (u : Fin m ↪ I) (x : H) {η M : ℝ} (hη : 0 < η) (hM : 0 ≤ M)
    (hx : ‖x‖ ≤ M) (hbig : M^2 < (R:ℝ) * η^2) :
    ∃ r : Fin m, r.val < R ∧ |coord e x (u r)| < η := by
  let v : Fin R ↪ Fin m := Fin.castLEEmb hR
  by_contra! h
  have h' : (R:ℝ)*η^2 ≤ ∑ j : Fin R, (coord e x (u (v j)))^2 := by
    calc
      _ = ∑ _j : Fin R, η^2 := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun j _ => by
        have hj := h (v j) (by exact j.isLt)
        rw [← sq_abs (coord e x (u (v j)))]
        exact pow_le_pow_left₀ hη.le hj 2
  exact (not_lt_of_ge (h'.trans ((bessel_at he (v.trans u) x).trans (by nlinarith [norm_nonneg x])))) hbig
lemma coord_cofinite {e : I → H} (he : Orthonormal ℝ e) (x : H) :
    Tendsto (coord e x) cofinite (𝓝 0) := by
  have H := (he.inner_products_summable x).tendsto_cofinite_zero
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [H.eventually (gt_mem_nhds (pow_pos hε 2))] with i hi
  rw [Real.dist_eq, sub_zero]
  change |coord e x i| < ε
  rw [Real.norm_eq_abs,sq_abs,real_inner_comm] at hi
  unfold coord
  nlinarith [abs_nonneg (inner ℝ x (e i)), sq_abs (inner ℝ x (e i))]
lemma fresh_coord {e : I → H} {k : ℕ} (u : Fin k ↪ I) (x : H)
    {D : ℝ} (hd : 0 < D) (hh : D/2 < -F e u x) :
    ∃ j, coord e x (u j) ≤ -(D/4) := by
  by_contra! h
  have H : (∑ j : Fin k, weight j.val)*(-(D/4)) ≤ F e u x := by
    rw [F,Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j).le (weight_pos _).le
  linarith [mul_le_mul_of_nonpos_right (weight_sum k) (show -(D/4) ≤ 0 by linarith)]
lemma weight_mono {r R : ℕ} (hr : r ≤ R) : weight R ≤ weight r := by
  unfold weight
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hr
lemma replace_gain {e : I → H} {m R : ℕ} (u : Fin m ↪ I)
    (r : Fin m) (hr : r.val ≤ R) (k : I) (hk : k ∉ range u)
    (x : H) {η ε D t : ℝ} (hη : 0 < η)
    (hsmall : 3*ε < weight R * η/4)
    (ho : coord e x (u r) ≤ η/2) (hn : 7*η/8 ≤ coord e x k)
    (h : D-3*ε < F e u x-t) :
    ∃ v : Fin m ↪ I, D < F e v x-t := by
  classical
  let v := Function.update u r k
  have vi : Function.Injective v := by
    intro i j eq
    by_cases a : i = r <;> by_cases b : j = r
    · exact a.trans b.symm
    · subst i; simp [v,b] at eq
      exact False.elim (hk ⟨j,eq.symm⟩)
    · subst j; simp [v,a] at eq
      exact False.elim (hk ⟨i,eq⟩)
    · exact u.injective (by simpa [v,a,b] using eq)
  let vv : Fin m ↪ I := ⟨v,vi⟩
  refine ⟨vv,?_⟩
  have diff : F e vv x-F e u x = weight r.val*(coord e x k-coord e x (u r)) := by
    unfold F
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single r]
    · simp [vv,v,mul_sub]
    · intro j _ hj; simp [vv,v,hj]
    · simp
  have hw := weight_pos r.val
  have hwR := mul_le_mul_of_nonneg_right (weight_mono hr) hη.le
  nlinarith [mul_le_mul_of_nonneg_left ho hw.le,mul_le_mul_of_nonneg_left hn hw.le]
end MP
