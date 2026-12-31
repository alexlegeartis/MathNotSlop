import Function
open MeasureTheory Set Finset Filter
open scoped ENNReal NNReal Topology BigOperators
namespace Kolyada
noncomputable section

def beta (p : ℝ) (k : ℕ) := (k:ℝ)-1-1/p

theorem connector_norm {p : ℝ} (hp : 1 ≤ p) {k : ℕ} (hk : k=2 ∨ k=3)
    (hb : 0 < beta p k) {h : ℝ} (hh : 0 < h) (j : ℕ) :
    L p volume (dif k (connector j) h) ≤ ENNReal.ofReal (900*a j*h^(1+1/p)*geoConst (beta p k)) := by
  have heq : dif k (connector j) h =
    fun x => ∑ i ∈ range (count j), dif k (atom (a j) (scale j i) (c j)) h x := by
    funext x
    exact dif_sum k _ _ h x
  rw [heq]
  refine (L_sum hp _ _ (fun i => cont_dif k (atom_cont _ _ _) h)).trans ?_
  calc
    _ ≤ ∑ i ∈ range (count j), ENNReal.ofReal (900*a j*h^(1+1/p)*weight (beta p k) h (scale j i)) :=
      sum_le_sum (fun i _ => atom_norm hp hk hb (a_pos j).le (scale_pos j i) hh (c j))
    _ = ENNReal.ofReal (∑ i ∈ range (count j), (900*a j*h^(1+1/p)*weight (beta p k) h (scale j i))) := by
      rw [ENNReal.ofReal_sum_of_nonneg]
      intro i _
      exact mul_nonneg (by positivity [a_pos j]) (weight_nonneg hh (scale_pos j i))
    _ ≤ _ := by
      rw [← mul_sum]
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul_of_nonneg_left (sum_weight hb hh (r_pos j) (count j))
      positivity [a_pos j]

theorem single_bump_norm {p : ℝ} (hp : 1 ≤ p) {k : ℕ} (hk : k=2 ∨ k=3)
    (hb : 0 < beta p k) {h : ℝ} (hh : 0 < h) (j : ℕ) (center : ℝ) :
    L p volume (dif k (atom (b j) (r j) center) h) ≤ ENNReal.ofReal (900*a j*h^(1+1/p)) := by
  refine (atom_norm hp hk hb (b_pos j).le (r_pos j) hh center).trans (ENNReal.ofReal_le_ofReal ?_)
  have hz : 0 ≤ 900*b j*h^(1+1/p) := by positivity [b_pos j]
  have h1 := mul_le_of_le_one_right hz (weight_le_one hb hh (r_pos j))
  refine h1.trans ?_
  gcongr
  exact b_le j

theorem bump_norm {p : ℝ} (hp : 1 ≤ p) {k : ℕ} (hk : k=2 ∨ k=3)
    (hb : 0 < beta p k) {h : ℝ} (hh : 0 < h) (j : ℕ) :
    L p volume (dif k (bump j) h) ≤ ENNReal.ofReal (1800*a j*h^(1+1/p)) := by
  have heq : dif k (bump j) h = fun x =>
    dif k (atom (b j) (r j) (u j)) h x-dif k (atom (b j) (r j) (v j)) h x := by
    funext x
    exact dif_sub k _ _ h x
  rw [heq]
  refine (L_sub hp (cont_dif k (atom_cont _ _ _) h) (cont_dif k (atom_cont _ _ _) h)).trans ?_
  refine (add_le_add (single_bump_norm hp hk hb hh j (u j)) (single_bump_norm hp hk hb hh j (v j))).trans ?_
  rw [← ENNReal.ofReal_add (by positivity [a_pos j]) (by positivity [a_pos j])]
  apply ENNReal.ofReal_le_ofReal
  ring_nf
  rfl

theorem loss_norm {p : ℝ} (hp : 1 ≤ p) {k : ℕ} (hk : k=2 ∨ k=3)
    (hb : 0 < beta p k) {h : ℝ} (hh : 0 < h) (j : ℕ) :
    L p volume (dif k (loss j) h) ≤ ENNReal.ofReal (900*a j*h^(1+1/p)*(geoConst (beta p k)+2)) := by
  have heq : dif k (loss j) h = fun x => dif k (connector j) h x-dif k (bump j) h x := by
    funext x
    exact dif_sub k _ _ h x
  rw [heq]
  refine (L_sub hp (cont_dif k (connector_cont j) h) (cont_dif k (bump_cont j) h)).trans ?_
  refine (add_le_add (connector_norm hp hk hb hh j) (bump_norm hp hk hb hh j)).trans ?_
  rw [← ENNReal.ofReal_add (by positivity [a_pos j,geoConst_pos hb]) (by positivity [a_pos j])]
  apply ENNReal.ofReal_le_ofReal
  ring_nf
  rfl

def partialF (n : ℕ) (x : ℝ) := 2-∑ j ∈ range n, loss j x

theorem partial_norm {p : ℝ} (hp : 1 ≤ p) {k : ℕ} (hk : k=2 ∨ k=3)
    (hb : 0 < beta p k) {h : ℝ} (hh : 0 < h) (n : ℕ) :
    L p volume (dif k (partialF n) h) ≤ ENNReal.ofReal (1800*h^(1+1/p)*(geoConst (beta p k)+2)) := by
  have heq : dif k (partialF n) h = fun x => -(∑ j ∈ range n, dif k (loss j) h x) := by
    funext x
    unfold partialF
    rw [dif_sub,dif_const,dif_sum,zero_sub]
  rw [heq,L_neg]
  refine (L_sum hp _ _ (fun i => cont_dif k (loss_cont i) h)).trans ?_
  calc
    _ ≤ ∑ j ∈ range n, ENNReal.ofReal (900*a j*h^(1+1/p)*(geoConst (beta p k)+2)) :=
      sum_le_sum (fun j _ => loss_norm hp hk hb hh j)
    _ = ENNReal.ofReal (∑ j ∈ range n, 900*a j*h^(1+1/p)*(geoConst (beta p k)+2)) := by
      rw [ENNReal.ofReal_sum_of_nonneg]
      intro i _
      positivity [a_pos i,geoConst_pos hb]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      simp only [← sum_mul,← mul_sum]
      have hsum := a_sum n
      have hh2 : 0 ≤ h^(1+1/p) := Real.rpow_nonneg hh.le _
      have hG := geoConst_pos hb
      calc
        _ ≤ 900*2*h^(1+1/p)*(geoConst (beta p k)+2) := by gcongr
        _ = _ := by ring

theorem partial_cont (n : ℕ) : Continuous (partialF n) := by
  unfold partialF
  exact continuous_const.sub (continuous_finsetSum _ (fun i _ => loss_cont i))

theorem global_norm {p : ℝ} (hp : 1 ≤ p) {k : ℕ} (hk : k=2 ∨ k=3)
    (hb : 0 < beta p k) {h : ℝ} (hh : 0 < h) :
    L p volume (dif k f h) ≤ ENNReal.ofReal (1800*h^(1+1/p)*(geoConst (beta p k)+2)) := by
  apply L_fatou _ (fun n => cont_dif k (partial_cont n) h) _ (partial_norm hp hk hb hh)
  intro x
  have H (y : ℝ) : Tendsto (fun n => partialF n y) atTop (𝓝 (f y)) := f_partial_limit y
  by_cases hk' : k=2
  · simpa [dif,hk',d2] using ((H (x+2*h)).sub ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (2:ℝ)) atTop (𝓝 2)).mul (H (x+h)))).add (H x)
  · simpa [dif,hk',d3] using (((H (x+3*h)).sub ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (3:ℝ)) atTop (𝓝 3)).mul (H (x+2*h)))).add
        ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (3:ℝ)) atTop (𝓝 3)).mul (H (x+h)))).sub (H x)

def order (p : ℝ) : ℕ := if p=1 then 3 else 2

theorem order_cases (p : ℝ) : order p=2 ∨ order p=3 := by unfold order; split <;> simp
theorem beta_pos {p : ℝ} (hp : 1 ≤ p) : 0 < beta p (order p) := by
  by_cases h : p=1
  · norm_num [beta,order,h]
  · have hp' : 1 < p := lt_of_le_of_ne hp (Ne.symm h)
    have h' : 1/p < 1 := (div_lt_iff₀ (by linarith : 0 < p)).2 (by simpa using hp')
    norm_num [beta,order,h]
    simpa [one_div] using h'

def intervalNorm (p : ℝ) (g : ℝ → ℝ) (a b : ℝ) : ℝ≥0∞ :=
  L p (volume.restrict (Icc a b)) g

def Critical (p : ℝ) (g : ℝ → ℝ) : Prop :=
  Measurable g ∧ intervalNorm p g 0 1 < ∞ ∧ ∃ C : ℝ, 0 ≤ C ∧
  ∀ h : ℝ, 0 < h → h ≤ 1/(order p:ℝ) →
    intervalNorm p (dif (order p) g h) 0 (1-(order p:ℝ)*h) ≤ ENNReal.ofReal (C*h^(1+1/p))

theorem f_critical {p : ℝ} (hp : 1 ≤ p) : Critical p f := by
  refine ⟨f_cont.measurable, ?_, 1800*(geoConst (beta p (order p))+2), by positivity [geoConst_pos (beta_pos hp)], ?_⟩
  · unfold intervalNorm L
    refine lt_of_le_of_lt (eLpNorm_le_of_ae_bound (C:=2) (.of_forall ?_)) ?_
    · intro x
      rw [Real.norm_eq_abs,abs_of_pos (f_pos x)]
      exact (f_bounds x).2
    · have hμ : volume.restrict (Icc (0:ℝ) 1) Set.univ = 1 := by simp [Real.volume_Icc]
      rw [hμ]
      simp
  · intro h hh _
    unfold intervalNorm
    refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
    change L p volume _ ≤ _
    rw [show 1800*(geoConst (beta p (order p))+2)*h^(1+1/p)=1800*h^(1+1/p)*(geoConst (beta p (order p))+2) by ring]
    exact global_norm hp (order_cases p) (beta_pos hp) hh

end
end Kolyada
