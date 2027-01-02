import Norm
import Coords
noncomputable section
open scoped BigOperators InnerProductSpace
open Set Filter Topology
namespace MP
variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Infinite I]
variable {e : I → H} (he : Orthonormal ℝ e)
include he
lemma coord_spike [DecidableEq I] (i j : I) : coord e (e i) j = if i=j then 1 else 0 := by
  classical
  simpa [coord] using (orthonormal_iff_ite.mp he i j)
lemma F_le_one {x : H} (i : I) (h1 : coord e x i ≤ 1) (h0 : ∀ j ≠ i, coord e x j ≤ 0)
    {k : ℕ} (u : Fin k ↪ I) : F e u x ≤ 1 := by
  classical
  unfold F
  by_cases h : i ∈ range u
  · obtain ⟨r,hr⟩ := h
    calc
      _ ≤ ∑ j : Fin k, if j=r then (1:ℝ) else 0 := by
        apply Finset.sum_le_sum
        intro j _
        split_ifs with hj
        · subst j
          rw [hr]
          exact (mul_le_mul_of_nonneg_left h1 (weight_pos _).le).trans (by simpa using weight_le r.val)
        · exact mul_nonpos_of_nonneg_of_nonpos (weight_pos _).le (h0 (u j) (fun eq => hj (u.injective (eq.trans hr.symm))))
      _ = 1 := by simp
  · have hh : ∀ j : Fin k, u j ≠ i := fun j eq => h ⟨j,eq⟩
    calc
      _ ≤ ∑ _j : Fin k, (0:ℝ) := Finset.sum_le_sum fun j _ =>
        mul_nonpos_of_nonneg_of_nonpos (weight_pos _).le (h0 (u j) (hh j))
      _ ≤ 1 := by simp
omit he in
def singleEmb (i : I) : Fin 1 ↪ I := ⟨fun _ => i,fun _ _ _ => Subsingleton.elim _ _⟩
omit he in
lemma F_single (i : I) (x : H) : F e (singleEmb i) x = coord e x i := by
  simp [F,singleEmb,weight]
  rfl
lemma W_spike (i : I) : Wt e (e i) = 1 := by
  classical
  apply le_antisymm
  · apply W_le
    intro k u
    apply F_le_one he i
    · simp [coord_spike he]
    · intro j hj; simp [coord_spike he,Ne.symm hj]
  · simpa [F_single,coord_spike he] using F_le_W he (singleEmb i) (e i)
lemma W_neg_spike (i : I) : Wt e (-e i) = 0 := by
  apply le_antisymm _ (W_nonneg he _)
  apply W_le
  intro k u
  unfold F
  apply Finset.sum_nonpos
  intro j _
  apply mul_nonpos_of_nonneg_of_nonpos (weight_pos _).le
  classical
  simp [coord,inner_neg_left]
  change 0 ≤ coord e (e i) (u j)
  rw [coord_spike he]
  split <;> norm_num
lemma W_spike_sub (i j : I) : Wt e (e i-e j) ≤ 1 := by
  apply W_le
  intro k u
  apply F_le_one he i
  · classical
    rw [coord_sub,coord_spike he,coord_spike he]
    simp only [ite_true,↓reduceIte]
    split <;> norm_num
  · intro l hl
    classical
    rw [coord_sub,coord_spike he,coord_spike he]
    simp [Ne.symm hl]
    split <;> norm_num
omit he in
def spike (e : I → H) (i : I) : H × ℝ := (e i,0)
lemma N_spike (i : I) : N e (spike e i) = 1 := by
  simp [N,spike,W_spike he,W_neg_spike he,he.norm_eq_one i]
  norm_num
lemma N_spike_sub_le (i j : I) : N e (spike e i-spike e j) ≤ 1 := by
  have B := norm_sub_le (e i) (e j)
  simp only [he.norm_eq_one] at B
  have H := W_spike_sub he j i
  rw [← neg_sub] at H
  simp only [N,spike,Prod.fst_sub,Prod.snd_sub,sub_zero,max_le_iff,abs_zero,add_zero]
  exact ⟨⟨by linarith,by norm_num⟩,W_spike_sub he i j,H⟩
lemma N_spike_sub_eq {i j : I} (hij : i ≠ j) : N e (spike e i-spike e j) = 1 := by
  classical
  apply le_antisymm (N_spike_sub_le he i j)
  have B := (N_le_iff he _ _).1 (le_rfl : N e (spike e i-spike e j) ≤ N e (spike e i-spike e j))
  simpa [spike,F_single,coord_sub,coord_spike he,Ne.symm hij] using B.2.2.1 1 (singleEmb i)
omit he in
def Cspike (e : I → H) : Set (H × ℝ) := Hull (range (spike e))
lemma spike_mem (i : I) : spike e i ∈ Cspike e := mem_Hull he ⟨i,rfl⟩
lemma Cspike_diam : ∀ a∈Cspike e,∀ b∈Cspike e,N e (a-b) ≤ 1 := by
  intro a ha b hb
  apply Hull_diam he _ ha hb
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
  exact N_spike_sub_le he i j
lemma Cspike_snd {p : H × ℝ} (hp : p∈Cspike e) : p.2 = 0 := by
  apply closure_minimal _ (isClosed_eq continuous_snd continuous_const) hp
  apply convexHull_min
  · rintro _ ⟨i,rfl⟩; rfl
  · intro x hx y hy a b ha hb hab
    change x.2=0 at hx
    change y.2=0 at hy
    change a*x.2+b*y.2=0
    simp [hx,hy]
lemma Cspike_self {p : H × ℝ} (hp : p ∈ Cspike e) {r : ℝ} (hr : r < 1) :
    ∃ a∈Cspike e, r < N e (a-p) := by
  classical
  have h := coord_cofinite he p.1
  obtain ⟨i,hi⟩ := (h.eventually (gt_mem_nhds (show (0:ℝ)<1-r by linarith))).exists
  refine ⟨spike e i,spike_mem he i,?_⟩
  have B := (N_le_iff he _ _).1 (le_rfl : N e (spike e i-p) ≤ N e (spike e i-p))
  have HH := B.2.2.1 1 (singleEmb i)
  simp [F_single,spike,coord_sub,coord_spike he,Cspike_snd he hp] at HH
  change r < N e ((e i,0)-p)
  linarith
lemma outside_center (i : I) : N e (spike e i-(0,-1/2)) = 1/2 := by
  simp only [spike,Prod.fst_sub,Prod.snd_sub,sub_zero,zero_sub,neg_neg,N,W_spike he,
    W_neg_spike he,he.norm_eq_one i]
  norm_num
lemma outside_center_all {p : H × ℝ} (hp : p∈Cspike e) :
    N e (p-(0,-1/2)) ≤ 1/2 := by
  apply Hull_ball he _ p hp
  rintro _ ⟨i,rfl⟩
  exact (outside_center he i).le
end MP
