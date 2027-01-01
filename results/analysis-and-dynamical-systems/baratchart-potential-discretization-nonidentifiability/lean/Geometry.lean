import Base
import Mathlib.Analysis.Normed.Module.Connected
open Set Filter MeasureTheory Metric
open scoped ENNReal Topology
namespace Baratchart
noncomputable section

lemma mem_B {n : ℕ} {x : E n} : x∈B n ↔ ‖x‖<1 := by simp [B,mem_ball,dist_zero_right]
lemma mem_S {n : ℕ} {x : E n} {r : ℝ} : x∈S n r ↔ ‖x‖=r := by simp [S,mem_sphere,dist_zero_right]
lemma norm_ctr {n : ℕ} (hn : 0<n) (c : ℝ) : ‖ctr n c‖=|c| := by
  simp [ctr,hn,EuclideanSpace.norm_single,Real.norm_eq_abs]
lemma ctr_zero (n : ℕ) : ctr n 0=0 := by unfold ctr; split <;> simp
lemma disk_closed (n : ℕ) (c r : ℝ) : IsClosed (disk n c r) := by
  unfold disk
  have he : {x : E n | ∀ i:Fin n,i.val=0 → x i=c}
      = ⋂ i : Fin n, ⋂ _ : i.val=0, {x:E n | x i=c} := by
    ext x; simp
  rw [he]
  refine (isClosed_iInter (fun i=>isClosed_iInter (fun h=>?_))).inter isClosed_closedBall
  exact isClosed_eq (PiLp.continuous_apply 2 (fun _ : Fin n=>ℝ) i) continuous_const
lemma disk_compact (n : ℕ) (c r : ℝ) : IsCompact (disk n c r) :=
  (isCompact_closedBall (ctr n c) r).of_isClosed_subset (disk_closed n c r) inter_subset_right
lemma disk_norm_upper {n : ℕ} (hn : 0<n) {c r : ℝ} {x : E n} (hx : x∈disk n c r) :
    ‖x‖≤|c|+r := by
  have h : ‖x-ctr n c‖≤r := by simpa [mem_closedBall,dist_eq_norm] using hx.2
  calc
    ‖x‖ = ‖(x-ctr n c)+ctr n c‖ := by rw [sub_add_cancel]
    _ ≤ ‖x-ctr n c‖+‖ctr n c‖ := norm_add_le _ _
    _ ≤ r+|c| := by rw [norm_ctr hn]; linarith
    _ = _ := add_comm _ _
lemma disk_norm_lower {n : ℕ} (hn : 0<n) {c r : ℝ} {x : E n} (hx : x∈disk n c r) :
    |c|≤‖x‖ := by
  let i : Fin n := ⟨0,hn⟩
  have he : x i=c := hx.1 i rfl
  have h := PiLp.norm_apply_le (p:=2) x i
  rw [he,Real.norm_eq_abs] at h
  exact h
lemma A_norm {n : ℕ} (hn : 2≤n) {x : E n} (hx : x∈A n) :
    3/4≤‖x‖ ∧ ‖x‖<4/5 := by
  have h1 := disk_norm_lower (by omega : 0<n) hx
  have h2 := disk_norm_upper (by omega : 0<n) hx
  norm_num [A] at h1 h2
  exact ⟨h1,by linarith⟩
lemma A_diam {n : ℕ} {x y : E n} (hx : x∈A n) (hy : y∈A n) :
    ‖x-y‖≤1/64 := by
  have hx' : dist x (ctr n (3/4))≤1/128 := hx.2
  have hy' : dist y (ctr n (3/4))≤1/128 := hy.2
  rw [← dist_eq_norm]
  linarith [dist_triangle_right x y (ctr n (3/4))]
lemma A_cross {n : ℕ} (hn : 2≤n) {r : ℝ} (hr : r<1/2) {u y : E n}
    (hu : u∈S n r) (hy : y∈A n) : (1:ℝ)/4≤‖u-y‖ := by
  have h := norm_sub_norm_le y u
  rw [norm_sub_rev] at h
  have hu' := mem_S.mp hu
  linarith [(A_norm hn hy).1]
lemma A_inside {n : ℕ} (hn : 2≤n) : A n⊆B n :=
  fun x hx=>mem_B.mpr ((A_norm hn hx).2.trans (by norm_num))
lemma A_compact (n : ℕ) : IsCompact (A n) := disk_compact _ _ _
lemma D_compact (n : ℕ) : IsCompact (D n) := disk_compact _ _ _
lemma D_norm {n : ℕ} (hn : 2≤n) {y:E n} (hy : y∈D n) : ‖y‖≤1/4 := by
  have h := disk_norm_upper (by omega : 0<n) hy
  simpa [D] using h
lemma D_inside {n : ℕ} (hn : 2≤n) : D n⊆B n := fun y hy=>mem_B.mpr ((D_norm hn hy).trans_lt (by norm_num))
lemma S_compact (n : ℕ) (r : ℝ) : IsCompact (S n r) := isCompact_sphere _ _
lemma S_inside {n : ℕ} {r:ℝ} (hr : r<1) : S n r⊆B n :=
  fun x hx=>mem_B.mpr ((mem_S.mp hx) ▸ hr)
lemma K_inside {n : ℕ} (hn : 2≤n) {r : ℝ} (hr : r<1/2) : compactInside (K n r) :=
  ⟨(S_compact n r).union (A_compact n),union_subset (S_inside (hr.trans (by norm_num))) (A_inside hn)⟩
lemma Kzero_inside {n : ℕ} (hn : 2≤n) : compactInside (Kzero n) :=
  ⟨(S_compact n (1/2)).union (D_compact n),union_subset (S_inside (by norm_num)) (D_inside hn)⟩
lemma sep_S_A {n : ℕ} (hn : 2≤n) {r : ℝ} (hr : r<1/2) : Disjoint (S n r) (A n) := by
  rw [Set.disjoint_left]
  intro x hx ha
  have h := mem_S.mp hx
  linarith [(A_norm hn ha).1]
lemma sep_S_D {n : ℕ} (hn : 2≤n) : Disjoint (S n (1/2)) (D n) := by
  rw [Set.disjoint_left]
  intro x hx hd
  have h := mem_S.mp hx
  linarith [D_norm hn hd]
lemma sep_K {n : ℕ} (hn : 2≤n) {r s : ℝ} (hr : r<1/2) (hrs : r≠s) :
    Disjoint (S n r) (K n s) := by
  rw [K,disjoint_union_right]
  refine ⟨?_,sep_S_A hn hr⟩
  rw [Set.disjoint_left]
  intro x hx hy
  exact hrs ((mem_S.mp hx).symm.trans (mem_S.mp hy))
lemma S_nonempty {n : ℕ} (hn : 2≤n) {r:ℝ} (hr : 0≤r) : (S n r).Nonempty :=
  ⟨ctr n r, mem_S.mpr (by rw [norm_ctr (by omega),abs_of_nonneg hr])⟩
lemma origin_B (n : ℕ) : (0:E n)∈B n := by simp [B]
end
end Baratchart
