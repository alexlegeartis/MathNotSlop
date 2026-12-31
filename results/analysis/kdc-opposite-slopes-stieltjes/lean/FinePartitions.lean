import RiemannStieltjes
open Set MeasureTheory Filter Function
open scoped ENNReal NNReal Topology Interval BigOperators
namespace KDC

noncomputable def gridPoint (P : Data) (n i : ℕ) :=
  P.a+ell P*(i:ℝ)/(n:ℝ)

theorem gridPoint_strict (P : Data) (n : ℕ) (hn : 0<n) :
    StrictMono (gridPoint P n) := by
  intro i j hij
  unfold gridPoint
  exact add_lt_add_right (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hij) (ell_pos P)) (Nat.cast_pos.mpr hn)) _

noncomputable def gridPartition (P : Data) (n : ℕ) (hn : 0<n) : Partition P where
  n := n
  hn := hn
  p := gridPoint P n
  strict := (gridPoint_strict P n hn).strictMonoOn _
  first := by simp [gridPoint]
  last := by
    unfold gridPoint ell
    field_simp [Nat.cast_ne_zero.mpr (ne_of_gt hn)]
    ring
  tag := fun i=>gridPoint P n i.val
  tag_mem := fun i=>⟨le_rfl, (gridPoint_strict P n hn (Nat.lt_succ_self _)).le⟩

theorem grid_mesh (P : Data) (n : ℕ) (hn : 0<n) (i : Fin n) :
    (gridPartition P n hn).p (i.val+1)-(gridPartition P n hn).p i.val=ell P/(n:ℝ) := by
  change gridPoint P n (i.val+1)-gridPoint P n i.val=_
  unfold gridPoint
  push_cast
  ring

theorem exists_fine_partition (P : Data) (δ : ℝ) (hδ : 0<δ) :
    ∃ Q : Partition P, ∀ i : Fin Q.n,Q.p (i.val+1)-Q.p i.val<δ := by
  obtain ⟨n,hn⟩ := exists_nat_gt (ell P/δ)
  have hn0 : 0<n := Nat.cast_pos.mp ((div_pos (ell_pos P) hδ).trans hn)
  refine ⟨gridPartition P n hn0,?_⟩
  intro i
  rw [grid_mesh P n hn0 (show Fin n from i)]
  apply (div_lt_iff₀ (Nat.cast_pos.mpr hn0)).mpr
  linarith [(div_lt_iff₀ hδ).mp hn,mul_comm (n:ℝ) δ]

theorem HasRSIntegral_unique (P : Data) {f : ℝ→ℝ} {v w : ℝ}
    (hv : HasRSIntegral P f v) (hw : HasRSIntegral P f w) : v=w := by
  by_contra hne
  let ε := |v-w|/3
  have he : 0<ε := div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) (by norm_num)
  obtain ⟨δv,hδv,hv'⟩ := hv _ he
  obtain ⟨δw,hδw,hw'⟩ := hw _ he
  obtain ⟨Q,hQ⟩ := exists_fine_partition P (min δv δw) (lt_min hδv hδw)
  have h1 := hv' Q (fun i=>(hQ i).trans_le (min_le_left _ _))
  have h2 := hw' Q (fun i=>(hQ i).trans_le (min_le_right _ _))
  have hh : |v-w|≤|Q.taggedSum f-v|+|Q.taggedSum f-w| := by
    have hh := abs_add_le (v-Q.taggedSum f) (Q.taggedSum f-w)
    rw [show v-Q.taggedSum f+(Q.taggedSum f-w)=v-w by ring,abs_sub_comm v (Q.taggedSum f)] at hh
    exact hh
  unfold ε at h1 h2
  linarith [abs_nonneg (v-w)]

#print axioms exists_fine_partition
#print axioms HasRSIntegral_unique
end KDC
