import Body
open scoped BigOperators Real InnerProductSpace
open Set Function Bornology
namespace Bacher
noncomputable section

/-- At most one midpoint cut can decrease the radial value. The original
base boundary is an actual point of the base body; it cannot belong to
two of the disjoint chosen closed caps. -/
theorem only_one_cut {m n : ℕ} (hn : 2<n) (he : Even n) (T : Threshold n) {x : Space m} (hx : x≠0)
    {i j : Fin n} (hne : i≠j) :
    ¬(gauge (baseNormals m n) x<⟪cutNormal T i,x⟫_ℝ ∧ gauge (baseNormals m n) x<⟪cutNormal T j,x⟫_ℝ) := by
  let A:=baseNormals m n
  let g:=gauge A x
  have hA := baseNormals_finite m n
  have hbd := (base_body_compact (m:=m) hn he).isBounded
  have hg : 0<g := gauge_pos_of_bounded hA hbd hx
  let y:=g⁻¹•x
  have hy : y∈halfBody A := (ray_membership hA hbd hx (inv_pos.mpr hg).le).mpr le_rfl
  have hyP : planePart y∈planeBase n := (base_body_mem y).mp hy |>.1
  have ht : 0<T.t := zero_lt_one.trans T.gt_one
  have H (k : Fin n) (hk : g<⟪cutNormal T k,x⟫_ℝ) : T.t<⟪middle n (k.val:ℤ),planePart y⟫_ℝ := by
    rw [cutNormal,real_inner_smul_left,plane_inner] at hk
    change T.t<⟪middle n (k.val:ℤ),g⁻¹•planePart x⟫_ℝ
    rw [real_inner_smul_right]
    have H' := mul_lt_mul_of_pos_left hk ht
    rw [← mul_assoc,mul_inv_cancel₀ ht.ne',one_mul] at H'
    have H'' := mul_lt_mul_of_pos_left H' (inv_pos.mpr hg)
    rwa [mul_comm T.t g,← mul_assoc,inv_mul_cancel₀ hg.ne',one_mul] at H''
  rintro ⟨hi,hj⟩
  exact T.separated i j hne _ hyP ⟨(H i hi).le,(H j hj).le⟩

theorem gauge_no_cut {m n : ℕ} (T : Threshold n) (S : Set (Fin n)) (x : Space m)
    (h : ∀i∈S,⟪cutNormal T i,x⟫_ℝ≤gauge (baseNormals m n) x) :
    gauge (allNormals T S) x=gauge (baseNormals m n) x := by
  let A:=baseNormals m n
  let B:=allNormals (m:=m) T S
  have hA := baseNormals_finite m n
  have hB := allNormals_finite (m:=m) T S
  refine le_antisymm (gauge_le (gauge_nonneg hA x) ?_) (gauge_le (gauge_nonneg hB x) ?_)
  · intro a ha
    rcases ha with ha|⟨i,hi,rfl⟩
    · exact inner_le_gauge hA ha x
    · exact h i hi
  · intro a ha
    exact inner_le_gauge hB (Or.inl ha) x

theorem gauge_single_cut {m n : ℕ} (T : Threshold n) (i : Fin n) (x : Space m) :
    gauge (allNormals T {i}) x=max (gauge (baseNormals m n) x) ⟪cutNormal T i,x⟫_ℝ := by
  have H : allNormals (m:=m) T {i}=insert (cutNormal T i) (baseNormals m n) := by ext a; simp [allNormals,or_comm]
  rw [H,gauge_insert (baseNormals_finite m n)]

theorem gauge_unique_cut {m n : ℕ} (T : Threshold n) (S : Set (Fin n)) (x : Space m)
    (i : Fin n) (hi : i∈S) (hg : gauge (baseNormals m n) x<⟪cutNormal T i,x⟫_ℝ)
    (h : ∀j∈S,j≠i→⟪cutNormal T j,x⟫_ℝ≤gauge (baseNormals m n) x) :
    gauge (allNormals T S) x=gauge (allNormals T {i}) x := by
  rw [gauge_single_cut,max_eq_right hg.le]
  have hA := baseNormals_finite m n
  have hB := allNormals_finite (m:=m) T S
  refine le_antisymm (gauge_le ((gauge_nonneg hA x).trans hg.le) ?_) (inner_le_gauge hB (Or.inr ⟨i,hi,rfl⟩) x)
  intro a ha
  rcases ha with ha|⟨j,hj,rfl⟩
  · exact (inner_le_gauge hA ha x).trans hg.le
  · by_cases he : j=i
    · subst j; exact le_rfl
    · exact (h j hj he).trans hg.le

/-- Disjoint-support radial superposition survives composition with any
function ψ, before any measurability assumptions are made. -/
theorem transform_superposition {m n : ℕ} {ι : Type*} [Fintype ι] (hn : 2<n) (he : Even n)
    (T : Threshold n) (idx : ι→Fin n) (hinj : Injective idx) (ψ : ℝ→ℝ) {x : Space m} (hx : x≠0) :
    ψ (radial (allNormals T (range idx)) x)=ψ (radial (baseNormals m n) x)+
      ∑i : ι, (ψ (radial (allNormals T {idx i}) x)-ψ (radial (baseNormals m n) x)) := by
  classical
  by_cases hh : ∃i : ι,gauge (baseNormals m n) x<⟪cutNormal T (idx i),x⟫_ℝ
  · obtain ⟨i,hi⟩ := hh
    have H (j : Fin n) (hne : j≠idx i) : ⟪cutNormal T j,x⟫_ℝ≤gauge (baseNormals m n) x := by
      by_contra! hgt
      exact only_one_cut hn he T hx hne.symm ⟨hi,hgt⟩
    have hG := gauge_unique_cut T (range idx) x (idx i) (mem_range_self _) hi (fun j _ hne=>H j hne)
    have hother (j : ι) (hne : j≠i) : radial (allNormals T {idx j}) x=radial (baseNormals m n) x := by
      unfold radial
      rw [gauge_single_cut,max_eq_left (H (idx j) (fun h=>hne (hinj h)))]
    have hr : radial (allNormals T (range idx)) x=radial (allNormals T {idx i}) x := congrArg Inv.inv hG
    rw [hr,Finset.sum_eq_single i (fun j _ hne=>by rw [hother j hne,sub_self]) (by simp)]
    ring
  · push_neg at hh
    have hG := gauge_no_cut T (range idx) x (by rintro _ ⟨i,rfl⟩; exact hh i)
    have hr : radial (allNormals T (range idx)) x=radial (baseNormals m n) x := congrArg Inv.inv hG
    have hother (i : ι) : radial (allNormals T {idx i}) x=radial (baseNormals m n) x := by
      unfold radial; rw [gauge_single_cut,max_eq_left (hh i)]
    simp [hr,hother]
end
end Bacher
