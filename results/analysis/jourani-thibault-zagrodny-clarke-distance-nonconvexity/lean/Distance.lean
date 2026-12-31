import Optimization

noncomputable section
namespace JTZ
open Set Filter Metric
open scoped Topology RealInnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def distSq (S : Set H) (x : H) : ℝ := (Metric.infDist x S)^2

def Nearest (S : Set H) (x z : H) : Prop :=
  z∈S ∧ dist x z=Metric.infDist x S

theorem distSq_le {S : Set H} {x z : H} (hz : z∈S) :
    distSq S x≤dist x z ^2 := by
  unfold distSq
  have H := infDist_le_dist_of_mem (x:=x) hz
  have hn := infDist_nonneg (x:=x) (s:=S)
  nlinarith [dist_nonneg (x:=x) (y:=z)]

theorem le_distSq {S : Set H} (hs : S.Nonempty) {x : H} {a : ℝ}
    (h : ∀ z∈S, a≤dist x z ^2) : a≤distSq S x := by
  by_cases ha : a≤0
  · exact ha.trans (sq_nonneg _)
  have ha' := lt_of_not_ge ha
  have hroot : ∀ z∈S, Real.sqrt a≤dist x z := by
    intro z hz
    have H := h z hz
    have HS := Real.sq_sqrt ha'.le
    have hsn := Real.sqrt_nonneg a
    by_contra! hbad
    nlinarith [dist_nonneg (x:=x) (y:=z)]
  have H : Real.sqrt a ≤ infDist x S := (le_infDist hs).2 (fun {y} hy=>hroot y hy)
  have hsqrt := Real.sq_sqrt ha'.le
  have hsn := Real.sqrt_nonneg a
  unfold distSq
  nlinarith

theorem dist_sq_expansion (x z : H) :
    dist x z^2=q x-⟪(2:ℝ) • x,z⟫+q z := by
  rw [dist_eq_norm,norm_sub_sq_real,real_inner_smul_left]
  rfl

namespace Data
variable (d : Data H)

/-- The classical distance/conjugate formula, proved directly from the
infimum and supremum definitions. -/
theorem distance_src_conjugate (x : H) : distSq d.S x=q x-d.srcVal ((2:ℝ) • x) := by
  apply le_antisymm
  · have H : d.srcVal ((2:ℝ) • x)≤q x-distSq d.S x := by
      apply csSup_le (d.srcObj_image_nonempty _)
      rintro a ⟨z,hz,rfl⟩
      have hh := distSq_le (x:=x) hz
      rw [dist_sq_expansion] at hh
      unfold srcObj
      linarith
    linarith
  · apply le_distSq d.nonempty_S
    intro z hz
    have H := d.srcObj_le_srcVal ((2:ℝ) • x) hz
    rw [dist_sq_expansion]
    unfold srcObj at H
    linarith

theorem distance_conjugate (wc : WeakCompactness H) (hne : d.NoTopEigen) (x : H) :
    distSq d.S x=q x-d.val ((2:ℝ) • x) := by
  rw [d.distance_src_conjugate,d.conjugates_equal wc hne]

theorem nearest_iff_max (wc : WeakCompactness H) (hne : d.NoTopEigen) {x z : H} :
    Nearest d.S x z ↔ z∈d.S ∧ d.MaxAt ((2:ℝ) • x) z := by
  constructor
  · intro hn
    have H : dist x z^2=distSq d.S x := by rw [hn.2]; rfl
    rw [dist_sq_expansion,d.distance_conjugate wc hne,d.val_optim wc] at H
    refine ⟨hn.1,d.S_subset_K hn.1,?_⟩
    intro w hw
    have H' := (d.optim_spec wc ((2:ℝ) • x)).2 w hw
    unfold obj at *
    rw [d.F_on_S hn.1]
    linarith
  · rintro ⟨hs,hm⟩
    have H : dist x z^2=distSq d.S x := by
      rw [dist_sq_expansion,d.distance_conjugate wc hne,d.val_eq_obj hm,obj,d.F_on_S hs]
      ring
    refine ⟨hs,?_⟩
    unfold distSq at H
    have h1 := dist_nonneg (x:=x) (y:=z)
    have h2 := infDist_nonneg (x:=x) (s:=d.S)
    nlinarith

theorem nearest_unique (wc : WeakCompactness H) (hne : d.NoTopEigen)
    {x z w : H} (hz : Nearest d.S x z) (hw : Nearest d.S x w) : z=w :=
  d.max_unique hne ((d.nearest_iff_max wc hne).mp hz).2
    ((d.nearest_iff_max wc hne).mp hw).2

theorem no_nearest_iff (wc : WeakCompactness H) (hne : d.NoTopEigen) (x : H) :
    (¬ ∃ z,Nearest d.S x z) ↔ quad d.A (d.optim wc ((2:ℝ) • x))<1 := by
  let z := d.optim wc ((2:ℝ) • x)
  have hz := d.optim_spec wc ((2:ℝ) • x)
  have hq : quad d.A z≤1 := hz.1
  constructor
  · intro h
    by_contra! h'
    have hS : z∈d.S := le_antisymm hq h'
    exact h ⟨z,(d.nearest_iff_max wc hne).mpr ⟨hS,hz⟩⟩
  · intro h
    rintro ⟨w,hw⟩
    obtain ⟨hs,hm⟩ := (d.nearest_iff_max wc hne).mp hw
    have hEq : z=w := d.max_unique hne hz hm
    have h' : quad d.A z=1 := by rw [hEq]; exact hs
    linarith

/-- The gap formula gives the first-order supporting inequality. -/
theorem max_first_order {p z w : H} (hz : d.MaxAt p z) (hw : w∈d.K) :
    ⟪p-(2:ℝ) • d.B z,w-z⟫≤0 := by
  have H := d.max_gap hz hw
  rw [quad_sub d.B d.B_symm] at H
  unfold obj F at H
  simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,quad] at *
  linarith

theorem stationary_max {p z : H} (hz : z∈d.K) (hp : p=(2:ℝ) • d.B z) :
    d.MaxAt p z := by
  refine ⟨hz,?_⟩
  intro w hw
  have H := d.B_nonneg (z-w)
  rw [quad_sub d.B d.B_symm] at H
  unfold obj F
  rw [hp]
  simp only [real_inner_smul_left,quad] at *
  linarith

/-- The strict quadratic inequality is exactly the topological interior
of the solid ellipsoid. -/
theorem interior_K : interior d.K={z | quad d.A z<1} := by
  apply le_antisymm
  · intro z hz
    have hK : z∈d.K := interior_subset hz
    have hq : quad d.A z≤1 := hK
    change quad d.A z<1
    by_contra! hbad
    have heq : quad d.A z=1 := le_antisymm hq hbad
    obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp isOpen_interior z hz
    let t := r/(2*(‖z‖+1))
    have ht : 0<t := by dsimp [t]; positivity
    let w := (1+t) • z
    have hdist : dist w z<r := by
      rw [dist_eq_norm,show w-z=t • z by dsimp [w]; rw [add_smul,one_smul]; abel]
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht]
      dsimp [t]
      have hden : 0 < 2*(‖z‖+1) := by positivity
      rw [div_mul_eq_mul_div]
      apply (div_lt_iff₀ hden).2
      nlinarith [mul_pos hr (show 0<‖z‖+1 by positivity)]
    have hw := interior_subset (hball hdist)
    have hQ : quad d.A w≤1 := hw
    rw [show w=(1+t) • z by rfl,quad_smul,heq,mul_one] at hQ
    nlinarith
  · have ho : IsOpen {z : H | quad d.A z<1} := isOpen_lt d.Qcontinuous continuous_const
    exact interior_maximal (fun z hz => (show quad d.A z<1 from hz).le) ho

/-- At an interior optimizer the first-order condition is exact stationarity.
No inverse of B or proximality assumption. -/
theorem interior_max_stationary {p z : H} (hz : d.MaxAt p z)
    (hi : quad d.A z<1) : p=(2:ℝ) • d.B z := by
  let v := p-(2:ℝ) • d.B z
  have hzI : z∈interior d.K := by rw [d.interior_K]; exact hi
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp isOpen_interior z hzI
  let t := r/(2*(‖v‖+1))
  have ht : 0<t := by dsimp [t]; positivity
  let w := z+t • v
  have hdist : dist w z<r := by
    rw [dist_eq_norm,show w-z=t • v by dsimp [w]; abel,norm_smul,Real.norm_eq_abs,abs_of_pos ht]
    dsimp [t]
    rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ (by positivity)).2
    nlinarith [mul_pos hr (show 0<‖v‖+1 by positivity)]
  have hw : w∈d.K := interior_subset (hball hdist)
  have H := d.max_first_order hz hw
  change ⟪v,w-z⟫≤0 at H
  rw [show w-z=t • v by dsimp [w]; abel,real_inner_smul_right,real_inner_self_eq_norm_sq] at H
  have hv : v=0 := by
    by_contra hne
    have hh : 0<t*‖v‖^2 := mul_pos ht (by positivity)
    linarith
  exact sub_eq_zero.mp hv

/-- Exact nonproximal locus B(int K) (B=I−A/M), in particular the
normalized statement in the pinned note. -/
theorem nonproximal_locus (wc : WeakCompactness H) (hne : d.NoTopEigen) :
    {x : H | ¬ ∃ z,Nearest d.S x z}=d.B '' interior d.K := by
  ext x
  constructor
  · intro hx
    have hi := (d.no_nearest_iff wc hne x).mp hx
    let z := d.optim wc ((2:ℝ) • x)
    have hstat := d.interior_max_stationary (d.optim_spec wc ((2:ℝ) • x)) hi
    have hB : d.B z=x := by
      have H := congrArg (fun w : H => (1/2:ℝ) • w) hstat
      simpa [smul_smul,show (1/2:ℝ)*2=1 by norm_num] using H.symm
    exact ⟨z,by rw [d.interior_K]; exact hi,hB⟩
  · rintro ⟨z,hz,rfl⟩
    have hi : quad d.A z<1 := by rwa [d.interior_K] at hz
    have hm := d.stationary_max (interior_subset hz) (p:=(2:ℝ) • d.B z) rfl
    have he := d.max_unique hne (d.optim_spec wc ((2:ℝ) • d.B z)) hm
    apply (d.no_nearest_iff wc hne _).mpr
    rwa [he]

end Data

#print axioms le_distSq
#print axioms Data.distance_src_conjugate
#print axioms Data.distance_conjugate
#print axioms Data.nearest_iff_max
#print axioms Data.nearest_unique
#print axioms Data.interior_K
#print axioms Data.nonproximal_locus
end JTZ
