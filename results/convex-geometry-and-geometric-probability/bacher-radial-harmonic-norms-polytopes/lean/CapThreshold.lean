import PlanePolygon
open scoped BigOperators Real InnerProductSpace
open Set Function Bornology
namespace Bacher
noncomputable section

/-- A common strict bound for finitely many real values strictly below r. -/
theorem finite_upper {ι : Type*} [Fintype ι] (f : ι→ℝ) (r : ℝ) (hr : 1<r)
    (hf : ∀i,f i<r) : ∃ t,1<t ∧ t<r ∧ ∀i,f i<t := by
  classical
  have H (S : Finset ι) : ∃t,1<t ∧ t<r ∧ ∀i∈S,f i<t := by
    induction S using Finset.induction_on with
    | empty => exact ⟨(1+r)/2,by linarith,by linarith,by simp⟩
    | @insert i S hn ih =>
      obtain ⟨u,hu,hur,huS⟩ := ih
      have hm : max u (f i)<r := max_lt hur (hf i)
      let t := (max u (f i)+r)/2
      have hut : u<t := by dsimp [t]; linarith [le_max_left u (f i)]
      refine ⟨t,hu.trans hut,by dsimp [t]; linarith,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with h|h
      · subst j; dsimp [t]; linarith [le_max_right u (f i)]
      · exact (huS _ h).trans hut
  obtain ⟨t,h1,ht,hall⟩ := H Finset.univ
  exact ⟨t,h1,ht,fun i=>hall i (Finset.mem_univ _)⟩

/-- Modified geometric route: choose the clipping threshold close enough
to the common support maximum so no point of the original polygon is in
two closed caps. This replaces the angular-wedge argument. -/
theorem exists_threshold {n : ℕ} (hn : 2<n) (he : Even n) :
    ∃t,1<t ∧ t<radius n ∧ ∀i j : Fin n,i≠j→∀z∈planeBase n,
      ¬(t≤⟪middle n (i.val:ℤ),z⟫_ℝ ∧ t≤⟪middle n (j.val:ℤ),z⟫_ℝ) := by
  classical
  have hpair (p : Fin n×Fin n) : ∃u, u<radius n ∧ ∀z∈planeBase n,p.1≠p.2→
      min ⟪middle n (p.1.val:ℤ),z⟫_ℝ ⟪middle n (p.2.val:ℤ),z⟫_ℝ≤u := by
    by_cases h : p.1=p.2
    · exact ⟨1,radius_gt_one hn,fun _ _ hne=>(hne h).elim⟩
    · let f : ℂ→ℝ := fun z=>min ⟪middle n (p.1.val:ℤ),z⟫_ℝ ⟪middle n (p.2.val:ℤ),z⟫_ℝ
      obtain ⟨z,hz,hmax⟩ := (base_compact hn he).exists_isMaxOn (base_nonempty n)
        ((continuous_const.inner continuous_id).min (continuous_const.inner continuous_id)).continuousOn (f:=f)
      refine ⟨f z,?_ ,fun x hx _=>hmax hx⟩
      have h1 := middle_support_bound hn hz (p.1.val:ℤ)
      have h2 := middle_support_bound hn hz (p.2.val:ℤ)
      have hle : f z≤radius n := (min_le_left _ _).trans h1
      refine lt_of_le_of_ne hle ?_
      intro hh
      have he1 : ⟪middle n (p.1.val:ℤ),z⟫_ℝ=radius n := le_antisymm h1 (hh ▸ min_le_left _ _)
      have he2 : ⟪middle n (p.2.val:ℤ),z⟫_ℝ=radius n := le_antisymm h2 (hh ▸ min_le_right _ _)
      have hV := (middle_support_unique hn hz _ he1).symm.trans (middle_support_unique hn hz _ he2)
      apply h
      apply middle_fin_injective (by omega : 0<n)
      change radius n•middle n (p.1.val:ℤ)=radius n•middle n (p.2.val:ℤ) at hV
      have H := congrArg (fun z : ℂ=>(radius n)⁻¹•z) hV
      simpa only [smul_smul,inv_mul_cancel₀ (show radius n≠0 by linarith [radius_gt_one hn]),one_smul] using H
  choose u hu hU using hpair
  obtain ⟨t,ht,htR,hall⟩ := finite_upper u (radius n) (radius_gt_one hn) hu
  refine ⟨t,ht,htR,fun i j hne z hz hboth=>?_⟩
  have H := hU (i,j) z hz hne
  have H' := hall (i,j)
  exact (not_lt_of_ge (le_trans (le_min hboth.1 hboth.2) H)) H'

structure Threshold (n : ℕ) where
  t : ℝ
  gt_one : 1<t
  lt_radius : t<radius n
  separated : ∀i j : Fin n,i≠j→∀z∈planeBase n,
    ¬(t≤⟪middle n (i.val:ℤ),z⟫_ℝ ∧ t≤⟪middle n (j.val:ℤ),z⟫_ℝ)

def threshold {n : ℕ} (hn : 2<n) (he : Even n) : Threshold n :=
  ⟨Classical.choose (exists_threshold hn he),(Classical.choose_spec (exists_threshold hn he)).1,
    (Classical.choose_spec (exists_threshold hn he)).2.1,(Classical.choose_spec (exists_threshold hn he)).2.2⟩

/-- A genuine new facet has a strict single active midpoint constraint. -/
theorem middle_witness {n : ℕ} (hn : 2<n) (T : Threshold n) (i : Fin n) :
    (∀j : Fin n,⟪normal n (j.val:ℤ),T.t•middle n (i.val:ℤ)⟫_ℝ<1) ∧
    ⟪middle n (i.val:ℤ),T.t•middle n (i.val:ℤ)⟫_ℝ=T.t ∧
    ∀j : Fin n,j≠i→⟪middle n (j.val:ℤ),T.t•middle n (i.val:ℤ)⟫_ℝ<T.t := by
  have htpos : 0<T.t := zero_lt_one.trans T.gt_one
  have hnorm (j : Fin n) : ⟪normal n (j.val:ℤ),T.t•middle n (i.val:ℤ)⟫_ℝ<1 := by
    rw [real_inner_smul_right,real_inner_comm]
    calc
      _≤T.t*Real.cos (θ n) := mul_le_mul_of_nonneg_left (n_inner_w_bound hn i.val j.val) htpos.le
      _<radius n*Real.cos (θ n) := mul_lt_mul_of_pos_right T.lt_radius (theta_cos_pos hn)
      _=1 := radius_mul_cos hn
  have hv : T.t•middle n (i.val:ℤ)∈planeBase n := fun j=>(hnorm j).le
  have hEq : ⟪middle n (i.val:ℤ),T.t•middle n (i.val:ℤ)⟫_ℝ=T.t := by
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq,middle_norm]; ring
  refine ⟨hnorm,hEq,?_⟩
  intro j hne
  by_contra! hge
  exact T.separated i j hne.symm _ hv ⟨hEq.ge,hge⟩
end
end Bacher
