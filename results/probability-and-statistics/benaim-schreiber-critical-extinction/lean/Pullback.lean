import Perron
open scoped BigOperators ENNReal Topology Matrix
open MeasureTheory Filter Set Function Matrix Finset
namespace BS
noncomputable section
/-- The actual set of subsequential limits, as a filter cluster set. -/
def omegaLim {X : Type*} [TopologicalSpace X] (u : ℕ→X) : Set X :=
  {y|MapClusterPt y atTop u}
section Topology
variable {X Y : Type*} [TopologicalSpace X] [FirstCountableTopology X] [T2Space X]
  [TopologicalSpace Y] [FirstCountableTopology Y] [T2Space Y]
theorem omega_closed (u : ℕ→X) : IsClosed (omegaLim u) :=
  isClosed_setOfPred_clusterPt
theorem omega_nonempty_compact {u : ℕ→X} {C : Set X} (hC : IsCompact C) (hU : ∀ n,u n∈C) :
    (omegaLim u).Nonempty ∧ IsCompact (omegaLim u) ∧ omegaLim u⊆C := by
  have hmem : ∀ᶠ n in atTop,u n∈C := Eventually.of_forall hU
  have hsub : omegaLim u⊆C := fun y hy=>hC.isClosed.mem_of_mapClusterPt hy hmem
  obtain ⟨y,hy,hc⟩ := hC.exists_mapClusterPt (tendsto_principal.mpr hmem)
  exact ⟨⟨y,hc⟩,hC.of_isClosed_subset (omega_closed u) hsub,hsub⟩
theorem omega_shift (u : ℕ→X) (k : ℕ) :
    omegaLim (fun n=>u (n+k))=omegaLim u := by
  ext y
  change ClusterPt y (map (u ∘ (fun n : ℕ=>n+k)) atTop) ↔ ClusterPt y (map u atTop)
  rw [← Filter.map_map,map_add_atTop_eq_nat]
/-- Continuous maps carry the compact sequential limit sets exactly onto
one another, without any monotonicity. -/
theorem omega_image {u : ℕ→X} {C : Set X} {f : X→Y} (hC : IsCompact C)
    (hU : ∀ n,u n∈C) (hf : ContinuousOn f C) : omegaLim (f∘u)=f '' omegaLim u := by
  have hmem : ∀ᶠ n in atTop,u n∈C := Eventually.of_forall hU
  have hmap : map u atTop≤𝓟 C := tendsto_principal.mpr hmem
  apply le_antisymm
  · intro z hz
    obtain ⟨φ,hφ,hzφ⟩ := (show MapClusterPt z atTop (f∘u) from hz).tendsto_subseq
    obtain ⟨y,hy,ψ,hψ,hu⟩ := hC.tendsto_subseq (x:=u∘φ) (fun n=>hU (φ n))
    have hcomp : Tendsto (φ∘ψ) atTop atTop := hφ.tendsto_atTop.comp hψ.tendsto_atTop
    have hu' : Tendsto (u∘(φ∘ψ)) atTop (𝓝 y) := hu
    have hyK : y∈omegaLim u := MapClusterPt.of_comp hcomp hu'.mapClusterPt
    have hwithin : Tendsto (u∘(φ∘ψ)) atTop (𝓝[C] y) :=
      tendsto_inf.2 ⟨hu',tendsto_principal.mpr (Eventually.of_forall fun n=>hU (φ (ψ n)))⟩
    have hfy : Tendsto (f∘u∘(φ∘ψ)) atTop (𝓝 (f y)) := (show Tendsto f (𝓝[C] y) (𝓝 (f y)) from hf y hy).comp hwithin
    have hzz : Tendsto (f∘u∘(φ∘ψ)) atTop (𝓝 z) := hzφ.comp hψ.tendsto_atTop
    exact ⟨y,hyK,tendsto_nhds_unique hfy hzz⟩
  · rintro z ⟨y,hy,rfl⟩
    have hyC := hC.isClosed.mem_of_mapClusterPt (show MapClusterPt y atTop u from hy) hmem
    apply MapClusterPt.tendsto_comp' _ hy
    exact (show Tendsto f (𝓝[C] y) (𝓝 (f y)) from hf y hyC).mono_left (le_inf inf_le_left (inf_le_right.trans hmap))
end Topology
variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [MeasurableSpace Ω]
def cone : Set (Vec ι) := {x|NN x}
theorem cone_closed : IsClosed (cone (ι:=ι)) := by
  rw [show cone (ι:=ι)=⋂ i,{x : Vec ι|0≤x i} by ext x; simp [cone,NN]]
  exact isClosed_iInter fun i=>isClosed_le continuous_const (continuous_apply i)
theorem compact_container (u : ℕ→Vec ι) (hU : ∀n,NN (u n)) (hB : ∃R:ℝ,∀n,‖u n‖≤R) :
    ∃ C : Set (Vec ι),IsCompact C ∧ C⊆cone ∧ ∀n,u n∈C := by
  obtain ⟨R,hR⟩ := hB
  refine ⟨Metric.closedBall 0 R ∩ cone,(isCompact_closedBall 0 R).inter_right cone_closed,inter_subset_right,?_⟩
  intro n
  exact ⟨by simpa [Metric.mem_closedBall,dist_eq_norm] using hR n,hU n⟩
theorem dot_continuous (w : Vec ι) : Continuous (dot w) := by
  unfold dot
  exact continuous_finset_sum _ fun i _=>continuous_const.mul (continuous_apply i)
def Mval (u : ℕ→Vec ι) (w : Vec ι) : ℝ := limsup (fun n=>dot w (u n)) atTop
/-- The measurable scalar limsup is precisely the attained maximum on the
compact pullback limit set, so no measurable selection of the maximizer is
required in the stochastic argument. -/
theorem Mval_max (u : ℕ→Vec ι) (w : Vec ι) (hU : ∀n,NN (u n)) (hB : ∃R:ℝ,∀n,‖u n‖≤R) :
    ∃ y∈omegaLim u,dot w y=Mval u w ∧ ∀ z∈omegaLim u,dot w z≤Mval u w := by
  obtain ⟨C,hC,hcone,huc⟩ := compact_container u hU hB
  have hD := hC.image (dot_continuous w)
  obtain ⟨a,ha⟩ := hD.bddBelow
  obtain ⟨b,hb⟩ := hD.bddAbove
  have hlow : ∀ᶠ n in atTop,a≤dot w (u n) := Eventually.of_forall fun n=>ha ⟨u n,huc n,rfl⟩
  have hhigh : IsBoundedUnder (·≤·) atTop (fun n=>dot w (u n)) := by
    refine ⟨b,?_⟩
    change ∀ᶠ n : ℕ in atTop,dot w (u n)≤b
    exact Eventually.of_forall fun n=>hb ⟨u n,huc n,rfl⟩
  have hmax := isGreatest_mapClusterPt_limsup (isCoboundedUnder_le_of_eventually_le _ hlow) hhigh
  have he := omega_image hC huc (dot_continuous w).continuousOn
  have hm : Mval u w∈omegaLim (dot w∘u) := hmax.1
  rw [he] at hm
  obtain ⟨y,hy,heq⟩ := hm
  refine ⟨y,hy,heq,?_⟩
  intro z hz
  have hh : dot w z∈omegaLim (dot w∘u) := by rw [he]; exact ⟨z,hz,rfl⟩
  exact hmax.2 hh
theorem omega_in_cone (u : ℕ→Vec ι) (hU : ∀n,NN (u n)) :
    ∀ y∈omegaLim u,NN y := by
  intro y hy
  exact cone_closed.mem_of_mapClusterPt (show MapClusterPt y atTop u from hy)
    (Eventually.of_forall hU)
theorem Mval_nonneg (u : ℕ→Vec ι) (w : Vec ι) (hw : NN w)
    (hU : ∀n,NN (u n)) (hB : ∃R:ℝ,∀n,‖u n‖≤R) : 0≤Mval u w := by
  obtain ⟨y,hy,heq,_⟩ := Mval_max u w hU hB
  rw [← heq]
  exact dot_nn hw (omega_in_cone u hU y hy)
theorem Mval_zero_tendsto (u : ℕ→Vec ι) (w : Vec ι) (hw : PP w)
    (hU : ∀n,NN (u n)) (hB : ∃R:ℝ,∀n,‖u n‖≤R) (h0 : Mval u w=0) :
    Tendsto u atTop (𝓝 0) := by
  obtain ⟨C,hC,hcone,huc⟩ := compact_container u hU hB
  obtain ⟨y,hy,heq,hmax⟩ := Mval_max u w hU hB
  apply hC.tendsto_nhds_of_unique_mapClusterPt (Eventually.of_forall huc)
  intro z hz hcl
  by_contra hn
  have hp := dot_positive hw (hcone hz) hn
  have hl := hmax z hcl
  rw [h0] at hl
  linarith
theorem traj_continuous (T : Ω→Ω) (A : Ω→Vec ι→Mat ι)
    (hA : ∀ω x,NN x→MNN (A ω x))
    (hf : ∀ω,ContinuousOn (pop A ω) (cone (ι:=ι))) (n : ℕ) (ω : Ω) :
    ContinuousOn (traj T A n ω) cone := by
  induction n generalizing ω with
  | zero=>exact continuous_id.continuousOn
  | succ n ih =>
    exact (ih (T ω)).comp (hf ω) (fun x hx=>mulVec_nn (hA ω x hx) hx)
theorem pull_shift_iter (T : Ω ≃ᵐ Ω) (A : Ω→Vec ι→Mat ι) (x : Vec ι)
    (n m : ℕ) (ω : Ω) :
    pull T A x (n+m) (T^[m] ω)=traj T A m ω (pull T A x n ω) := by
  induction m with
  | zero=>rfl
  | succ m ih => rw [Nat.add_succ,Function.iterate_succ_apply',pull_succ_shift,ih,traj_tail]
theorem pull_omega_invariant (T : Ω ≃ᵐ Ω) (A : Ω→Vec ι→Mat ι) (x : Vec ι) (hx : NN x)
    (hA : ∀ω x,NN x→MNN (A ω x))
    (hf : ∀ω,ContinuousOn (pop A ω) (cone (ι:=ι)))
    (ω : Ω) (m : ℕ) (hB : ∃R:ℝ,∀n,‖pull T A x n ω‖≤R) :
    omegaLim (fun n=>pull T A x n (T^[m] ω))=traj T A m ω '' omegaLim (fun n=>pull T A x n ω) := by
  have hu : ∀n,NN (pull T A x n ω) := fun n=>traj_nn T A hA n _ x hx
  obtain ⟨C,hC,hcone,huc⟩ := compact_container (fun n=>pull T A x n ω) hu hB
  have he := omega_image hC huc ((traj_continuous T A hA hf m ω).mono hcone)
  rw [← omega_shift (fun n=>pull T A x n (T^[m] ω)) m]
  have hEq : (fun n=>pull T A x (n+m) (T^[m] ω))=
      traj T A m ω∘(fun n=>pull T A x n ω) := by funext n; exact pull_shift_iter T A x n m ω
  rw [hEq,he]
/-- From A3, every nonzero point of the actual invariant compact pullback
limit set is strictly positive, not merely nonnegative. -/
theorem pull_omega_positive (μ : Measure Ω) (T : Ω ≃ᵐ Ω) (hT : MeasurePreserving T μ μ)
    (A : Ω→Vec ι→Mat ι) (x : Vec ι) (hx : NN x)
    (hA : ∀ω x,NN x→MNN (A ω x))
    (hf : ∀ω,ContinuousOn (pop A ω) (cone (ι:=ι))) (hp : A3 μ T A)
    (hb : ∀ᵐω ∂μ,∃R:ℝ,∀n,‖pull T A x n ω‖≤R) :
    ∀ᵐω ∂μ,∀ y∈omegaLim (fun n=>pull T A x n ω),y≠0→PP y := by
  obtain ⟨N,hN,hp⟩ := hp
  have hs := (hT.symm T).iterate N
  filter_upwards [hs.quasiMeasurePreserving.ae hp,hs.quasiMeasurePreserving.ae hb] with ω hpω hbω
  intro y hy hn
  let ω0 := T.symm^[N] ω
  have he := pull_omega_invariant T A x hx hA hf ω0 N hbω
  -- use inverse-iterate identity, retaining the actual preimage in the product
  rw [show T^[N] ω0=ω by exact inverse_iterate T N ω] at he
  rw [he] at hy
  obtain ⟨z,hz,heq⟩ := hy
  have hz0 : z≠0 := by
    intro hz0
    subst z
    rw [traj_zero] at heq
    exact hn heq.symm
  have hzNN := omega_in_cone (fun n=>pull T A x n ω0) (fun n=>traj_nn T A hA n _ _ hx) z hz
  have hpp := hpω N le_rfl z hzNN
  rw [← heq,traj_prod]
  exact mulVec_pp hpp hzNN hz0
end
end BS
