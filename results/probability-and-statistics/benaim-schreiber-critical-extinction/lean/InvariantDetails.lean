import RandomCompact
open scoped BigOperators ENNReal Topology Matrix
open MeasureTheory Filter Set Function Matrix Finset
namespace BS
noncomputable section
variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι] [Nonempty ι]
/-- Literal nonvanishing sentence in the pinned proof: no nonzero orbit
can become zero under the source block-positivity assumption. -/
theorem traj_ne_zero (T : Ω→Ω) (A : Ω→Vec ι→Mat ι) (e : Ω) (N : ℕ)
    (hp : ∀n≥N,∀x,NN x→MPP (nonlinearProd T A n e x))
    (x : Vec ι) (hx : NN x) (hx0 : x≠0) (k : ℕ) : traj T A k e x≠0 := by
  intro hk
  have hz : ∀m : ℕ,traj T A (k+m) e x=0 := by
    intro m; induction m with
    | zero=>simpa using hk
    | succ m ih=>rw [Nat.add_succ,traj_tail,ih,pop_zero]
  have hpos : PP (traj T A (k+N) e x) := by
    rw [traj_prod]
    exact mulVec_pp (hp (k+N) (by omega) x hx) hx hx0
  rw [hz N] at hpos
  have hh := hpos (Classical.choice (inferInstance : Nonempty ι))
  simp at hh

theorem pullback_hit_measurable (T : Ω ≃ᵐ Ω) (A : Ω→Vec ι→Mat ι) (hm : BorelMat A) (x : Vec ι)
    (U : Set (Vec ι)) (hU : IsOpen U) :
    MeasurableSet {e | (omegaLim (fun n=>pull T A x n e) ∩ U).Nonempty} :=
  omega_hit_measurable (fun n=>pull T A x n) (fun n=>pull_measurable T A hm x n) U hU

theorem pullback_zeroSet_measurable (T : Ω ≃ᵐ Ω) (A : Ω→Vec ι→Mat ι)
    (hm : BorelMat A) (x : Vec ι) :
    MeasurableSet {e | omegaLim (fun n=>pull T A x n e) = {0}} := by
  let K := fun e=>omegaLim (fun n=>pull T A x n e)
  have hn := pullback_hit_measurable T A hm x univ isOpen_univ
  have hc := (pullback_hit_measurable T A hm x ({0}ᶜ) isClosed_singleton.isOpen_compl).compl
  have heq : {e | K e={0}}={e | (K e∩univ).Nonempty}∩{e | (K e∩{0}ᶜ).Nonempty}ᶜ := by
    ext e
    simp only [mem_setOf_eq,mem_inter_iff,mem_compl_iff,inter_univ]
    constructor
    · intro he; simp [he]
    · rintro ⟨⟨y,hy⟩,h⟩
      have hsub : K e⊆{0} := by
        intro z hz
        by_contra hn
        exact h ⟨z,hz,hn⟩
      have hy0 : y=0 := hsub hy
      subst y
      exact le_antisymm hsub (singleton_subset_iff.mpr hy)
  change MeasurableSet {e | K e={0}}
  rw [heq]
  exact hn.inter hc

theorem pullback_zeroSet_invariant (μ : Measure Ω) (T : Ω ≃ᵐ Ω) (hT : MeasurePreserving T μ μ)
    (A : Ω→Vec ι→Mat ι) (hA : ∀e x,NN x→MNN (A e x))
    (hf : ∀e,ContinuousOn (pop A e) (cone (ι:=ι))) (hprim : A3 μ T A)
    (x : Vec ι) (hx : NN x) (hb : ∀ᵐω ∂μ,∃R:ℝ,∀n,‖pull T A x n ω‖≤R) :
    ∀ᵐ e ∂μ,omegaLim (fun n=>pull T A x n (T e))={0} ↔ omegaLim (fun n=>pull T A x n e)={0} := by
  obtain ⟨N,hN,hp⟩ := hprim
  filter_upwards [hp,hb] with e hpe hbe
  have heq := pull_omega_invariant T A x hx hA hf e 1 hbe
  change omegaLim (fun n=>pull T A x n (T e)) = (traj T A 1 e) '' omegaLim (fun n=>pull T A x n e) at heq
  rw [heq]
  constructor
  · intro hm
    let K := omegaLim (fun n=>pull T A x n e)
    have hsub : K⊆{0} := by
      intro y hy
      by_contra hy0
      have hn : y≠0 := by simpa using hy0
      have hyNN := omega_in_cone (fun n=>pull T A x n e) (fun n=>traj_nn T A hA n _ _ hx) y hy
      have hmem : traj T A 1 e y ∈ (traj T A 1 e) '' K := ⟨y,hy,rfl⟩
      rw [hm] at hmem
      exact traj_ne_zero T A e N hpe y hyNN hn 1 (by simpa using hmem)
    obtain ⟨C,hC,_,hU⟩ := compact_container (fun n=>pull T A x n e) (fun n=>traj_nn T A hA n _ _ hx) hbe
    obtain ⟨⟨y,hy⟩,_,_⟩ := omega_nonempty_compact hC hU
    have hy0 : y=0 := hsub hy
    subst y
    exact le_antisymm hsub (singleton_subset_iff.mpr hy)
  · intro h
    rw [h,image_singleton,traj_zero]
end
end BS
