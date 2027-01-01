import PAnalytic
import PLimits
import Zeros
import Mathlib.Analysis.Calculus.LocalExtr.Basic
open Real Set Filter
open scoped Classical Topology
namespace Seiffert
noncomputable section

def stationaryPairs : Set (ℝ×ℝ) :=
    {p | p.1∈Ioo 0 1 ∧ 0<p.2 ∧ p.2≤cutoff ∧ M p.2 p.1=lowerG p.1 ∧ deriv (M p.2) p.1=deriv lowerG p.1}

theorem s_deriv_nonzero : ∃ t∈Ioo (0:ℝ) 1, deriv sOrder t≠0 := by
  have h := s_limit_zero.eventually (lt_mem_nhds cutoff_bounds.2)
  have he : ∀ᶠ t:ℝ in 𝓝[>] (0:ℝ), t∈Ioo 0 (1/2) := by
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))] with t ht ht'
    exact ⟨ht,ht'⟩
  obtain ⟨x,hx,hx'⟩ := (he.and h).exists
  have hsub : Icc x (1/2:ℝ)⊆Ioo (0:ℝ) 1 := fun z hz => ⟨lt_of_lt_of_le hx.1 hz.1,lt_of_le_of_lt hz.2 (by norm_num)⟩
  have hc : ContinuousOn sOrder (Icc x (1/2:ℝ)) := fun z hz => (s_cont (hsub hz)).continuousWithinAt
  have hd : DifferentiableOn ℝ sOrder (Ioo x (1/2:ℝ)) := fun z hz => (s_analytic (hsub ⟨hz.1.le,hz.2.le⟩)).differentiableAt.differentiableWithinAt
  obtain ⟨z,hz,hD⟩ := exists_deriv_eq_slope sOrder hx.2 hc hd
  have hneq : sOrder (1/2)≠sOrder x := (lt_trans cutoff_bounds.1 hx').ne
  exact ⟨z,hsub ⟨hz.1.le,hz.2.le⟩,by rw [hD]; exact div_ne_zero (sub_ne_zero.mpr hneq) (sub_pos.mpr hx.2).ne'⟩

theorem stationaryPairs_finite : stationaryPairs.Finite := by
  have ha : AnalyticOnNhd ℝ (deriv sOrder) (Ioo (0:ℝ) 1) := fun t ht => (s_analytic ht).deriv
  have hk := Stationary.finite_zeros ha (convex_Ioo (0:ℝ) 1).isPreconnected s_deriv_nonzero Kset_compact (fun t ht=>ht.1)
  have hi := hk.image (fun t:ℝ => (t,sOrder t))
  apply hi.subset
  intro p hp
  have hs : p.2=sOrder p.1 := s_eq_of_eq hp.1 hp.2.2.2.1
  refine ⟨p.1,⟨⟨hp.1,?_⟩,?_⟩,?_⟩
  · -- sublevel condition
    exact hs ▸ hp.2.2.1
  · apply (stationary_iff hp.1).1
    rw [←hs]; exact hp.2.2.2.2
  · exact Prod.ext rfl hs.symm

theorem P_order_comparison {r t:ℝ} (ht:t∈Ioo (0:ℝ) 1) :
    (1+M r t)/2<P t ↔ r<sOrder t := by
  have H : M r t < M (sOrder t) t ↔ r < sOrder t := (M_order_strict ht.1 ht.2).lt_iff_lt
  rw [(s_spec ht).2,lowerG] at H
  rw [←H]
  constructor <;> intro hh <;> linarith

theorem P_threshold_exists :
    ∃ θ:ℝ, 0<θ ∧ θ<1/3 ∧ IsLeast (Prod.snd '' stationaryPairs) θ ∧
      (∀ r:ℝ,(∀ t∈Ioo (0:ℝ) 1,(1+M r t)/2<P t) ↔ r<θ) ∧
      (∃ t∈Ioo (0:ℝ) 1,(1+M θ t)/2=P t) := by
  obtain ⟨t,ht,hm⟩ := s_minimum
  let θ:=sOrder t
  have ht0 : t∈Ioo (0:ℝ) 1 := ht.1
  have hθ0 : 0<θ := (s_spec ht0).1.1
  have hθ1 : θ<1/3 := lt_of_le_of_lt ht.2 cutoff_bounds.2
  have hmin : IsLocalMin sOrder t := by
    filter_upwards [Ioo_mem_nhds ht0.1 ht0.2] with z hz
    exact hm z hz
  have hd := hmin.deriv_eq_zero
  have hstat := (stationary_iff ht0).2 hd
  have hpair : (t,θ)∈stationaryPairs := ⟨ht0,hθ0,ht.2,(s_spec ht0).2,hstat⟩
  refine ⟨θ,hθ0,hθ1,⟨⟨(t,θ),hpair,rfl⟩,?_⟩,?_ ,?_⟩
  · rintro r ⟨p,hp,rfl⟩
    have he := s_eq_of_eq hp.1 hp.2.2.2.1
    rw [he]; exact hm p.1 hp.1
  · intro r
    constructor
    · intro H; exact (P_order_comparison ht0).1 (H t ht0)
    · intro hr u hu
      exact (P_order_comparison hu).2 (hr.trans_le (hm u hu))
  · refine ⟨t,ht0,?_⟩
    have H := (s_spec ht0).2
    unfold lowerG at H
    dsimp [θ]; linarith

theorem P_proposed_false : ¬ (∀ t∈Ioo (0:ℝ) 1,(1+M rP t)/2<P t) := by
  obtain ⟨θ,h0,h1,hm,H,hc⟩ := P_threshold_exists
  intro Hbad
  have hh := (H rP).1 Hbad
  linarith [rP_bounds.1]

theorem P_one_third_false : ¬ (∀ t∈Ioo (0:ℝ) 1,(1+M (1/3) t)/2<P t) := by
  intro H
  have hh := H (1/2) (by norm_num)
  have ha := anchor
  unfold lowerG at ha
  linarith [ha]

end
end Seiffert
