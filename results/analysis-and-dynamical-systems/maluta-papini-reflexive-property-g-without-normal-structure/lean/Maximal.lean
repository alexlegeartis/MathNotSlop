import Radii
import Mathlib.Order.Zorn
noncomputable section
open scoped BigOperators InnerProductSpace
open Set Filter Topology
namespace MP
variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Infinite I]
variable {e : I→H} (he : Orthonormal ℝ e)
include he
lemma chain_bound {D : ℝ} {S : Set (Set (H×ℝ))}
    (hS : ∀ C∈S,DiametralAt e C D)
    (hchain : IsChain (· ⊆ ·) S) (hne : S.Nonempty) :
    DiametralAt e (closure (⋃₀ S)) D := by
  let B := ⋃₀ S
  have hB : B.Nonempty := by
    obtain ⟨C,hC⟩ := hne
    obtain ⟨x,hx⟩ := (hS C hC).1
    exact ⟨x,Set.mem_sUnion.2 ⟨C,hC,hx⟩⟩
  have hconv : Convex ℝ B := by
    intro x hx y hy a b ha hb hab
    obtain ⟨C,hC,hx⟩ := Set.mem_sUnion.1 hx
    obtain ⟨E,hE,hy⟩ := Set.mem_sUnion.1 hy
    rcases hchain.total hC hE with h|h
    · exact Set.mem_sUnion.2 ⟨E,hE,(hS E hE).2.2.1 (h hx) hy ha hb hab⟩
    · exact Set.mem_sUnion.2 ⟨C,hC,(hS C hC).2.2.1 hx (h hy) ha hb hab⟩
  have hdiam : ∀ a∈B,∀ b∈B,N e (a-b) ≤ D := by
    intro x hx y hy
    obtain ⟨C,hC,hx⟩ := Set.mem_sUnion.1 hx
    obtain ⟨E,hE,hy⟩ := Set.mem_sUnion.1 hy
    rcases hchain.total hC hE with h|h
    · exact (hS E hE).2.2.2.1 x (h hx) y hy
    · exact (hS C hC).2.2.2.1 x hx y (h hy)
  refine ⟨hB.mono subset_closure,isClosed_closure,hconv.closure,?_,?_⟩
  · intro a ha b hb
    have ha' : a ∈ Hull B := closure_mono (subset_convexHull ℝ B) ha
    have hb' : b ∈ Hull B := closure_mono (subset_convexHull ℝ B) hb
    exact Hull_diam he hdiam ha' hb'
  · intro p hp r hr
    have hε : 0 < (D-r)/12 := by linarith
    obtain ⟨x,hx,hxB⟩ := (mem_closure_iff_nhds.mp hp) (Metric.ball p ((D-r)/12)) (Metric.ball_mem_nhds p hε)
    obtain ⟨C,hC,hxC⟩ := Set.mem_sUnion.1 hxB
    obtain ⟨a,ha,haa⟩ := (hS C hC).2.2.2.2 x hxC ((r+D)/2) (by linarith)
    refine ⟨a,subset_closure (Set.mem_sUnion.2 ⟨C,hC,ha⟩),?_⟩
    have H := N_add he (a-p) (p-x)
    rw [sub_add_sub_cancel] at H
    have hN := N_upper he (p-x)
    have hdist : ‖p-x‖ < (D-r)/12 := by
      simpa [Metric.mem_ball,dist_eq_norm,norm_sub_rev] using hx
    linarith
lemma maximal_diametral {C : Set (H×ℝ)} {D : ℝ} (hC : DiametralAt e C D) :
    ∃ B, C⊆B ∧ Maximal (fun A => DiametralAt e A D) B := by
  apply zorn_subset_nonempty {A | DiametralAt e A D} _ C hC
  intro S hS hchain hne
  refine ⟨closure (⋃₀ S),chain_bound he (fun A hA => hS hA) hchain hne,?_⟩
  intro A hA x hx
  exact subset_closure (Set.mem_sUnion.2 ⟨A,hA,hx⟩)
lemma maximal_not_complete (wc : WeakCompactness H) :
    ∃ B : Set (H×ℝ), Cspike e⊆B ∧ Maximal (fun A => DiametralAt e A 1) B ∧ ¬ CompleteAt e B 1 := by
  obtain ⟨B,hB,hmax⟩ := maximal_diametral he (Cspike_diametral he)
  exact ⟨B,hB,hmax,no_complete_diametral he wc (by norm_num) hmax.prop⟩
end MP
