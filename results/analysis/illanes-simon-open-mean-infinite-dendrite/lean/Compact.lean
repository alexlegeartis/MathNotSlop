import Metric
import Mathlib.Topology.Order
open Set Filter
open scoped Topology
namespace ISMean
noncomputable section

lemma prefix_eventually (a : Addr) (N : ℕ) :
    ∀ᶠ b in 𝓝 a, ∀ i<N,b i=a i := by
  induction N with
  | zero => exact Filter.Eventually.of_forall (by simp)
  | succ N ih =>
    have H : ∀ᶠ b : Addr in 𝓝 a, b N=a N :=
      (continuous_apply N).continuousAt ((isOpen_discrete {a N}).mem_nhds (Set.mem_singleton (a N)))
    filter_upwards [ih,H] with b hb hbN
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi|rfl
    · exact hb i hi
    · exact hbN

lemma qr_cont : Continuous qr := by
  rw [Metric.continuous_iff']
  intro x ε hε
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp h_lim (ε/4) (by linarith)
  have HN := hN N le_rfl
  rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr (h_lt_one N).le)] at HN
  have E₁ : ∀ᶠ y : Raw in 𝓝 x, ∀ i<N,y.1 i=x.1 i :=
    continuous_fst.continuousAt.eventually (prefix_eventually x.1 N)
  have E₂ : ∀ᶠ y : Raw in 𝓝 x, dist y.2 x.2<ε/2 :=
    Metric.continuousAt_iff'.mp continuous_snd.continuousAt _ (by linarith)
  filter_upwards [E₁,E₂] with y H₁ H₂
  have hp := prefix_dist H₁ x.2
  have hr := (radial_isometry y.1).dist_eq y.2 x.2
  have H := dist_triangle (q y.1 y.2) (q y.1 x.2) (q x.1 x.2)
  change dist (q y.1 y.2) (q x.1 x.2)<ε
  linarith

instance compactD : CompactSpace D := qr_surj.compactSpace qr_cont

#print axioms qr_cont
#print axioms compactD
end
end ISMean
