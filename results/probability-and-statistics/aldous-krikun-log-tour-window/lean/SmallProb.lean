import Prob
import SmallGrid
import Mathlib.Data.List.FinRange
open Set Filter Topology MeasureTheory Metric
open scoped BigOperators
namespace AK
noncomputable section
variable {d : ℕ} [MeasurableSpace (Config d)]
variable (μ : Measure (Config d)) [IsProbabilityMeasure μ]
/-- The classical first-moment open-path estimate (Aldous–Krikun §3.3)
    and exact unit-intensity Poisson void probability for Euclidean balls. -/
structure MomentData (K v : ℝ) : Prop where
  Kpos : 0<K
  vpos : 0<v
  open_bound : ∀ m : ℕ, ∀ a : ℝ, 0<a → openP μ a m ≤ (K*a^d)^m
  occ_prob : ∀ z : Point d, ∀ r : ℝ, 0<r →
    μ.real (OccEvent (closedBall z r))=1-Real.exp (-v*r^d)
lemma p_upper_small {K v : ℝ} (hM : MomentData μ K v) (m : ℕ) {a : ℝ} (ha : 0<a) :
    p μ m a≤(K*a^d)^m := by
  apply le_trans _ (hM.open_bound m a ha)
  exact measureReal_mono (fun _ hs => anchor_open hs)
lemma p_lower_small {K v : ℝ} (hPPP : PPPBasic μ) (hM : MomentData μ K v)
    (hd : 1≤d) (m : ℕ) {a : ℝ} (ha : 0<a) :
    (1-Real.exp (-v*(a/32)^d))^m≤p μ m a := by
  classical
  obtain ⟨z,hdis,hroute⟩ := small_grid hd m ha
  let B := fun i : Fin m => closedBall (z i) (a/32)
  have he (i) : (restrictC (B i)) ⁻¹' OccEvent (B i) = OccEvent (B i) := occ_restrict _
  have hprod := hPPP.indep m B (fun i => OccEvent (B i)) (fun _ => isClosed_closedBall.measurableSet)
    hdis (fun i => hPPP.occ_meas (B i) isClosed_closedBall.measurableSet)
  have hval : μ.real (⋂ i, OccEvent (B i))=(1-Real.exp (-v*(a/32)^d))^m := by
    simpa only [he,B,hM.occ_prob _ _ (by positivity : 0<a/32),Finset.prod_const,Finset.card_univ,Fintype.card_fin] using hprod
  rw [← hval]
  apply measureReal_mono (h₂:=measure_ne_top μ _)
  intro S hS
  have H (i : Fin m) : (S∩B i).Nonempty := Set.mem_iInter.mp hS i
  choose x hx using H
  have hxin : ∀ i, x i∈S := fun i => (hx i).1
  have hxb : ∀ i, x i∈B i := fun i => (hx i).2
  have hinj : Function.Injective x := by
    intro i j hh
    by_contra hn
    exact Set.disjoint_left.mp (hdis hn) (hxb i) (by rw [hh]; exact hxb j)
  refine ⟨List.ofFn x,⟨by simp,List.nodup_ofFn_ofInjective hinj,?_⟩,hroute x (fun i => mem_closedBall.mp (hxb i))⟩
  intro u hu
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hu
  exact hxin i
lemma p_pos {K v : ℝ} (hPPP : PPPBasic μ) (hM : MomentData μ K v)
    (hd : 1≤d) (m : ℕ) {a : ℝ} (ha : 0<a) : 0<p μ m a := by
  apply lt_of_lt_of_le _ (p_lower_small μ hPPP hM hd m ha)
  apply pow_pos
  exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hM.vpos) (pow_pos (div_pos ha (by norm_num)) d)))
end
end AK
