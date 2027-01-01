import ChordEnd
import Cells
namespace Hoehner
open Filter Topology
open scoped InnerProductSpace RealInnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {N : ℕ} [NeZero N]

lemma closest_chord (a b : Fin N → E) (ha : ∀ i, ‖a i‖=1) (hin : Function.Injective a)
    {i j : Fin N} (hij : i≠j) (hδ : ⟪a i,a j⟫_ℝ<1)
    (hmax : ∀ k l, k≠l → ⟪a k,a l⟫_ℝ ≤ ⟪a i,a j⟫_ℝ)
    (hb : ∀ k u, strictWin a k u → ⟪b k,(u:E)⟫_ℝ=score b u) :
    ∃ r : ℝ, b i-b j=r • (a i-a j) := by
  let m := a i+a j
  have hi : ⟪a i,a i⟫_ℝ=1 := by rw [real_inner_self_eq_norm_sq,ha]; norm_num
  have hj : ⟪a j,a j⟫_ℝ=1 := by rw [real_inner_self_eq_norm_sq,ha]; norm_num
  have hji : ⟪a j,a i⟫_ℝ=⟪a i,a j⟫_ℝ := real_inner_comm _ _
  have he : ⟪a i,m⟫_ℝ=⟪a j,m⟫_ℝ := by simp [m,inner_add_right,ha,hji,add_comm]
  have hm : ⟪a i-a j,m⟫_ℝ=0 := by rw [inner_sub_left,he,sub_self]
  have hsm (k : Fin N) (hki : k≠i) (hkj : k≠j) : ⟪a k,m⟫_ℝ<⟪a i,m⟫_ℝ := by
    change ⟪a k,a i+a j⟫_ℝ<⟪a i,a i+a j⟫_ℝ
    rw [inner_add_right,inner_add_right,hi]
    linarith [hmax k i hki,hmax k j hkj]
  apply patch_end (a i-a j) (b i-b j) m (sub_ne_zero.mpr (hin.ne hij))
  · intro z hz
    exact patch_side a b i j hij hb m z hm hsm hz
  · intro z hz
    have H := patch_side a b j i hij.symm hb m z (by rw [inner_sub_left,he,sub_self])
      (fun k hkj hki => he ▸ hsm k hki hkj) (by rwa [← neg_sub])
    simpa only [neg_sub] using H
end
end Hoehner
