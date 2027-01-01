import Entropy
import Mathlib.Topology.Order.Monotone
open Set Filter Function ExpGrowth Uniformity UniformSpace Dynamics
open scoped Topology ENNReal SetRel
namespace DST
noncomputable section
variable {Z : Type*} [MetricSpace Z]

def E (r : ℝ) : SetRel Z Z := {p | dist p.1 p.2<r}

lemma separated_net {S : Z→Z} {K A : Set Z} {n : ℕ} {r : ℝ}
    (hA : A⊆K) (hsep : Separated S n r A) : IsDynNetIn S K (E (r/2)) n A := by
  refine ⟨hA,?_⟩
  intro x hx y hy hxy
  apply Set.disjoint_left.mpr
  intro z hzx hzy
  obtain ⟨j,hj,H⟩ := hsep hx hy hxy
  have H₁ : dist (S^[j] x) (S^[j] z)<r/2 := mem_dynEntourage.mp hzx j hj
  have H₂ : dist (S^[j] y) (S^[j] z)<r/2 := mem_dynEntourage.mp hzy j hj
  have hd := dist_triangle (S^[j] x) (S^[j] z) (S^[j] y)
  rw [dist_comm (S^[j] z) (S^[j] y)] at hd
  linarith

lemma net_separated {S : Z→Z} {K A : Set Z} {n : ℕ} {r : ℝ} (hr : 0<r)
    (hA : IsDynNetIn S K (E (2*r)) n A) : Separated S n r A := by
  intro x hx y hy hxy
  by_contra! h
  have hxy' : y∈UniformSpace.ball x (dynEntourage S (E (2*r)) n) :=
    mem_dynEntourage.mpr fun j hj=>show dist (S^[j] x) (S^[j] y)<2*r by linarith [h j hj]
  have hyy' : y∈UniformSpace.ball y (dynEntourage S (E (2*r)) n) :=
    mem_dynEntourage.mpr fun j hj=>show dist (S^[j] y) (S^[j] y)<2*r by rw [dist_self]; linarith
  exact Set.disjoint_left.mp (hA.2 hx hy hxy) hxy' hyy'

lemma sepMax_le_netMaxcard (S : Z→Z) (K : Set Z) (n : ℕ) (r : ℝ) :
    sepMax S K n r≤netMaxcard S K (E (r/2)) n :=
  sepMax_le_of_bound S fun A hA hsep=>(separated_net hA hsep).card_le_netMaxcard
lemma netMaxcard_le_sepMax (S : Z→Z) (K : Set Z) (n : ℕ) (r : ℝ) (hr : 0<r) :
    netMaxcard S K (E (2*r)) n≤sepMax S K n r :=
  iSup₂_le fun A hA=>card_le_sepMax S hA.1 (net_separated hr hA)

lemma sepMax_finite (S : Z→Z) (hS : UniformContinuous S)
    (K : Set Z) (hK : IsCompact K) (n : ℕ) (r : ℝ) (hr : 0<r) :
    sepMax S K n r<⊤ :=
  (sepMax_le_netMaxcard S K n r).trans_lt <|
    (netMaxcard_le_coverMincard S K n).trans_lt <|
      coverMincard_finite_of_isCompact_uniformContinuous hK hS
        (Metric.dist_mem_uniformity (by linarith)) n


lemma separated_finite (S : Z→Z) (hS : UniformContinuous S)
    (K : Set Z) (hK : IsCompact K) (n : ℕ) (r : ℝ) (hr : 0<r)
    (A : Set Z) (hA : A⊆K) (hsep : Separated S n r A) : A.Finite := by
  by_contra hn
  have hi : A.Infinite := hn
  obtain ⟨B,hB⟩ := ENat.ne_top_iff_exists.mp (sepMax_finite S hS K hK n r hr).ne
  obtain ⟨D,hD,hcard⟩ := hi.exists_subset_card_eq (B+1)
  have hDS : Separated S n r D := hsep.mono hD
  have H := card_le_sepMax S (hD.trans hA) hDS
  rw [hcard,← hB] at H
  norm_cast at H
  omega

lemma sepMax_attained (S : Z→Z) (hS : UniformContinuous S)
    (K : Set Z) (hK : IsCompact K) (n : ℕ) (r : ℝ) (hr : 0<r) :
    ∃ A : Finset Z,(↑A:Set Z)⊆K ∧ Separated S n r A ∧ (A.card : ℕ∞)=sepMax S K n r := by
  classical
  obtain ⟨B,hB⟩ := ENat.ne_top_iff_exists.mp (sepMax_finite S hS K hK n r hr).ne
  let C : Set ℕ := {m | ∃ A : Finset Z,(↑A:Set Z)⊆K ∧ Separated S n r A ∧ A.card=m}
  have hC : BddAbove C := by
    refine ⟨B,?_⟩
    rintro m ⟨A,hA,hsep,rfl⟩
    exact_mod_cast (card_le_sepMax S hA hsep).trans_eq hB.symm
  have hne : C.Nonempty := ⟨0,∅,by simp [Separated]⟩
  obtain ⟨A,hA,hSep,hcard⟩ := Nat.sSup_mem hne hC
  refine ⟨A,hA,hSep,le_antisymm (card_le_sepMax S hA hSep) ?_⟩
  apply sepMax_le_of_bound S
  intro D hD hDS
  exact_mod_cast (le_csSup hC (show D.card∈C from ⟨D,hD,hDS,rfl⟩)).trans_eq hcard.symm

/-- Direct strict separated-set definition equals the established
mathlib Bowen–Dinaburg cover entropy on any subset. -/
lemma entropyOn_eq_cover (S : Z→Z) (K : Set Z) : entropyOn S K=coverEntropy S K := by
  rw [coverEntropy_eq_iSup_basis_netEntropyEntourage Metric.uniformity_basis_dist]
  apply le_antisymm
  · apply iSup₂_le
    intro r hr
    apply le_iSup₂_of_le (r/2) (by linarith)
    exact expGrowthSup_monotone fun n=>ENat.toENNReal_mono (sepMax_le_netMaxcard S K n r)
  · apply iSup₂_le
    intro r hr
    apply le_iSup₂_of_le (r/2) (by linarith)
    have H (n : ℕ) := netMaxcard_le_sepMax S K n (r/2) (by linarith)
    have he : 2*(r/2)=r := by linarith
    simp only [he] at H
    exact expGrowthSup_monotone fun n=>ENat.toENNReal_mono (H n)


/-- The limit as the positive separation scale decreases to zero
is literally the supremum used in entropyOn. -/
lemma entropyOn_right_limit (S : Z→Z) (K : Set Z) :
    Tendsto (growth S K) (𝓝[>] (0:ℝ)) (𝓝 (entropyOn S K)) := by
  have H := (growth_antitone S K).tendsto_nhdsGT (0:ℝ)
  rw [sSup_image] at H
  exact H

lemma entropy_eq_sup_compact_cover (S : Z→Z) :
    entropy S=⨆ (K : Set Z) (_ : IsCompact K) (_ : K.Nonempty), coverEntropy S K := by
  simp only [entropy,entropyOn_eq_cover]

#print axioms entropyOn_right_limit
#print axioms entropy_eq_sup_compact_cover
#print axioms entropyOn_eq_cover
#print axioms separated_finite
#print axioms sepMax_attained
end
end DST
