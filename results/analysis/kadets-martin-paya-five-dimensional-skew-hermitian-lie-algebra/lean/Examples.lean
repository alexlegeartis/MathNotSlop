import Block
import SkewDim
import Mathlib.Tactic.NormNum
namespace KMP
noncomputable section

abbrev H (n:ℕ) := EuclideanSpace ℝ (Fin n)
abbrev H1 := H 1
abbrev X0 := Sum1 H1 (Sum1 H1 (Sum1 H1 (Sum1 H1 H1)))
abbrev X1 := Sum1 (H 2) (Sum1 H1 (Sum1 H1 H1))
abbrev X2 := Sum1 (H 2) (Sum1 (H 2) H1)
abbrev X3 := Sum1 (H 3) (Sum1 H1 H1)
abbrev X4 := Sum1 (H 3) (H 2)
abbrev X6 := Sum1 (H 4) H1
abbrev X10 := H 5

def allowed : Set ℕ := {0,1,2,3,4,6,10}

structure FiveSpace where
  E : Type
  [add : NormedAddCommGroup E]
  [space : NormedSpace ℝ E]
  [finite : FiniteDimensional ℝ E]
  dim5 : Module.finrank ℝ E=5
attribute [instance] FiveSpace.add FiveSpace.space FiveSpace.finite

def mkFive (E:Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hd:Module.finrank ℝ E=5) : FiveSpace :=
  ⟨E,hd⟩

def possible : Set ℕ := {r | ∃ X:FiveSpace, zdim X.E=r}

lemma dimH (n:ℕ) : Module.finrank ℝ (H n)=n := by simp [H]

lemma x0_dim : Module.finrank ℝ X0=5 := by
  unfold X0 H1
  simp only [finrank_sum1,dimH]
lemma x1_dim : Module.finrank ℝ X1=5 := by
  unfold X1 H1; simp only [finrank_sum1,dimH]
lemma x2_dim : Module.finrank ℝ X2=5 := by
  unfold X2 H1; simp only [finrank_sum1,dimH]
lemma x3_dim : Module.finrank ℝ X3=5 := by
  unfold X3 H1; simp only [finrank_sum1,dimH]
lemma x4_dim : Module.finrank ℝ X4=5 := by
  unfold X4; simp only [finrank_sum1,dimH]
lemma x6_dim : Module.finrank ℝ X6=5 := by
  unfold X6 H1; simp only [finrank_sum1,dimH]
lemma x10_dim : Module.finrank ℝ X10=5 := dimH 5

lemma x0_zdim (ha:AbsoluteDiagonalInput) (hh:HilbertInput) : zdim X0=0 := by
  unfold X0 H1
  simp only [zdim_sum1 ha,zEuclidean hh,card1]
lemma x1_zdim (ha:AbsoluteDiagonalInput) (hh:HilbertInput) : zdim X1=1 := by
  unfold X1 H1
  simp only [zdim_sum1 ha,zEuclidean hh,card1,card2]
lemma x2_zdim (ha:AbsoluteDiagonalInput) (hh:HilbertInput) : zdim X2=2 := by
  unfold X2 H1
  simp only [zdim_sum1 ha,zEuclidean hh,card1,card2]
lemma x3_zdim (ha:AbsoluteDiagonalInput) (hh:HilbertInput) : zdim X3=3 := by
  unfold X3 H1
  simp only [zdim_sum1 ha,zEuclidean hh,card1,card3]
lemma x4_zdim (ha:AbsoluteDiagonalInput) (hh:HilbertInput) : zdim X4=4 := by
  unfold X4
  simp only [zdim_sum1 ha,zEuclidean hh,card2,card3]
lemma x6_zdim (ha:AbsoluteDiagonalInput) (hh:HilbertInput) : zdim X6=6 := by
  unfold X6 H1
  simp only [zdim_sum1 ha,zEuclidean hh,card1,card4]
lemma x10_zdim (hh:HilbertInput) : zdim X10=10 := (zEuclidean hh 5).trans card5

theorem realizes (ha:AbsoluteDiagonalInput) (hh:HilbertInput) : allowed ⊆ possible := by
  intro r hr
  simp only [allowed,Set.mem_insert_iff,Set.mem_singleton_iff] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨mkFive X0 x0_dim,x0_zdim ha hh⟩
  · exact ⟨mkFive X1 x1_dim,x1_zdim ha hh⟩
  · exact ⟨mkFive X2 x2_dim,x2_zdim ha hh⟩
  · exact ⟨mkFive X3 x3_dim,x3_zdim ha hh⟩
  · exact ⟨mkFive X4 x4_dim,x4_zdim ha hh⟩
  · exact ⟨mkFive X6 x6_dim,x6_zdim ha hh⟩
  · exact ⟨mkFive X10 x10_dim,x10_zdim hh⟩
end
end KMP
