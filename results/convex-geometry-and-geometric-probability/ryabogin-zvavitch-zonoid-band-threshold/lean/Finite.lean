import Local

noncomputable section
open Set Metric MeasureTheory
namespace RZ
variable {n : ℕ}

def corrected (ξ : S n) (δ : ℝ) (g : F n) : F n := fun u => base ξ u - δ + δ * g u

theorem corrected_ES (ξ : S n) (δ : ℝ) {g : F n} (hg : ES g) : ES (corrected ξ δ g) :=
  ((base_ES ξ).sub (ES.const δ)).add (hg.mul_const δ)

theorem positive_small (ξ : S n) {g : F n} (hg : ES g) (hξ : g ξ = 3) :
    ∃ d : ℝ, 0 < d ∧ ∀ δ, 0 < δ → δ < d → ∀ u, 0 < corrected ξ δ g u := by
  let bad : Set (S n) := {u | g u ≤ 2}
  have hbad : IsCompact bad := (isClosed_le hg.continuous continuous_const).isCompact
  have hpos : ∀ u ∈ bad, 0 < base ξ u := by
    intro u hu
    change g u ≤ 2 at hu
    apply base_pos
    · intro he; rw [he,hξ] at hu; norm_num at hu
    · intro he; rw [he,hg.2,hξ] at hu; norm_num at hu
  obtain ⟨b,hb,hbmin⟩ := hbad.exists_forall_le' (base_ES ξ).continuous.continuousOn hpos
  obtain ⟨v,hv,hmin⟩ := isCompact_univ.exists_isMinOn (show (univ : Set (S n)).Nonempty from ⟨ξ,mem_univ _⟩) hg.continuous.continuousOn
  let M := |g v|
  have hM : 0 ≤ M := abs_nonneg _
  have hG : ∀ u, -M ≤ g u := fun u => le_trans (neg_abs_le _) (hmin (mem_univ u))
  refine ⟨b / (1 + M), div_pos hb (by linarith), ?_⟩
  intro δ hδ hδd u
  by_cases hu : g u ≤ 2
  · have hb' : b ≤ base ξ u := hbmin u hu
    have hl := (lt_div_iff₀ (show 0 < 1+M by linarith)).mp hδd
    have hh := mul_le_mul_of_nonneg_left (hG u) hδ.le
    unfold corrected; linarith
  · have hgu : 2 < g u := lt_of_not_ge hu
    have hh := mul_lt_mul_of_pos_left hgu hδ
    unfold corrected; linarith [base_nonneg ξ u]

theorem positive_finite (ξ : S n) (g : S n → F n) (I : Finset (S n))
    (hg : ∀ x, ES (g x)) (hξ : ∀ x, g x ξ = 3) :
    ∃ d : ℝ, 0 < d ∧ ∀ δ, 0 < δ → δ < d → ∀ x ∈ I, ∀ u, 0 < corrected ξ δ (g x) u := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨1,by norm_num,by simp⟩
  | @insert x I hx ih =>
    obtain ⟨d₁,hd₁,h1⟩ := ih
    obtain ⟨d₂,hd₂,h2⟩ := positive_small ξ (hg x) (hξ x)
    refine ⟨min d₁ d₂, lt_min hd₁ hd₂, ?_⟩
    intro δ hδ hδd y hy u
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact h2 δ hδ (lt_of_lt_of_le hδd (min_le_right _ _)) u
    · exact h1 δ hδ (lt_of_lt_of_le hδd (min_le_left _ _)) y hy u

-- The actual new simultaneous correction theorem. The same negative density
-- base-δ is used for every belt, with finitely many strictly positive alternatives.
theorem finite_corrections (sd : SurfaceData n) (ri : RubinOdd n)
    (ξ : S n) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ d : ℝ, 0 < d ∧ ∀ δ, 0 < δ → δ < d → ∀ y : S n,
      ∃ g : F n, ES g ∧ (∀ u, 0 < g u) ∧
        ∀ u ∈ Belt ε y, C g u = C (fun v => base ξ v - δ) u := by
  classical
  choose r hr f g hf hg hCg hξ hzero using fun x : S n => local_correction sd ri ξ x hε hε1
  have cover : (univ : Set (S n)) ⊆ ⋃ x : S n, ball x (r x) := by
    intro y _; exact mem_iUnion.mpr ⟨y, mem_ball_self (hr y)⟩
  obtain ⟨I,hI⟩ := isCompact_univ.elim_finite_subcover (fun x : S n => ball x (r x)) (fun _ => isOpen_ball) cover
  obtain ⟨d,hd,hpos⟩ := positive_finite ξ g I hg hξ
  refine ⟨d,hd,?_⟩
  intro δ hδ hδd y
  obtain ⟨x,hx,hy⟩ := mem_iUnion₂.mp (hI (mem_univ y))
  refine ⟨corrected ξ δ (g x),corrected_ES ξ δ (hg x),hpos δ hδ hδd x hx,?_⟩
  intro u hu
  have hbase := (base_ES ξ).sub (ES.const δ)
  have hscaled := (hg x).mul_const δ
  have hz := hzero x y (by simpa [dist_comm] using hy) u hu
  change C (fun v => (base ξ v - δ) + δ * g x v) u = _
  rw [C_add sd hbase.continuous hscaled.continuous, C_mul, hCg]
  simp [hz]

end RZ
