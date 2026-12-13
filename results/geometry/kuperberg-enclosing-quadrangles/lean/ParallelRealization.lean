import ParallelAction

namespace OSP.Kuperberg
open MeasureTheory Set

theorem parallel_branch_quad {K : Set (ℝ × ℝ)} {a b u v : ℝ} (ha : 0≤a) (hb : 0≤b)
    (hu : |u|≤2*D) (hv : |v|≤2*D)
    (H : ∀ s : ℝ, |s|=k/(1/2+D) →
      ∃ L₁ L₂ : ℝ, ∀ p ∈ K,
        (L₁≤p.1+s*p.2 ∧ p.1+s*p.2≤L₁+(1+a+s*u)) ∧
        (L₂≤p.2-s*p.1 ∧ p.2-s*p.1≤L₂+(1+b-s*v))) :
    ∃ a₁ a₂ a₃ a₄ : ℝ × ℝ,
      K⊆convexHull ℝ ({a₁,a₂,a₃,a₄} : Set (ℝ×ℝ)) ∧
      volume (convexHull ℝ ({a₁,a₂,a₃,a₄} : Set (ℝ×ℝ))) ≤ ENNReal.ofReal
        (1-parallelGain+(a+b)+(a+b)^2/4) := by
  obtain ⟨s,eS,ea⟩ := parallel_action_saving ha hb hu hv
  obtain ⟨x,y,hyp⟩ := H s eS
  have B (z : ℝ) (hz : |z|≤2*D) : |s*z|≤1 := by
    rw [abs_mul,eS]
    calc
      _ ≤ (k/(1/2+D))*(2*D) :=
        mul_le_mul_of_nonneg_left hz (by norm_num [k,D])
      _ ≤ 1 := by norm_num [k,D]
  have h1 : x≤x+(1+a+s*u) := by linarith only [(abs_le.mp (B u hu)).1,ha]
  have h2 : y≤y+(1+b-s*v) := by linarith only [(abs_le.mp (B v hv)).2,hb]
  obtain ⟨p,q,r,t,ss,eq⟩ :=
    parallelogram_of_four_supports h1 h2 (fun p hp => (hyp p hp).1) (fun p hp => (hyp p hp).2)
  refine ⟨p,q,r,t,ss,?_⟩
  rw [eq]
  apply ENNReal.ofReal_le_ofReal
  have hgap : a*b≤(a+b)^2/4 := by nlinarith only [sq_nonneg (a-b)]
  calc
    _ = (1+a+s*u)*(1+b-s*v)/(1+s^2) := by ring
    _ ≤ _ := by linarith only [ea,hgap]

#print axioms parallel_branch_quad
end OSP.Kuperberg
