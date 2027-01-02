import MetricScope
import GraphExample
import UniformLiteral
open Affine
namespace Edmonds
noncomputable section
/-- Dimension d+1, in every Euclidean ambient dimension n (in particular n≥d+1). -/
theorem metric_v1_dim (d n : ℕ) {v : Fin (d+2)→VSpace n} (hv : AffineIndependent ℝ v) :
    (∀ C : (Fin (d+2)→VSpace n)→VSpace n,MetricCenter C → C v=bary v) ↔ Equifacetal v :=
  metric_v1 hv
theorem metric_v2_dim (d n : ℕ) :
    ∃ C : Option (Test (Fin (d+2)))→(Fin (d+2)→VSpace n)→VSpace n,
      (∀ a,MetricCenter (C a)) ∧ ∀ v,AffineIndependent ℝ v →
        (Equifacetal v ↔ ∀ a,C a v=C none v) := metric_v2
end
end Edmonds
namespace Edmonds.Cert
noncomputable section
theorem diag_values (n : Fin 6) (i : J) :
    (az^(n:ℕ)) i i = (![1,0,5,8,67,240] : Fin 6→ℤ) n := by
  have H := congrArg (fun M : Matrix J J ℤ=>M i i) (tab_pow n.castSucc)
  change tab n.castSucc i i=(az^(n:ℕ)) i i at H
  rw [←H,tab_diag0]
  fin_cases n <;> decide
/-- Version 3 with literal equality of the multisets of incident lengths. -/
theorem version3_literal :
    ∃ s : Simplex ℝ (VSpace 12) 11,
      (∀ i j,i≠j → dist (s.points i) (s.points j)^2=1+(1/10:ℝ)*A i j) ∧
      (∀ i j,incidentLengths s.points i=incidentLengths s.points j) ∧
      s.incenter=s.centroid ∧ s.circumcenter=s.centroid ∧
      (∀ q : ℕ,PerimPoint s.points q=s.centroid) ∧ ¬Equifacetal s.points := by
  obtain ⟨s,hD,hu,hI,hC,hP,hE⟩ := version3_false
  exact ⟨s,hD,uniform_multiset hu,hI,hC,hP,hE⟩
end
end Edmonds.Cert
