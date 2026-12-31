import Coordinate
import Mathlib.Analysis.Convex.Gauge

noncomputable section
open scoped BigOperators Topology
namespace Lassak

/-- The actual Minkowski functional of any compact convex body with
the origin in its interior, without any symmetry requirement. -/
def bodyGauge {n:ℕ}(B:Set (Vec n))(hB:IsCompact B)(h0:B∈𝓝 (0:Vec n)):Gauge n where
  length:=gauge B
  length_zero:=gauge_zero
  length_pos:=fun x hx=>(gauge_pos (absorbent_nhds_zero h0) (hB.isVonNBounded (𝕜:=ℝ))).mpr hx
  length_smul:=by
    intro t ht x
    exact gauge_smul_of_nonneg ht x

lemma bodyGauge_mem {n:ℕ}(B:Set (Vec n))(hB:IsCompact B)(hc:Convex ℝ B)
    (h0:B∈𝓝 (0:Vec n))(x:Vec n):
    (bodyGauge B hB h0).length x≤1 ↔ x∈B:=by
  change gauge B x≤1 ↔ x∈B
  rw [gauge_le_one_iff_mem_closure hc h0,hB.isClosed.closure_eq]

def maximalBody {n:ℕ}(B:Set (Vec n))(v:Vertices n):Prop :=
  (∀ i,v i∈B) ∧ ∀ w:Vertices n,(∀ i,w i∈B)→volumeDet w≤volumeDet v

lemma maximalBody_iff {n:ℕ}(B:Set (Vec n))(hB:IsCompact B)(hc:Convex ℝ B)
    (h0:B∈𝓝 (0:Vec n))(v:Vertices n):
    maximalBody B v ↔ Maximal (bodyGauge B hB h0) v:=by
  unfold maximalBody Maximal
  simp only [bodyGauge_mem B hB hc h0]

/-- Actual oriented Minkowski-gauge cycle bound in every compact convex
body with origin interior. No total undirected assertion for asymmetric gauges. -/
theorem compact_convex_body_cycles {n:ℕ}(hn:0<n)(B:Set (Vec n))(hB:IsCompact B)(hc:Convex ℝ B)
    (h0:B∈𝓝 (0:Vec n))(v:Vertices n)(hv:maximalBody B v)(σ:Equiv.Perm (Ix n)):
    cycleBound n≤∑ i,gauge B (v (σ i)-v (σ (prev i))):=by
  exact hamiltonian hn ((maximalBody_iff B hB hc h0 v).mp hv) σ

#print axioms compact_convex_body_cycles
end Lassak
