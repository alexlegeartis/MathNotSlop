import SourceScope
import JacobiPrior
import BetaProof
open MeasureTheory Set Filter Polynomial Finset
namespace JacobiQuad
noncomputable section

/-- On the original interval this is exactly the printed Jacobi weight
times (1-x²)^u, not a normalized density. -/
theorem source_density (A B u : ℝ) {x : ℝ} (hx : x∈Ioo (-1:ℝ) 1) :
    origD (A+u) (B+u) x = origD A B x * (1-x^2)^u := by
  have hL : 0<1-x := by linarith [hx.2]
  have hR : 0<1+x := by linarith [hx.1]
  unfold origD
  rw [show A+u-1=A-1+u by ring,show B+u-1=B-1+u by ring,Real.rpow_add hL,Real.rpow_add hR,
    show 1-x^2=(1-x)*(1+x) by ring,Real.mul_rpow hL.le hR.le]
  ring

theorem node_sets (H : ClassicalJacobi) {A B : ℝ} {n : ℕ}
    (ha : 0<A) (hb : 0<B) (hn : 1≤n) :
    ∃ s : Finset ℝ, SourceNodes A B n s ∧ s.card=2*n-1 ∧
      (∀ x∈s, x∈Ioo (-1:ℝ) 1) ∧
      (∀ x, x∈s ↔ (original A B n).eval x=0 ∨ (original A B n).derivative.eval x=0) := by
  obtain ⟨J⟩ := (jacobi_facts H).data A B n ha hb hn
  refine ⟨originalNodes J.nodes,original_is_source J,(original_card _).trans (J.nodes_card hn),?_,?_⟩
  · intro x hx
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp (show x∈J.nodes.image back from hx)
    have ht' := J.nodes_in t ht
    unfold back
    exact ⟨by linarith [ht'.2],by linarith [ht'.1]⟩
  · intro x
    rw [original_is_source J x,orig_derivative J hn x]

/-- Full interpolatory-rule semantics and uniqueness for the original coordinates. -/
theorem exact_source_rule (H : ClassicalJacobi) {A B u : ℝ} {n : ℕ} {s : Finset ℝ}
    (ha : 0<A) (hb : 0<B) (hta : 0<A+u) (htb : 0<B+u) (hn : 1≤n)
    (hs : SourceNodes A B n s) :
    s.card=2*n-1 ∧ ∀ F : ℝ[X], F.natDegree<2*n-1 →
      (∫ x,F.eval x ∂origMu (A+u) (B+u))=∑ v∈s,originalWeight (A+u) (B+u) s v*F.eval v :=
  original_rule beta_facts (jacobi_facts H) ha hb hta htb hn hs

theorem strict_all (H : ClassicalJacobi) {A B : ℝ} {n : ℕ} {s : Finset ℝ}
    (ha : 0<A) (hb : 0<B) (hn : 1≤n) (hs : SourceNodes A B n s)
    {u : ℝ} (hu : 0<u) (hu' : u≤1) :
    ∀ x∈s, 0<originalWeight (A+u) (B+u) s x :=
  strict_positive beta_facts (jacobi_facts H) ha hb hn hs hu hu'

theorem exact_zero (H : ClassicalJacobi) {A B : ℝ} {n : ℕ} {s : Finset ℝ}
    (ha : 0<A) (hb : 0<B) (hn : 1≤n) (hs : SourceNodes A B n s) :
    (∀ x, (original A B n).eval x=0 → 0<originalWeight A B s x) ∧
    (∀ x, (original A B n).derivative.eval x=0 → originalWeight A B s x=0) :=
  endpoint_zero (jacobi_facts H) ha hb hn hs

theorem degree_two_negative (H : ClassicalJacobi) {u : ℝ} (hu : u<0 ∨ 1<u) :
    ∃ (A B : ℝ) (s : Finset ℝ) (x : ℝ),
      0<A ∧ 0<B ∧ 0<A+u ∧ 0<B+u ∧ SourceNodes A B 2 s ∧
      x∈s ∧ (original A B 2).derivative.eval x=0 ∧
      originalWeight (A+u) (B+u) s x<0 :=
  outside_negative beta_facts (jacobi_facts H) hu

theorem classification (H : ClassicalJacobi) (u : ℝ) :
    UniversalNonnegative u ↔ u∈Icc (0:ℝ) 1 :=
  exact_range beta_facts (jacobi_facts H) u

/-- The historical conjecture (the exponent 1/2), with strict positivity. -/
theorem conjecture_4_1 (H : ClassicalJacobi)
    {A B : ℝ} {n : ℕ} {s : Finset ℝ} (ha : 0<A) (hb : 0<B) (hn : 1≤n)
    (hs : SourceNodes A B n s) :
    ∀ v∈s, 0<originalWeight (A+1/2) (B+1/2) s v :=
  milovanovic_conjecture beta_facts (jacobi_facts H) ha hb hn hs

theorem single_node (H : ClassicalJacobi) {A B u : ℝ} {s : Finset ℝ}
    (ha : 0<A) (hb : 0<B) (hta : 0<A+u) (htb : 0<B+u)
    (hs : SourceNodes A B 1 s) {x : ℝ} (hx : x∈s) :
    0<originalWeight (A+u) (B+u) s x := by
  obtain ⟨J⟩ := (jacobi_facts H).data A B 1 ha hb (by decide)
  rw [source_eq J hs] at hx ⊢
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp (show x∈J.nodes.image back from hx)
  rw [orig_weight_eq hv]
  exact mul_pos (scale_pos _ _) (J.singleton_weight beta_facts rfl hta htb hv)

end
end JacobiQuad

#print axioms JacobiQuad.beta_facts
#print axioms JacobiQuad.jacobi_facts
#print axioms JacobiQuad.source_density
#print axioms JacobiQuad.node_sets
#print axioms JacobiQuad.exact_source_rule
#print axioms JacobiQuad.orig_unique
#print axioms JacobiQuad.strict_all
#print axioms JacobiQuad.exact_zero
#print axioms JacobiQuad.degree_two_negative
#print axioms JacobiQuad.classification
#print axioms JacobiQuad.conjecture_4_1
#print axioms JacobiQuad.single_node
