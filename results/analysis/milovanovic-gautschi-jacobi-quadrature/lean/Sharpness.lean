import Classification
import Quadratic
open MeasureTheory Set Filter Polynomial Finset
namespace JacobiQuad
noncomputable section
open Classical

theorem sharpness (D : BetaFacts) (J : JacobiFacts) {u : ℝ} (hu : u<0 ∨ 1<u) :
    ∃ (A B : ℝ) (K : JacobiData A B 2) (v : ℝ),
      0<A ∧ 0<B ∧ 0<A+u ∧ 0<B+u ∧ v∈K.q ∧ weight (A+u) (B+u) K.nodes v<0 := by
  obtain ⟨A,B,ha,hb,hta,htb,hs⟩ := JacobiSharp.outside u hu
  obtain ⟨K⟩ := J.data A B 2 ha hb (by decide)
  have hc : K.q.card=1 := by rw [K.q_card]
  obtain ⟨v,hv⟩ := Finset.card_eq_one.mp hc
  have hvq : v∈K.q := by rw [hv]; exact Finset.mem_singleton_self _
  have E : cardP K.nodes v=rp K.p := by
    rw [JacobiData.nodes,cardP_right K.disjoint hvq,cardP,hv,Finset.erase_singleton]
    simp [rp]
  have H := K.q_denom ha hb (by decide : 1≤(2:ℕ)) hvq
  have hnum : 0<∫ x,(cardP K.nodes v).eval x ∂mu (A+u) (B+u) := by
    rw [E,rp_two ha hb K,quad_expect D hta htb]
    exact mul_pos hs (D.pos_mass _ _ hta htb)
  exact ⟨A,B,K,v,ha,hb,hta,htb,hvq,div_neg_of_pos_of_neg hnum H⟩
end
end JacobiQuad
