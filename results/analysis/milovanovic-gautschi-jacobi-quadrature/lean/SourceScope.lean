import Original
import Sharpness
open MeasureTheory Set Filter Polynomial Finset
namespace JacobiQuad
noncomputable section
open Classical

/-- All base and tilted parameters must be admissible. As in the source,
A=alpha+1, B=beta+1; the published Jacobi weight uses both endpoint factors. -/
def UniversalNonnegative (u : ℝ) : Prop :=
  ∀ (A B : ℝ) (n : ℕ) (s : Finset ℝ),
    0<A → 0<B → 0<A+u → 0<B+u → 1≤n → SourceNodes A B n s →
      ∀ v∈s, 0≤originalWeight (A+u) (B+u) s v

lemma scale_pos (A B : ℝ) : 0<(2:ℝ)^(A+B-1) := Real.rpow_pos_of_pos (by norm_num) _

/-- Positive coefficients for every n≥1 and the full interval 0<u≤1,
in the original x-coordinate. -/
theorem strict_positive (D : BetaFacts) (H : JacobiFacts)
    {A B : ℝ} {n : ℕ} {s : Finset ℝ} (ha : 0<A) (hb : 0<B) (hn : 1≤n)
    (hs : SourceNodes A B n s) {u : ℝ} (hu : 0<u) (hu' : u≤1) :
    ∀ x∈s, 0<originalWeight (A+u) (B+u) s x := by
  obtain ⟨J⟩ := H.data A B n ha hb hn
  rw [source_eq J hs]
  intro x hx
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp (show x∈J.nodes.image back from hx)
  rw [orig_weight_eq hv]
  exact mul_pos (scale_pos _ _) (J.positive D ha hb hn hu hu' hv)

/-- At the zero exponent, exactly the extra derivative-node coefficients vanish,
while the original n Gaussian coefficients stay positive. -/
theorem endpoint_zero (H : JacobiFacts) {A B : ℝ} {n : ℕ} {s : Finset ℝ}
    (ha : 0<A) (hb : 0<B) (hn : 1≤n) (hs : SourceNodes A B n s) :
    (∀ x, (original A B n).eval x=0 → 0<originalWeight A B s x) ∧
    (∀ x, (original A B n).derivative.eval x=0 → originalWeight A B s x=0) := by
  obtain ⟨J⟩ := H.data A B n ha hb hn
  rw [source_eq J hs]
  have hw := J.zero_weights hn
  constructor
  · intro x hx
    have Hx : forth x∈J.p := (J.p_mem _).mpr (by simpa only [original,eval_comp,aff_eval] using hx)
    have hvs : forth x∈J.nodes := Finset.mem_union_left _ Hx
    rw [← back_forth x,orig_weight_eq hvs]
    exact mul_pos (scale_pos _ _) (hw.1 _ Hx)
  · intro x hx
    have Hx : forth x∈J.q := (J.q_mem _).mpr (by simpa only [original,eval_comp,aff_eval] using (orig_derivative J hn x).mp hx)
    have hvs : forth x∈J.nodes := Finset.mem_union_right _ Hx
    rw [← back_forth x,orig_weight_eq hvs,hw.2 _ Hx,mul_zero]

/-- At n=2 already, every fixed exponent outside [0,1] has an admissible
counterexample with a strictly negative derivative-node coefficient. -/
theorem outside_negative (D : BetaFacts) (H : JacobiFacts) {u : ℝ}
    (hu : u<0 ∨ 1<u) :
    ∃ (A B : ℝ) (s : Finset ℝ) (x : ℝ),
      0<A ∧ 0<B ∧ 0<A+u ∧ 0<B+u ∧ SourceNodes A B 2 s ∧
      x∈s ∧ (original A B 2).derivative.eval x=0 ∧
      originalWeight (A+u) (B+u) s x<0 := by
  obtain ⟨A,B,J,v,ha,hb,hta,htb,hv,hw⟩ := sharpness D H hu
  have hvs : v∈J.nodes := Finset.mem_union_right _ hv
  refine ⟨A,B,originalNodes J.nodes,back v,ha,hb,hta,htb,original_is_source J,
    orig_mem.mpr (by rwa [forth_back]),?_,?_⟩
  · apply (orig_derivative J (by decide : 1≤(2:ℕ)) _).mpr
    simp only [original,eval_comp,aff_eval,forth_back]
    exact (J.q_mem v).mp hv
  · rw [orig_weight_eq hvs]
    exact mul_neg_of_pos_of_neg (scale_pos _ _) hw

theorem exact_range (D : BetaFacts) (H : JacobiFacts) (u : ℝ) :
    UniversalNonnegative u ↔ u∈Icc (0:ℝ) 1 := by
  constructor
  · intro hu
    by_contra hn
    have hnot : u<0 ∨ 1<u := by
      by_contra! h
      exact hn ⟨h.1,h.2⟩
    obtain ⟨A,B,s,x,ha,hb,hta,htb,hs,hx,hder,hw⟩ := outside_negative D H hnot
    exact (not_lt_of_ge (hu A B 2 s ha hb hta htb (by decide) hs x hx)) hw
  · rintro ⟨h0,h1⟩ A B n s ha hb hta htb hn hs v hv
    rcases h0.eq_or_lt with he|hl
    · have h : u=0 := he.symm
      subst u
      rw [add_zero,add_zero]
      have E := endpoint_zero H ha hb hn hs
      rcases (hs v).mp hv with hp|hq
      · exact (E.1 v hp).le
      · obtain ⟨J⟩ := H.data A B n ha hb hn
        rw [E.2 v ((orig_derivative J hn v).mpr hq)]
    · exact (strict_positive D H ha hb hn hs hl h1 v hv).le

/-- Milovanović's conjecture at u=1/2, in its correctly printed 2014 formulation. -/
theorem milovanovic_conjecture (D : BetaFacts) (H : JacobiFacts)
    {A B : ℝ} {n : ℕ} {s : Finset ℝ} (ha : 0<A) (hb : 0<B) (hn : 1≤n)
    (hs : SourceNodes A B n s) : ∀ v∈s, 0<originalWeight (A+1/2) (B+1/2) s v :=
  strict_positive D H ha hb hn hs (show (0:ℝ)<1/2 by norm_num) (by norm_num)

/-- The literal original rule has the exact 2n−1 number of nodes and is
interpolatory through degree 2n−2, for every admissible tilted weight. -/
theorem original_rule (D : BetaFacts) (H : JacobiFacts) {A B u : ℝ} {n : ℕ} {s : Finset ℝ}
    (ha : 0<A) (hb : 0<B) (hta : 0<A+u) (htb : 0<B+u) (hn : 1≤n)
    (hs : SourceNodes A B n s) :
    s.card=2*n-1 ∧ ∀ F : ℝ[X], F.natDegree<2*n-1 →
      (∫ x,F.eval x ∂origMu (A+u) (B+u))=∑ v∈s,originalWeight (A+u) (B+u) s v*F.eval v := by
  obtain ⟨J⟩ := H.data A B n ha hb hn
  rw [source_eq J hs]
  have hc : (originalNodes J.nodes).card=2*n-1 := (original_card _).trans (J.nodes_card hn)
  refine ⟨hc,?_⟩
  intro F hF
  exact orig_exact D hta htb (by rwa [hc])

end
end JacobiQuad
