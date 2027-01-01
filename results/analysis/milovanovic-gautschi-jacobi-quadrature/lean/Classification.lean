import Jacobi
import Transfer
open MeasureTheory Set Filter Polynomial Finset
namespace JacobiQuad
noncomputable section
open Classical

def weight (A B : ℝ) (s : Finset ℝ) (v : ℝ) : ℝ :=
  (∫ x, (cardP s v).eval x ∂mu A B)/(cardP s v).eval v

namespace JacobiData
variable {A B : ℝ} {n : ℕ} (J : JacobiData A B n)

lemma singleton_weight (D : BetaFacts) (hn : n=1) {u : ℝ}
    (ha : 0<A+u) (hb : 0<B+u) {v : ℝ} (hv : v∈J.nodes) :
    0<weight (A+u) (B+u) J.nodes v := by
  have HC : J.nodes.card=1 := by
    have H := J.nodes_card (show 1≤n by omega)
    omega
  have he : J.nodes.erase v=∅ := Finset.card_eq_zero.mp (by rw [Finset.card_erase_of_mem hv,HC])
  unfold weight cardP
  rw [he]
  simpa [rp,mass] using D.pos_mass (A+u) (B+u) ha hb

lemma p_positive (D : BetaFacts) (ha : 0<A) (hb : 0<B) (hn : 2≤n)
    {u : ℝ} (hu : 0<u) (hu' : u≤1) {v : ℝ} (hv : v∈J.p) :
    0<weight (A+u) (B+u) J.nodes v := by
  have hA : 0<A+1 := by linarith
  have hB : 0<B+1 := by linarith
  have htA : 0<A+u := by linarith
  have htB : 0<B+u := by linarith
  let F := cardP J.nodes v
  have hi : Integrable (fun x => F.eval x*(h x)^(u-1)) (mu (A+1) (B+1)) := by
    apply (shift_integrable (A+1) (B+1) (u-1) F.eval).mp
    rw [show A+1+(u-1)=A+u by ring,show B+1+(u-1)=B+u by ring]
    exact poly_integrable (beta_interval D htA htB) F
  have hP : 0<∫ x,F.eval x*(h x)^(u-1) ∂mu (A+1) (B+1) :=
    power_positive (beta_interval D hA hB) (J.gq hn)
      (by rw [J.q_card]; omega) J.q_in
      (cardP_monic _ _) (J.p_weight_deg (by omega) hv) (J.p_zero_q hv)
      (fun _ hz=>cardP_out J.nodes_in (J.nodes_even (by omega) (Finset.mem_union_left _ hv)) hz)
      hu hu' hi
  rw [← shift_integral (A+1) (B+1) (u-1) F.eval,
      show A+1+(u-1)=A+u by ring,show B+1+(u-1)=B+u by ring] at hP
  exact div_pos hP (J.p_denom (by omega) hv)

lemma q_positive (D : BetaFacts) (ha : 0<A) (hb : 0<B) (hn : 2≤n)
    {u : ℝ} (hu : 0<u) (hu' : u≤1) {v : ℝ} (hv : v∈J.q) :
    0<weight (A+u) (B+u) J.nodes v := by
  have htA : 0<A+u := by linarith
  have htB : 0<B+u := by linarith
  let F := cardP J.nodes v
  let H := aug J.nodes v
  have E := aug_power (beta_interval D ha hb) J.nodes v u
  have hiF : Integrable (fun x => F.eval x*(h x)^u) (mu A B) :=
    (shift_integrable A B u F.eval).mp (poly_integrable (beta_interval D htA htB) F)
  have hiH : Integrable (fun x => H.eval x*(h x)^(u-1)) (mu A B) :=
    hiF.neg.congr E.symm
  have hz : ∀ r∈J.p, H.eval r=0 := by
    intro r hr
    simp [H,J.q_zero_p hv r hr]
  have hP : 0<∫ x,H.eval x*(h x)^(u-1) ∂mu A B :=
    power_positive (beta_interval D ha hb) J.gp (by rw [J.p_card]; omega) J.p_in
      (aug_monic _ _) (J.q_aug_deg (by omega) hv) hz
      (fun _ hz=>aug_out J.nodes_in (J.nodes_even (by omega) (Finset.mem_union_right _ hv)) hz)
      hu hu' hiH
  rw [integral_congr_ae E,integral_neg,← shift_integral A B u F.eval] at hP
  exact div_pos_of_neg_of_neg (neg_pos.mp hP) (J.q_denom ha hb (by omega) hv)

theorem positive (D : BetaFacts) (ha : 0<A) (hb : 0<B) (hn : 1≤n)
    {u : ℝ} (hu : 0<u) (hu' : u≤1) {v : ℝ} (hv : v∈J.nodes) :
    0<weight (A+u) (B+u) J.nodes v := by
  by_cases h : n=1
  · exact J.singleton_weight D h (by linarith) (by linarith) hv
  · have hn' : 2≤n := by omega
    rcases Finset.mem_union.mp hv with hp|hq
    · exact J.p_positive D ha hb hn' hu hu' hp
    · exact J.q_positive D ha hb hn' hu hu' hq

lemma zero_weights (hn : 1≤n) :
    (∀ v∈J.p, 0<weight A B J.nodes v) ∧ (∀ v∈J.q, weight A B J.nodes v=0) := by
  have hd {v : ℝ} (hv : v∈J.nodes) : (cardP J.nodes v).natDegree<2*J.p.card := by
    rw [cardP_deg hv,J.nodes_card hn,J.p_card]
    omega
  constructor
  · intro v hv
    unfold weight
    rw [J.gp.exact_poly _ (hd (Finset.mem_union_left _ hv))]
    rw [Finset.sum_eq_single v]
    · rw [mul_div_cancel_right₀ _ (cardP_at_ne _ _)]
      exact J.gp.pos v hv
    · intro r hr hne
      rw [cardP_at_other (show r∈J.nodes from Finset.mem_union_left _ hr) hne,mul_zero]
    · exact fun h => (h hv).elim
  · intro v hv
    unfold weight
    rw [gauss_zero J.gp _ (hd (Finset.mem_union_right _ hv)) (J.q_zero_p hv),zero_div]

end JacobiData
end
end JacobiQuad
