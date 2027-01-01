import Exactness
import Classification
import Affine
open MeasureTheory Set Filter Polynomial Finset
namespace JacobiQuad
noncomputable section
open Classical

def back (t : ℝ) : ℝ := 1-2*t
def forth (x : ℝ) : ℝ := (1-x)/2
lemma back_forth (x : ℝ) : back (forth x)=x := by unfold back forth; ring
lemma forth_back (t : ℝ) : forth (back t)=t := by unfold back forth; ring
lemma back_inj : Function.Injective back := fun x y h=> by
  have H := congrArg forth h
  simpa only [forth_back] using H

def aff : ℝ[X] := C (1/2)-C (1/2)*X
def revAff : ℝ[X] := 1-C 2*X
lemma aff_eval (x : ℝ) : aff.eval x=forth x := by unfold aff forth; simp; ring
lemma revAff_eval (x : ℝ) : revAff.eval x=back x := by unfold revAff back; simp
lemma aff_deg : aff.natDegree≤1 := by
  unfold aff
  exact (natDegree_sub_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
lemma revAff_deg : revAff.natDegree≤1 := by
  unfold revAff
  exact (natDegree_sub_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))

/-- The Jacobi polynomial in the published x-coordinate, given by DLMF 18.5.8. -/
def original (A B : ℝ) (n : ℕ) : ℝ[X] := (shifted A B n).comp aff
def originalNodes (s : Finset ℝ) : Finset ℝ := s.image back
def SourceNodes (A B : ℝ) (n : ℕ) (s : Finset ℝ) : Prop :=
  ∀ x : ℝ, x∈s ↔ (original A B n).eval x=0 ∨
    (original (A+1) (B+1) (n-1)).eval x=0
def originalWeight (A B : ℝ) (s : Finset ℝ) (v : ℝ) : ℝ :=
  (∫ x,(cardinal s v).eval x ∂origMu A B)

lemma original_card (s : Finset ℝ) : (originalNodes s).card=s.card :=
  Finset.card_image_of_injective s back_inj
lemma orig_mem {s : Finset ℝ} {x : ℝ} : x∈originalNodes s ↔ forth x∈s := by
  unfold originalNodes
  constructor
  · intro hx
    obtain ⟨t,ht,he⟩ := Finset.mem_image.mp hx
    rwa [← he,forth_back]
  · intro hx
    exact Finset.mem_image.mpr ⟨forth x,hx,back_forth _⟩

lemma original_is_source {A B : ℝ} {n : ℕ} (J : JacobiData A B n) :
    SourceNodes A B n (originalNodes J.nodes) := by
  intro x
  rw [orig_mem,JacobiData.nodes,Finset.mem_union, J.p_mem,J.q_mem, original,original,eval_comp,eval_comp,aff_eval]

lemma source_eq {A B : ℝ} {n : ℕ} (J : JacobiData A B n) {s : Finset ℝ}
    (hs : SourceNodes A B n s) : s=originalNodes J.nodes := by
  ext x
  exact (hs x).trans ((original_is_source J) x).symm

lemma orig_derivative {A B : ℝ} {n : ℕ} (J : JacobiData A B n) (hn : 1≤n) (x : ℝ) :
    (original A B n).derivative.eval x=0 ↔
      (original (A+1) (B+1) (n-1)).eval x=0 := by
  obtain ⟨c,hc,hp⟩ := J.p_factor
  have hAff : aff.derivative=C (-(1/2):ℝ) := by
    unfold aff
    simp [C_neg]
  rw [original,derivative_comp,hAff,eval_mul,eval_C,mul_eq_zero,
    or_iff_right (by norm_num : (-(1/2):ℝ)≠0),eval_comp,aff_eval,hp,derivative_mul,derivative_C,
    zero_mul,zero_add,eval_mul,eval_C,mul_eq_zero,or_iff_right hc,← J.q_deriv_mem hn,
    J.q_mem,original,eval_comp,aff_eval]

lemma orig_cardinal {s : Finset ℝ} {v : ℝ} (hv : v∈s) :
    cardinal (originalNodes s) (back v) = (cardinal s v).comp aff := by
  have hv' : back v∈originalNodes s := orig_mem.mpr (by rwa [forth_back])
  apply eq_of_eval_on (cardinal_deg hv')
  · have H := (natDegree_comp_le (p:=cardinal s v) (q:=aff)).trans (Nat.mul_le_mul_left _ aff_deg)
    rw [Nat.mul_one] at H
    exact H.trans_lt (by rw [original_card]; exact cardinal_deg hv)
  · intro x hx
    have H := orig_mem.mp hx
    rw [cardinal_delta hx,eval_comp,aff_eval,cardinal_delta H]
    by_cases h : back v=x
    · have h' : v=forth x := by rw [← h,forth_back]
      simp [h,h',back_forth]
    · have h' : v≠forth x := fun e=>h (by rw [e,back_forth])
      simp [h,h']

lemma orig_weight_eq {s : Finset ℝ} {v : ℝ} (hv : v∈s) (A B : ℝ) :
    originalWeight A B (originalNodes s) (back v) =
      (2:ℝ)^(A+B-1)*weight A B s v := by
  unfold originalWeight
  rw [orig_cardinal hv]
  simp only [eval_comp,aff_eval,forth]
  rw [orig_integral A B (fun t=>(cardinal s v).eval t),integral_cardinal]
  rfl

/-- Literal source-coordinate quadrature exactness with the actual coefficients. -/
theorem orig_exact (D : BetaFacts) {A B : ℝ} (ha : 0<A) (hb : 0<B)
    {s : Finset ℝ} {F : ℝ[X]} (hd : F.natDegree<(originalNodes s).card) :
    (∫ x,F.eval x ∂origMu A B)=∑ v∈originalNodes s,originalWeight A B (originalNodes s) v*F.eval v := by
  let G := F.comp revAff
  have hG : G.natDegree<s.card := by
    have H := (natDegree_comp_le (p:=F) (q:=revAff)).trans (Nat.mul_le_mul_left _ revAff_deg)
    rw [Nat.mul_one] at H
    rw [original_card] at hd
    exact H.trans_lt hd
  have E (x : ℝ) : F.eval x=G.eval ((1-x)/2) := by
    change F.eval x = G.eval (forth x)
    dsimp only [G]
    rw [eval_comp,revAff_eval,back_forth]
  have hi := interp_exact (beta_interval D ha hb) hG
  rw [show (fun x=>F.eval x)=(fun x=>G.eval ((1-x)/2)) from funext E,orig_integral A B (fun t=>G.eval t),hi,mul_sum]
  unfold originalNodes
  rw [Finset.sum_image (fun _ _ _ _ e=>back_inj e)]
  apply Finset.sum_congr rfl
  intro v hv
  change _ = originalWeight A B (originalNodes s) (back v)*F.eval (back v)
  rw [orig_weight_eq hv, integral_cardinal]
  unfold weight
  simp only [G,eval_comp,revAff_eval]
  ring

theorem orig_unique {s : Finset ℝ} {A B : ℝ} {w : ℝ→ℝ}
    (hex : ∀ F : ℝ[X], F.natDegree<s.card →
      (∫ x,F.eval x ∂origMu A B)=∑ v∈s,w v * F.eval v) :
    ∀ v∈s, w v=originalWeight A B s v := by
  intro v hv
  exact interp_unique hex hv

end
end JacobiQuad
