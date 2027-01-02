import Base
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
noncomputable section
open scoped BigOperators InnerProductSpace
open Set Filter Topology
namespace MP
variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {e : I → H} (he : Orthonormal ℝ e)
lemma N_nonneg (p : H × ℝ) : 0 ≤ N e p := by
  unfold N
  exact (abs_nonneg _).trans ((le_max_right _ _).trans (le_max_left _ _))
lemma N_lower (p : H × ℝ) : ‖p‖/2 ≤ N e p := by
  rw [Prod.norm_def, ← max_div_div_right (by norm_num : 0 ≤ (2:ℝ))]
  apply max_le
  · exact (le_max_left _ _).trans (le_max_left _ _)
  · rw [Real.norm_eq_abs]
    exact (by linarith [abs_nonneg p.2] : |p.2|/2 ≤ |p.2|).trans
      ((le_max_right _ _).trans (le_max_left _ _))
include he
lemma N_upper (p : H × ℝ) : N e p ≤ 3 * ‖p‖ := by
  have hx : ‖p.1‖ ≤ ‖p‖ := by rw [Prod.norm_def]; exact le_max_left _ _
  have ht : |p.2| ≤ ‖p‖ := by rw [Prod.norm_def, Real.norm_eq_abs]; exact le_max_right _ _
  unfold N
  refine max_le (max_le ?_ ?_) (max_le ?_ ?_)
  · linarith [norm_nonneg p]
  · linarith [norm_nonneg p]
  · linarith [W_bound he p.1, neg_le_abs p.2]
  · linarith [W_bound he (-p.1), norm_neg p.1, le_abs_self p.2]
lemma N_zero : N e (0 : H × ℝ) = 0 := by
  apply le_antisymm
  · simpa using N_upper he (0 : H × ℝ)
  · exact N_nonneg _
lemma N_eq_zero (p : H × ℝ) : N e p = 0 ↔ p = 0 := by
  constructor
  · intro h
    apply norm_eq_zero.mp
    linarith [N_lower (e:=e) p, norm_nonneg p]
  · rintro rfl; exact N_zero he
omit he in
lemma N_neg (p : H × ℝ) : N e (-p) = N e p := by
  simp only [N, Prod.fst_neg, Prod.snd_neg, norm_neg, abs_neg, neg_neg, sub_neg_eq_add, ← sub_eq_add_neg]
  rw [max_comm (Wt e (-p.1) + p.2) (Wt e p.1 - p.2)]
lemma N_add (p q : H × ℝ) : N e (p+q) ≤ N e p + N e q := by
  have hp := (N_le_iff he p _).1 le_rfl
  have hq := (N_le_iff he q _).1 le_rfl
  apply (N_le_iff he _ _).2
  simp only [Prod.fst_add, Prod.snd_add]
  refine ⟨?_,?_,?_,?_⟩
  · linarith [norm_add_le p.1 q.1, hp.1, hq.1]
  · exact (abs_add_le ..).trans (add_le_add hp.2.1 hq.2.1)
  · intro k u; rw [F_add]; linarith [hp.2.2.1 k u,hq.2.2.1 k u]
  · intro k u; rw [F_add]; linarith [hp.2.2.2 k u,hq.2.2.2 k u]
lemma N_smul_nonneg {a : ℝ} (ha : 0 ≤ a) (p : H × ℝ) :
    N e (a • p) = a * N e p := by
  change N e (a • p.1, a*p.2) = a * N e p
  simp only [N,Prod.fst,Prod.snd,norm_smul,Real.norm_eq_abs,abs_of_nonneg ha,abs_mul, ← smul_neg,W_smul_nonneg he ha]
  rw [mul_max_of_nonneg _ _ ha, mul_max_of_nonneg _ _ ha, mul_max_of_nonneg _ _ ha]
  congr 1 <;> congr 1 <;> ring
lemma N_smul (a : ℝ) (p : H × ℝ) : N e (a • p) = |a| * N e p := by
  rcases le_or_gt 0 a with ha|ha
  · rw [abs_of_nonneg ha, N_smul_nonneg he ha]
  · rw [abs_of_neg ha, ← N_smul_nonneg he (neg_nonneg.mpr ha.le), neg_smul, N_neg]
lemma N_lipschitz (p q : H × ℝ) : |N e p - N e q| ≤ 3 * ‖p-q‖ := by
  have h1 := N_add he (p-q) q
  have h2 := N_add he (q-p) p
  rw [sub_add_cancel] at h1 h2
  rw [← neg_sub p q, N_neg] at h2
  rw [abs_le]
  constructor <;> linarith [N_upper he (p-q)]
lemma N_continuous : Continuous (N e) := by
  have H : LipschitzWith (3 : NNReal) (N e) := by
    apply LipschitzWith.of_dist_le_mul
    intro p q
    simpa [Real.dist_eq, dist_eq_norm] using N_lipschitz he p q
  exact H.continuous
def Hull (A : Set (H × ℝ)) : Set (H × ℝ) := closure (convexHull ℝ A)
lemma mem_Hull {A : Set (H × ℝ)} {a : H × ℝ} (ha : a ∈ A) :
    a ∈ Hull A := subset_closure (subset_convexHull ℝ A ha)
lemma convex_Hull (A : Set (H × ℝ)) : Convex ℝ (Hull A) :=
  (convex_convexHull ℝ A).closure
lemma closed_Hull (A : Set (H × ℝ)) : IsClosed (Hull A) := isClosed_closure
lemma convex_ball (b : H × ℝ) (r : ℝ) : Convex ℝ {a : H × ℝ | N e (a-b) ≤ r} := by
  intro x hx y hy a c ha hc hac
  change N e (a • x+c • y-b) ≤ r
  change N e (x-b) ≤ r at hx
  change N e (y-b) ≤ r at hy
  have h : a • x+c • y-b = a • (x-b)+c • (y-b) := by
    calc
      _ = a • x+c • y-(a • b+c • b) := by rw [← add_smul,hac,one_smul]
      _ = _ := by simp only [smul_sub]; abel
  rw [h]
  calc
    _ ≤ N e (a • (x-b)) + N e (c • (y-b)) := N_add he _ _
    _ = a * N e (x-b) + c * N e (y-b) := by rw [N_smul_nonneg he ha, N_smul_nonneg he hc]
    _ ≤ a*r+c*r := add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hc)
    _ = r := by rw [← add_mul, hac, one_mul]
lemma closed_ball (b : H × ℝ) (r : ℝ) :
    IsClosed {a : H × ℝ | N e (a-b) ≤ r} :=
  isClosed_le ((N_continuous he).comp (continuous_id.sub continuous_const)) continuous_const
lemma Hull_ball {A : Set (H × ℝ)} {b : H × ℝ} {D : ℝ}
    (h : ∀ a ∈ A, N e (a-b) ≤ D) (a : H × ℝ) (ha : a ∈ Hull A) :
    N e (a-b) ≤ D :=
  closure_minimal (convexHull_min h (convex_ball he b D)) (closed_ball he b D) ha
lemma Hull_diam {A : Set (H × ℝ)} {D : ℝ}
    (h : ∀ a ∈ A, ∀ b ∈ A, N e (a-b) ≤ D)
    {a b : H × ℝ} (ha : a ∈ Hull A) (hb : b ∈ Hull A) :
    N e (a-b) ≤ D := by
  have h' : ∀ x ∈ A, N e (x-b) ≤ D := by
    intro x hx
    have H := Hull_ball he (fun y hy => h y hy x hx) b hb
    rw [← neg_sub b x,N_neg]
    exact H
  exact Hull_ball he h' a ha
end MP
