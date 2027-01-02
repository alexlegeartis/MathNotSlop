import Rescale
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
open Finset Set Real BigOperators
namespace Tk
noncomputable section
/-- Actual regular unit-circle disk centres (indices 0 through n−1). -/
def vertex (n : ℕ) (i : Fin n) : ℂ :=
  Complex.exp ((2*(π:ℂ)*(i.val:ℂ)/(n:ℂ))*Complex.I)
/-- Tkachev's polarised disk matrix, published equation (1.1). -/
def Qentry (n : ℕ) (r : ℝ) (i j : Fin n) : ℂ :=
  -(∏ l : Fin n, (vertex n i-vertex n l)*star (vertex n j-vertex n l)-(r:ℂ)^2)
def Positive (n : ℕ) (r : ℝ) : Prop :=
  ∀ ξ : Fin n→ℂ, ξ≠0 → 0<(∑ i : Fin n,∑ j : Fin n,Qentry n r i j*ξ i*star (ξ j)).re
/-- Maximal radius, equation (2.2); all smaller positive radii must be positive collections. -/
def rho (n : ℕ) : ℝ := sSup {R : ℝ | 0<R ∧ ∀ r∈Ioo 0 R,Positive n r}
def angle (n : ℕ) : ℝ := π/(n:ℝ)
def aN (n : ℕ) : ℝ := (sin (angle n))^2
def beta (n : ℕ) : ℝ := rho n/sin (angle n)
def asc (x : ℝ) (r : ℕ) : ℝ := ∏ j∈range r, (x+j)
/-- DLMF 18.5.7 finite Jacobi expansion; valid also at the parameter −1,
where the second hypergeometric representation would have a zero denominator. -/
def jac (m : ℕ) (α β x : ℝ) : ℝ :=
  ∑ r∈range (m+1), (asc ((m:ℝ)+α+β+1) r * asc (α+r+1) (m-r) /
    ((r.factorial:ℝ)*((m-r).factorial:ℝ))) * ((x-1)/2)^r
/-- Precisely typed established Jacobi identities and root location.
Reflect: Tkachev (6.1), deflate: (7.5), normalize: DLMF 18.5.7 (finite
coefficient ratio, P_k^(1,b)(1)=k+1), root location: DLMF 18.16(ii), 18.2(vi). -/
structure JacobiInput : Prop where
  reflect : ∀ m α β x, jac m α β x = (-1:ℝ)^m*jac m β α (-x)
  deflate : ∀ (m b : ℕ) (x : ℝ), 1≤m →
    (m:ℝ)*jac m (-1) b x = ((m:ℝ)+b)*((x-1)/2)*jac (m-1) 1 b x
  normalize : ∀ (k b : ℕ) (y : ℝ), jac k 1 b (1-2*y)=((k:ℝ)+1)*F k b y
  zeros : ∀ (k b : ℕ) (y : ℝ), 1≤k → jac k 1 b (1-2*y)=0 → 0<y ∧ y<1
/-- Established exact critical-radius characterization, not the requested monotonicity.
Theorem 2.1, equation 4.20 and proof p1926; Corollary 7.2. -/
structure TkachevInput : Prop where
  radius_three : rho 3=1
  radius_pos : ∀ n, 2≤n → 0<rho n
  root : ∀ (m b : ℕ), 2≤m → b≤1 →
    jac m b (-1) (2*(rho (2*m+b))^2-1)=0
  least : ∀ (m b : ℕ), 2≤m → b≤1 → ∀ y∈Ioo 0 ((rho (2*m+b))^2),
    jac m b (-1) (2*y-1)≠0
  overlap_gt : ∀ n, 2≤n → 1<beta n
lemma jac_bridge (J : JacobiInput) (k b : ℕ) (y : ℝ) :
    jac (k+1) b (-1) (2*y-1) =
      (-1:ℝ)^(k+1)*(-((k:ℝ)+1+b)*y*F k b y) := by
  rw [J.reflect,show -(2*y-1)=1-2*y by ring]
  congr 1
  have E := J.deflate (k+1) b (1-2*y) (by omega)
  rw [Nat.add_sub_cancel,J.normalize] at E
  push_cast at E
  have hk : (k:ℝ)+1≠0 := by positivity
  apply (mul_left_cancel₀ hk)
  linear_combination E
lemma raw_root_iff (J : JacobiInput) (k b : ℕ) {y : ℝ} (hy : 0<y) :
    jac (k+1) b (-1) (2*y-1)=0 ↔ F k b y=0 := by
  rw [jac_bridge J]
  have h : (-( (k:ℝ)+1+b)*y:ℝ)≠0 :=
    mul_ne_zero (neg_ne_zero.mpr (by positivity)) hy.ne'
  rw [mul_eq_zero,or_iff_right (pow_ne_zero _ (by norm_num : (-1:ℝ)≠0)),mul_eq_zero,or_iff_right h]
lemma root_data (J : JacobiInput) (T : TkachevInput) {k b : ℕ}
    (hk : 1≤k) (hb : b≤1) : FirstRoot k b ((rho (2*(k+1)+b))^2) := by
  let r := rho (2*(k+1)+b)
  have hr : 0<r := T.radius_pos _ (by omega)
  have H := T.root (k+1) b (by omega) hb
  have e : F k b (r^2)=0 := (raw_root_iff J k b (pow_pos hr 2)).mp H
  have hj : jac k 1 b (1-2*r^2)=0 := by rw [J.normalize,e,mul_zero]
  have hz := J.zeros k b (r^2) hk hj
  refine ⟨hz.1,hz.2,e,?_⟩
  intro x hx hzero
  exact T.least (k+1) b (by omega) hb x hx ((raw_root_iff J k b hx.1).mpr hzero)
lemma angle_pos {n : ℕ} (h : 2≤n) : 0<angle n := by
  exact div_pos pi_pos (by exact_mod_cast (show 0<n by omega))
lemma angle_lt_pi {n : ℕ} (h : 2≤n) : angle n<π := by
  unfold angle
  apply (div_lt_iff₀ (by exact_mod_cast (show 0<n by omega) : 0<(n:ℝ))).mpr
  have hn : (1:ℝ)<n := by exact_mod_cast (show 1<n by omega)
  nlinarith [mul_pos (sub_pos.mpr hn) pi_pos]
lemma sin_angle_pos {n : ℕ} (h : 2≤n) : 0<sin (angle n) := sin_pos_of_pos_of_lt_pi (angle_pos h) (angle_lt_pi h)
lemma aN_pos {n : ℕ} (h : 2≤n) : 0<aN n := pow_pos (sin_angle_pos h) 2
lemma beta_pos (T : TkachevInput) {n : ℕ} (h : 2≤n) : 0<beta n :=
  div_pos (T.radius_pos n h) (sin_angle_pos h)
lemma beta_sq (n : ℕ) (h : 2≤n) : aN n*(beta n)^2=(rho n)^2 := by
  unfold aN beta; field_simp [(sin_angle_pos h).ne'] <;> ring
end
end Tk
