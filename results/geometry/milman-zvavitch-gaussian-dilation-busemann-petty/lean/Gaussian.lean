import Result

namespace MZ
open Real MeasureTheory Set Filter Function Metric
open scoped ContDiff Topology InnerProductSpace Pointwise
noncomputable section

def gaussianFactor (n:ℕ) : ℝ := ((Real.sqrt (2*Real.pi))⁻¹)^n
theorem gaussianFactor_pos (n:ℕ) : 0<gaussianFactor n :=
  pow_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))) _

/-- Literal standard Gaussian normalizations in ambient and subspace
dimensions respectively, matching the 2008 question. -/
def gaussianMass {n:ℕ} (K:Set (Vec n)) : ℝ := gaussianFactor n*ambientMass gauss K
def gaussianSection {n:ℕ} (u:Sphere n) (K:Set (Vec n)) : ℝ :=
  gaussianFactor (n-1)*sectionMass u gauss K

theorem ambient_const_mul {n:ℕ} (c:ℝ) (f:ℝ→ℝ) (K:Set (Vec n)) :
    ambientMass (fun t=>c*f t) K=c*ambientMass f K := by
  unfold ambientMass
  exact integral_const_mul _ _

theorem section_const_mul {n:ℕ} (c:ℝ) (f:ℝ→ℝ) (u:Sphere n) (K:Set (Vec n)) :
    sectionMass u (fun t=>c*f t) K=c*sectionMass u f K := by
  unfold sectionMass
  exact integral_const_mul _ _

theorem counterexample_pos_scale {n:ℕ} {f:ℝ→ℝ} {c:ℝ} (hc:0<c)
    (h:Counterexample n f) : Counterexample n (fun t=>c*f t) := by
  obtain ⟨P,Q,hP,hQ,sP,sQ,hsec,hrev,htrunc⟩:=h
  refine ⟨P,Q,hP,hQ,sP,sQ,?_,?_,htrunc⟩
  · intro u r hr
    rw [section_const_mul,section_const_mul]
    exact mul_le_mul_of_nonneg_left (hsec u r hr) hc.le
  · rw [ambient_const_mul,ambient_const_mul]
    exact mul_lt_mul_of_pos_left hrev hc

/-- Exact ordinary Gaussian comparison prior, Zvavitch 2004,
Adv. Math. 188:124–136, 10.1016/j.aim.2003.10.002. No dilation
theorem assumed. Usual Busemann–Petty range n≥2. -/
def GaussianOrdinary : Prop :=
  ∀ n:ℕ, 2≤n → n≤4 → ∀ K L:Set (Vec n), Body K → Body L →
    (∀u:Sphere n,gaussianSection u K≤gaussianSection u L) →
      gaussianMass K≤gaussianMass L

def GaussianDilation (n:ℕ) : Prop :=
  ∀ K L:Set (Vec n), Body K → Body L →
    (∀u:Sphere n,∀r>0,gaussianSection u (dilation r K)≤gaussianSection u (dilation r L)) →
      gaussianMass K≤gaussianMass L

theorem dilation_one {n:ℕ} (K:Set (Vec n)) : dilation 1 K=K := by simp [dilation]

theorem gaussian_low (h:GaussianOrdinary) {n:ℕ} (hn:2≤n) (hn':n≤4) :
    GaussianDilation n := by
  intro K L hK hL hd
  apply h n hn hn' K L hK hL
  intro u
  simpa only [dilation_one] using hd u 1 zero_lt_one

theorem gaussian_high
    (p:∀ N:ℕ,0<N→Nonempty (PolarData N))
    (geo:∀ N:ℕ,0<N→GeometryInputs N) {n:ℕ} (hn:5≤n) :
    ¬GaussianDilation n := by
  obtain ⟨P,Q,hP,hQ,sP,sQ,hsec,hrev,htrunc⟩:=
    milman_zvavitch_all_dimensions p geo hn gaussDensity
  intro h
  have hh:=h P Q hP hQ (fun u r hr=>mul_le_mul_of_nonneg_left (hsec u r hr) (gaussianFactor_pos _).le)
  exact (not_le_of_gt (mul_lt_mul_of_pos_left hrev (gaussianFactor_pos n))) hh

/-- In the usual dimension range n≥2, complete Gaussian dilation
classification (the previously open 5,6 included). -/
theorem gaussian_dilation_exact
    (p:∀ N:ℕ,0<N→Nonempty (PolarData N))
    (geo:∀ N:ℕ,0<N→GeometryInputs N) (prior:GaussianOrdinary)
    {n:ℕ} (hn:2≤n) : GaussianDilation n ↔ n≤4 := by
  constructor
  · intro h
    by_contra hn'
    exact gaussian_high p geo (by omega) h
  · exact gaussian_low prior hn

/-- Q3 of Lafi–Zvavitch, including the rotation-invariant log-concave
case: the same normalized ambient Gaussian density in all subspaces.
The previous result used the usual dimension-normalized Gaussian
section; multiplying by either positive normalization preserves order. -/
theorem lafi_zvavitch_rotation_invariant
    (p:∀ N:ℕ,0<N→Nonempty (PolarData N))
    (geo:∀ N:ℕ,0<N→GeometryInputs N) {n:ℕ} (hn:5≤n) :
    Counterexample n (fun t=>gaussianFactor n*gauss t) ∧
    ConvexOn ℝ univ (fun x:Vec n=>‖x‖^2/2) := by
  exact ⟨counterexample_pos_scale (gaussianFactor_pos n)
    (milman_zvavitch_all_dimensions p geo hn gaussDensity),gaussian_potential_convex n⟩

end
end MZ
