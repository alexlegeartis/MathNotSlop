import Polygon
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
open scoped ENNReal
open Set Filter Topology MeasureTheory
namespace CS
noncomputable section

/-- Euclidean (full, not relative) Caccioppoli–De Giorgi perimeter.
    The product topology is the usual plane topology; the unit-vector
    constraint is explicitly the Euclidean squared norm, not the sup norm. -/
def TestField := {f : Point→Point // ContDiff ℝ 1 f ∧ HasCompactSupport f ∧
  ∀ p : Point,(f p).1^2+(f p).2^2≤1}
def divg (f : Point→Point) (p : Point) : ℝ :=
  (fderiv ℝ f p (1,0)).1+(fderiv ℝ f p (0,1)).2
def ePerim (E : Set Point) : ℝ≥0∞ :=
  ⨆ f : TestField, ENNReal.ofReal (∫ p in E,divg f.1 p)
def perimeter (E : Set Point) : ℝ := (ePerim E).toReal

/-- Positive-area Lebesgue-measurable finite-perimeter subsets. NullMeasurableSet
    represents the completion of the Borel measure. -/
def Adm (U E : Set Point) : Prop :=
  E⊆U ∧ NullMeasurableSet E volume ∧ 0<area E ∧ ePerim E≠∞
def ratio (p : ℝ) (E : Set Point) : ℝ := perimeter E/(area E)^p
def Cheeger (U : Set Point) (p : ℝ) (E : Set Point) : Prop :=
  Adm U E ∧ ∀ F, Adm U F → ratio p E≤ratio p F
def energy (k : ℝ) (E : Set Point) : ℝ := perimeter E-k*area E
def MinF (U : Set Point) (k : ℝ) (E : Set Point) : Prop :=
  Adm U E ∧ ∀ F, Adm U F → energy k E≤energy k F
def OptVolume (U : Set Point) (p v : ℝ) : Prop := ∃ E,Cheeger U p E ∧ area E=v

/-- Standard area and perimeter of Euclidean disks. -/
def DiskInput : Prop := ∀ (r : ℝ),0<r → ∀ p : Point,
  area (ball r p)=Real.pi*r^2 ∧ ePerim (ball r p)≠∞ ∧ perimeter (ball r p)=2*Real.pi*r
/-- Classical planar full-perimeter isoperimetric inequality. -/
def IsoInput : Prop := ∀ E : Set Point, NullMeasurableSet E volume →
  volume E≠∞ → ePerim E≠∞ → 2*Real.sqrt Real.pi*Real.sqrt (area E)≤perimeter E
/-- A bounded domain with simple polygon boundary has finite distributional
    perimeter (its perimeter is its polygonal boundary length). -/
def PolygonPerimInput : Prop := ∀ n : ℕ, ∀ [NeZero n],3≤n →
  ∀ v : Fin n→Point,Frame v → ∀ U : Set Point,Jordan U →
    frontier U=⋃ i : Fin n,axisEdge (v i) (v (i+1)) → ePerim U≠∞

/-- Caroccia–Saracco 2023 Prop.3.1 (p≥1/2), specialized to p≥1:
    existence and inball-volume bound for any optimum. -/
def CSExistInput : Prop := ∀ U : Set Point,IsOpen U → Bornology.IsBounded U →
  0<area U → ∀ p : ℝ,1≤p →
    (∃ E,Cheeger U p E) ∧ (∀ E,Cheeger U p E → Real.pi*(R U)^2≤area E)

/-- Caroccia–Saracco 2023 Theorem 2.5(2): sequential compactness of the
    multivalued optimal-volume map on a no-neck Jordan domain. -/
def NonBall (U : Set Point) : Prop := ∀ r>0,∀ c : Point,U≠ball r c
def CSCompactInput : Prop := ∀ U : Set Point, Jordan U → volume (frontier U)=0 → NoNeck U → NonBall U →
  ∀ (u v : ℕ→ℝ) (p : ℝ), (∀ n,1≤u n) → 1≤p → Tendsto u atTop (𝓝 p) →
    (∀ n,OptVolume U (u n) (v n)) →
    ∃ (q : ℝ) (φ : ℕ→ℕ), StrictMono φ ∧ OptVolume U p q ∧ Tendsto (v∘φ) atTop (𝓝 q)

/-- LS Prop.2.2 (no handles under no-necks at slightly larger radii),
    Thm.2.3(i),(ii). At κ=1/r greater than the ordinary Cheeger constant,
    minimal/maximal prescribed-curvature minimizers are the radius-r sweeps
    of the closure of the interior of the erosion and the entire erosion.
    The strict competitor premise only identifies κ>h, not these minimizers. -/
def LSExtremesInput : Prop := ∀ U : Set Point, Jordan U → volume (frontier U)=0 → NoNeck U →
  ∀ r : ℝ,0<r → r<R U → (interior (Center U r)).Nonempty →
    (∃ F,Adm U F ∧ ratio 1 F<1/r) →
    MinF U (1/r) (Sweep r (closure (interior (Center U r)))) ∧
    MinF U (1/r) (Sweep r (Center U r))

/-- LS Theorem 2.4 and CS Theorem 3.3: uniqueness of prescribed curvature
    for an isoperimetric volume at least the inball volume and strictly
    below the domain volume. This form restricts to κ,λ≥ordinary Cheeger
    constant and positive-set global minimizers. The source's lower-volume
    cutoff at κ=h is satisfied by the stated inball-volume hypothesis. -/
def LSUniquenessInput : Prop := ∀ U : Set Point, Jordan U → volume (frontier U)=0 → NoNeck U →
  ∀ H, Cheeger U 1 H → ∀ k l : ℝ,
    1/R U≤k → 1/R U≤l → ratio 1 H≤k → ratio 1 H≤l →
    ∀ E F, MinF U k E → MinF U l F → area E=area F →
      Real.pi*(R U)^2≤area E → area E<area U → k=l

lemma Ω_adm (priorJ : PolygonJordanInput) (priorP : PolygonPerimInput) : Adm Ω Ω := by
  refine ⟨Subset.rfl,Ω_open.measurableSet.nullMeasurableSet,by rw [area_Ω]; norm_num,?_⟩
  apply priorP 8 (by norm_num) vertex frame_vertex Ω (Ω_jordan priorJ)
  rw [frontier_Ω,Boundary]
  simp_rw [edge_is_box]
lemma ball_open (r : ℝ) (p : Point) : IsOpen (ball r p) := isOpen_lt (by unfold sqDist; fun_prop) continuous_const
lemma unit_adm (prior : DiskInput) : Adm Ω (ball 1 (-1,0)) := by
  have H := prior 1 (by norm_num) (-1,0)
  refine ⟨unit_center,(ball_open _ _).measurableSet.nullMeasurableSet,?_,H.2.1⟩
  rw [H.1]; positivity [Real.pi_pos]
lemma unit_ratio (prior : DiskInput) : ratio 1 (ball 1 (-1,0))=2 := by
  have H := prior 1 (by norm_num) (-1,0)
  unfold ratio
  rw [H.1,H.2.2,Real.rpow_one]
  norm_num
lemma Ω_nonBall (prior : DiskInput) : NonBall Ω := by
  intro r hr c he
  have hc : c∈C r := by change ball r c⊆Ω; rw [he]
  have hb := radius_bound hr hc
  have hsq := (sq_le_sq₀ hr.le (show 0≤(65/64:ℝ) by norm_num)).mpr (by norm_num [a] at hb; exact hb)
  have h1 := mul_le_mul_of_nonneg_left hsq Real.pi_pos.le
  have h2 := mul_lt_mul_of_pos_right Real.pi_lt_four (show 0<(65/64:ℝ)^2 by norm_num)
  have ha := (prior r hr c).1
  rw [←he,area_Ω] at ha
  nlinarith
lemma area_pos {U E : Set Point} (h : Adm U E) : 0<area E := h.2.2.1
lemma area_le_M {E : Set Point} (h : Adm Ω E) : area E≤9 := by
  rw [←area_Ω]
  exact area_mono h.1 Subset.rfl
lemma P_nonneg (E : Set Point) : 0≤perimeter E := ENNReal.toReal_nonneg
lemma P_positive {E : Set Point} (prior : IsoInput) (h : Adm Ω E) : 0<perimeter E :=
  (mul_pos (by positivity [Real.pi_pos]) (Real.sqrt_pos.mpr (area_pos h))).trans_le
    (prior E h.2.1 (finite_subΩ h.1) h.2.2.2)
lemma ratio_pos {p : ℝ} {E : Set Point} (prior : IsoInput) (h : Adm Ω E) : 0<ratio p E :=
  div_pos (P_positive prior h) (Real.rpow_pos_of_pos (area_pos h) _)
lemma ratio_one {E : Set Point} : ratio 1 E=perimeter E/area E := by unfold ratio; rw [Real.rpow_one]
lemma ordinary_minF {H : Set Point} (h : Cheeger Ω 1 H) : MinF Ω (ratio 1 H) H := by
  refine ⟨h.1,?_⟩
  intro F hF
  have hf := h.2 F hF
  rw [ratio_one (E:=F)] at hf
  have hF' := (le_div_iff₀ (area_pos hF)).mp hf
  unfold energy
  have he : perimeter H-ratio 1 H*area H=0 := by
    rw [ratio_one]; field_simp [(area_pos h.1).ne']; ring
  rw [he]; linarith

end
end CS
