import Quadratic
import Curvature
import Literal
import Endpoint

noncomputable section
open Set Metric MeasureTheory
namespace RZ

-- All named external data are precise general theorems, not a hypothesis
-- about the existence of the novel belt counterexamples.
def SurfaceTheorem : Prop := ∀ n : ℕ, 2 ≤ n → SurfaceData n

def RubinTheorem : Prop := ∀ n : ℕ, 3 ≤ n → Odd n → RubinOdd n

def DensityTheorem : Prop := ∀ n : ℕ, 2 ≤ n → DensityCriterion n

def EvenWeilTheorem : Prop := ∀ n : ℕ, 2 ≤ n → _root_.Even n → EvenWeil n

-- Exact new theorem: a single smooth, positively curved, origin-symmetric
-- nonzonoid with local smooth positively curved zonoids on EVERY fixed-width
-- equatorial belt. Actual convex bodies are Wulff h and Wulff k; support
-- maxima and equality of exposed faces are explicitly part of the proof.
theorem odd_proper_belt_counterexample (sf : SurfaceTheorem) (rt : RubinTheorem)
    (dt : DensityTheorem)
    {n : ℕ} (hn : 3 ≤ n) (ho : Odd n) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ h : F n, ES h ∧ Body h ∧ PositiveHessian h ∧ ¬ Zonoid h ∧
      ∀ x : S n, ∃ k : F n, ES k ∧ Body k ∧ PositiveHessian k ∧ Zonoid k ∧
        ∀ u ∈ Belt ε x, h u = k u ∧ Face h u = Face k u := by
  have sd := sf n (by omega)
  have ri := rt n hn ho
  have dc := dt n (by omega)
  have rh := rolling_hessian n
  let ξ := pole (by omega : 0 < n)
  obtain ⟨d,hd,hcorr⟩ := finite_corrections sd ri ξ hε hε1
  let δ : ℝ := min d (1/((n:ℝ)+1)) / 2
  have hδ : 0 < δ := half_pos (lt_min hd (by positivity))
  have hδd : δ < d := by
    have H := min_le_left d (1/((n:ℝ)+1)); dsimp [δ]; linarith
  have hδn : δ < 1 / ((n:ℝ)+1) := by
    have H := min_le_right d (1/((n:ℝ)+1))
    have hp : 0 < 1/((n:ℝ)+1) := by positivity
    dsimp [δ]; linarith
  let g : F n := fun u => base ξ u - δ
  let h := C g
  have hg : ES g := (base_ES ξ).sub (ES.const δ)
  obtain ⟨hh,hbody,hcurv⟩ := baseline_geometry sd ri rh hn ξ hδ hδn
  have hnon : ¬ Zonoid h := by
    intro hz
    have he := (dc g hg).mp hz ξ
    change 0 ≤ base ξ ξ - δ at he
    rw [base_pole] at he; linarith
  refine ⟨h,hh,hbody,hcurv,hnon,?_⟩
  intro x
  obtain ⟨g',hg',hp,he⟩ := hcorr δ hδ hδd x
  let k := C g'
  obtain ⟨hk,hkb,hkh⟩ := positive_geometry sd ri rh (by omega) hg' hp
  have hz : Zonoid k := (dc g' hg').mpr (fun u => (hp u).le)
  have hEq : ∀ u ∈ Belt ε x, h u = k u := fun u hu => (he u hu).symm
  exact ⟨k,hk,hkb,hkh,hz,fun u hu => ⟨hEq u hu,face_eq_of_local_eq hbody.2.2.2.2 hkb.2.2.2.2 (isOpen_Belt ε x) hEq hu⟩⟩

-- Full original characterization, in actual support-face language.
def GoodWidth (n : ℕ) (ε : ℝ) : Prop := ∀ h : F n, Continuous h → Even h → Body h →
  (∀ x : S n, ∃ k : F n, Zonoid k ∧ Body k ∧ ∀ u ∈ Belt ε x, Face h u = Face k u) → Zonoid h

theorem no_proper_odd_width (sf : SurfaceTheorem) (rt : RubinTheorem)
    (dt : DensityTheorem) {n : ℕ} (hn : 3 ≤ n) (ho : Odd n)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) : ¬ GoodWidth n ε := by
  intro H
  obtain ⟨h,hh,hb,hc,hnz,hloc⟩ := odd_proper_belt_counterexample sf rt dt hn ho hε hε1
  apply hnz (H h hh.continuous hh.2 hb ?_)
  intro x; obtain ⟨k,hk,hkb,hkh,hz,he⟩ := hloc x
  exact ⟨k,hz,hkb,fun u hu => (he u hu).2⟩

theorem all_width_one {n : ℕ} (hn : 2 ≤ n) : GoodWidth n 1 := by
  intro h hc he hb hl
  apply width_one_faces hn hc hb.2.2.2.2
  intro x; obtain ⟨k,hk,hkb,hEq⟩ := hl x
  exact ⟨k,hk,hEq⟩

-- Sharp threshold in the stated range, with endpoint included separately.
theorem odd_sharp_threshold (sf : SurfaceTheorem) (rt : RubinTheorem)
    (dt : DensityTheorem) {n : ℕ} (hn : 3 ≤ n) (ho : Odd n)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) : GoodWidth n ε ↔ ε = 1 := by
  constructor
  · intro H; by_contra hne
    exact no_proper_odd_width sf rt dt hn ho hε (lt_of_le_of_ne hε1 hne) H
  · intro he; rw [he]; exact all_width_one (by omega)

-- The prior even-dimensional answer is only recorded as a consequence of
-- the known qualitative theorem, not counted as a new independent result.
theorem even_all_positive_widths (ew : EvenWeilTheorem) {n : ℕ} (hn : 2 ≤ n) (he : _root_.Even n)
    {ε : ℝ} (hε : 0 < ε) : GoodWidth n ε := by
  intro h hc he' hb hl
  exact even_any_width (ew n hn he) hc he' hb hε hl


-- A second formulation quantifies over arbitrary actual sets, not just
-- Wulff descriptions. The proof of equivalence explicitly uses separation.
open scoped RealInnerProductSpace in
def ActualFace {n : ℕ} (K : Set (E n)) (h : F n) (u : S n) : Set (E n) :=
  {p | p ∈ K ∧ ⟪p,(u : E n)⟫ = h u}

def ActualGoodWidth (n : ℕ) (ε : ℝ) : Prop :=
  ∀ (K : Set (E n)) (h : F n), ActualBody K → ActualSupport K h →
    (∀ x : S n, ∃ (L : Set (E n)) (k : F n), ActualBody L ∧ ActualSupport L k ∧ Zonoid k ∧
      ∀ u ∈ Belt ε x, ActualFace K h u = ActualFace L k u) → Zonoid h

theorem goodWidth_iff_actual {n : ℕ} {ε : ℝ} : GoodWidth n ε ↔ ActualGoodWidth n ε := by
  constructor
  · intro H K h hb hs hloc
    obtain ⟨hK,hbody,hc,he⟩ := actual_body_bridge hb hs
    apply H h hc he hbody
    intro x; obtain ⟨L,k,hLb,hLs,hz,hfaces⟩ := hloc x
    obtain ⟨hL,hkb,hkc,hke⟩ := actual_body_bridge hLb hLs
    exact ⟨k,hz,hkb,fun u hu => by simpa [ActualFace,Face,hK,hL] using hfaces u hu⟩
  · intro H h hc he hb hl
    have hb' : ActualBody (Wulff h) := ⟨hb.1,hb.2.1,hb.2.2.1,hb.2.2.2.1⟩
    apply H (Wulff h) h hb' (support_max hb.2.2.2.2)
    intro x; obtain ⟨k,hz,hkb,hf⟩ := hl x
    have hk' : ActualBody (Wulff k) := ⟨hkb.1,hkb.2.1,hkb.2.2.1,hkb.2.2.2.1⟩
    exact ⟨Wulff k,k,hk',support_max hkb.2.2.2.2,hz,hf⟩

theorem actual_odd_sharp_threshold (sf : SurfaceTheorem) (rt : RubinTheorem)
    (dt : DensityTheorem) {n : ℕ} (hn : 3 ≤ n) (ho : Odd n)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) : ActualGoodWidth n ε ↔ ε = 1 :=
  goodWidth_iff_actual.symm.trans (odd_sharp_threshold sf rt dt hn ho hε hε1)

theorem actual_width_one {n : ℕ} (hn : 2 ≤ n) : ActualGoodWidth n 1 :=
  goodWidth_iff_actual.mp (all_width_one hn)

theorem actual_even_positive_widths (ew : EvenWeilTheorem) {n : ℕ} (hn : 2 ≤ n) (he : _root_.Even n)
    {ε : ℝ} (hε : 0 < ε) : ActualGoodWidth n ε :=
  goodWidth_iff_actual.mp (even_all_positive_widths ew hn he hε)

#print axioms RZ.actual_support_Wulff
#print axioms RZ.actual_body_bridge
#print axioms RZ.face_subset_boundary
#print axioms RZ.goodWidth_iff_actual
#print axioms RZ.actual_odd_sharp_threshold
#print axioms RZ.actual_width_one
#print axioms RZ.actual_even_positive_widths

#print axioms RZ.rolling_hessian
#print axioms RZ.line_second_eq_hessian
#print axioms RZ.line_support_second_nonneg
#print axioms RZ.line_norm_second
#print axioms RZ.local_correction
#print axioms RZ.finite_corrections
#print axioms RZ.cosine_support
#print axioms RZ.support_max
#print axioms RZ.body_of_positive
#print axioms RZ.quadratic_support
#print axioms RZ.baseline_geometry
#print axioms RZ.positive_geometry
#print axioms RZ.face_eq_of_local_eq
#print axioms RZ.support_eq_of_face_eq
#print axioms RZ.dense_width_one
#print axioms RZ.continuous_cosMeasure
#print axioms RZ.width_one
#print axioms RZ.width_one_faces
#print axioms RZ.odd_proper_belt_counterexample
#print axioms RZ.no_proper_odd_width
#print axioms RZ.all_width_one
#print axioms RZ.odd_sharp_threshold
#print axioms RZ.even_all_positive_widths
end RZ
