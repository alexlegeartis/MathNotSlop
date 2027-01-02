import Surface
import Ramification

noncomputable section
open Set Filter Topology Polynomial
open scoped Polynomial
namespace HB

def hRat (t : ℚ) : ℝ := Real.log ((max t.num.natAbs t.den : ℕ):ℝ)

theorem hRat_nat {u : ℕ} (h : 0<u) : hRat (u:ℚ)=L u := by
  unfold hRat L
  simp [Rat.num_natCast,Rat.den_natCast,max_eq_left (show 1≤u by omega)]

def escapes (U V : ℕ→ℕ) : Prop := Tendsto (fun n=>max (U n) (V n)) atTop atTop

theorem bad_escapes {k l : ℕ} (hk : 3≤k) (hl : 3≤l) (s : BadSeq k l) : escapes s.U s.V := by
  apply tendsto_atTop.2
  intro M
  have hbig := s.large.eventually_ge_atTop (((k:ℝ)+(l:ℝ))*L (max M 1)+1)
  filter_upwards [hbig] with i hi
  by_contra! h
  have hg := s.good i
  have hu : s.U i≤max M 1 := (le_max_left _ _).trans (h.le.trans (le_max_left _ _))
  have hv : s.V i≤max M 1 := (le_max_right _ _).trans (h.le.trans (le_max_left _ _))
  have hlu : L (s.U i)≤L (max M 1) := Real.log_le_log (by exact_mod_cast (show 0<s.U i by have hh:=hg.1; omega)) (by exact_mod_cast hu)
  have hlv : L (s.V i)≤L (max M 1) := Real.log_le_log (by exact_mod_cast (show 0<s.V i by have hh:=hg.2.1; omega)) (by exact_mod_cast hv)
  have hh := log_P_upper (by omega : 0<k) (by omega : 0<l) hg
  have h1 := mul_le_mul_of_nonneg_left hlu (Nat.cast_nonneg (α:=ℝ) k)
  have h2 := mul_le_mul_of_nonneg_left hlv (Nat.cast_nonneg (α:=ℝ) l)
  nlinarith only [hi,h1,h2,hh]

/-- Rational parametrization consequence of Siegel, after selecting a
    geometric irreducible component with infinitely many ordinary
    integral points, removing singular points, then using a rational
    smooth point on the genus-zero normalization. The source pair
    has a genuine birational rational parametrization and at most
    two geometric poles of the two coordinate functions. -/
structure ParamData (U V : ℕ→ℕ) where
  x : RF
  y : RF
  t : ℕ→ℚ
  sel : ℕ→ℕ
  sub : Tendsto sel atTop atTop
  vx : ∀ i,val x (t i)=(U (sel i):ℚ)
  vy : ∀ i,val y (t i)=(V (sel i):ℚ)
  prim : birational x y
  finPole : (poles x ∪ poles y).Finite
  fewPole : (poles x ∪ poles y).ncard≤2

def SiegelParam : Prop :=
  ∀ (U V : ℕ→ℕ), escapes U V → ∀ q : PlanePolynomial, q≠0 →
    (∀ᶠ i in atTop,evalXY q (U i) (V i)=0) → Nonempty (ParamData U V)

/-- Classical Weil-height functoriality on P¹ for our actual rational
    functions, using hRat with ordinary primitive rational coordinates. -/
def WeilHeight : Prop :=
  ∀ f : RF, ∃ C : ℝ, 0≤C ∧ ∀ t : ℚ,regular f t →
    |hRat (val f t)-(dgr f:ℝ)*hRat t|≤C

/-- Conditional input: Theorem A's P¹ specialization to the actual
    reduced divisor unionMark. For ordinary integral evaluations
    all contacts outside a fixed bad-reduction set are contacts with
    finite roots of the two products; poles are excluded. This is
    the truncated Vojta inequality, not a radical-growth assertion. -/
def VojtaCurve : Prop :=
  ∀ (f g : RF) (k l : ℕ), (unionMark f g k l).Finite →
    ∀ η : ℝ, 0<η → ∃ C : ℝ, ∀ (t : ℚ) (U V : ℕ),
      0<k → 0<l → k≤U → l≤V →
      regular f t → regular g t → val f t=U → val g t=V →
      (((unionMark f g k l).ncard:ℝ)-2-η)*hRat t-C ≤ L (rad (P k l U V))

/-- The ordinary-integrality pole classification explicitly recalled
    by Venkat (2026), Appendix D, p.33, after Proposition D.1:
    in a birational rational parameter with infinitely many ordinary
    integral pairs the pole union has one rational or two real
    conjugate quadratic points; each nonconstant coordinate has
    the entire pole set and its local orders are uniform.
    The finite pole union ≤2 is supplied by Siegel. -/
def IntegralPoleLaw : Prop :=
  ∀ (f g : RF) (t : ℕ→ℚ), birational f g →
    0<dgr f → 0<dgr g → (poles f∪poles g).Finite → (poles f∪poles g).ncard≤2 →
    Tendsto (fun i=>hRat (t i)) atTop atTop →
    (∀ i,regular f (t i) ∧ regular g (t i) ∧
        ∃ U V : ℕ,val f (t i)=U ∧ val g (t i)=V) →
    (poles f).Nonempty ∧ poles f=poles g ∧
    ∀ z∈poles f,∀ w∈poles f,localDeg f z=localDeg f w ∧ localDeg g z=localDeg g w

theorem param_regular {k l : ℕ} (hk : 0<k) (hl : 0<l)
    {s : BadSeq k l} (p : ParamData s.U s.V) (i : ℕ) :
    regular p.x (p.t i) ∧ regular p.y (p.t i) := by
  have hg := s.good (p.sel i)
  constructor
  · apply regular_of_val_nonzero
    rw [p.vx i]
    exact_mod_cast (show s.U (p.sel i)≠0 by have hh:=hg.1; omega)
  · apply regular_of_val_nonzero
    rw [p.vy i]
    exact_mod_cast (show s.V (p.sel i)≠0 by have hh:=hg.2.1; omega)

theorem param_deg_nonzero {k l : ℕ} {s : BadSeq k l} (p : ParamData s.U s.V) :
    0<dgr p.x+dgr p.y := by
  by_contra! h
  have hx : dgr p.x=0 := by omega
  have hy : dgr p.y=0 := by omega
  obtain ⟨c,hc⟩ := constant_of_dgr_zero hx
  obtain ⟨d,hd⟩ := constant_of_dgr_zero hy
  have hu (i : ℕ) : s.U (p.sel i)=s.U (p.sel 0) := by
    have h1 := p.vx i
    have h2 := p.vx 0
    rw [hc,val_C] at h1 h2
    exact_mod_cast h1.symm.trans h2
  have hv (i : ℕ) : s.V (p.sel i)=s.V (p.sel 0) := by
    have h1 := p.vy i
    have h2 := p.vy 0
    rw [hd,val_C] at h1 h2
    exact_mod_cast h1.symm.trans h2
  have hev := (s.large.comp p.sub).eventually_ge_atTop
    (L (P k l (s.U (p.sel 0)) (s.V (p.sel 0)))+1)
  obtain ⟨i,hi⟩ := hev.exists
  change _ ≤ L (P k l (s.U (p.sel i)) (s.V (p.sel i))) at hi
  rw [hu i,hv i] at hi
  linarith

theorem bound_height (wh : WeilHeight) {k l : ℕ} (hk : 0<k) (hl : 0<l)
    {s : BadSeq k l} (p : ParamData s.U s.V) :
    ∃ C : ℝ,0≤C ∧ ∀ i,
      |L (P k l (s.U (p.sel i)) (s.V (p.sel i)))-
        ((k:ℝ)*dgr p.x+(l:ℝ)*dgr p.y)*hRat (p.t i)|≤C := by
  obtain ⟨Cx,hCx,hx⟩ := wh p.x
  obtain ⟨Cy,hCy,hy⟩ := wh p.y
  let C := (k:ℝ)*Cx+(l:ℝ)*Cy+(k:ℝ)*L k+(l:ℝ)*L l
  have hkL := L_nonneg hk
  have hlL := L_nonneg hl
  refine ⟨C,by unfold C; positivity,?_⟩
  intro i
  have hg := s.good (p.sel i)
  have hreg := param_regular hk hl p i
  have hU := hx (p.t i) hreg.1
  have hV := hy (p.t i) hreg.2
  rw [p.vx i,hRat_nat (by have hh:=hg.1; omega)] at hU
  rw [p.vy i,hRat_nat (by have hh:=hg.2.1; omega)] at hV
  have hU' := abs_le.mp hU
  have hV' := abs_le.mp hV
  have h1 := mul_le_mul_of_nonneg_left hU'.1 (Nat.cast_nonneg (α:=ℝ) k)
  have h2 := mul_le_mul_of_nonneg_left hU'.2 (Nat.cast_nonneg (α:=ℝ) k)
  have h3 := mul_le_mul_of_nonneg_left hV'.1 (Nat.cast_nonneg (α:=ℝ) l)
  have h4 := mul_le_mul_of_nonneg_left hV'.2 (Nat.cast_nonneg (α:=ℝ) l)
  have h5 := log_P_upper hk hl hg
  have h6 := log_P_lower hk hl hg
  unfold C
  have h7 : 0≤(k:ℝ)*L k := mul_nonneg (Nat.cast_nonneg _) hkL
  have h8 : 0≤(l:ℝ)*L l := mul_nonneg (Nat.cast_nonneg _) hlL
  exact abs_le.mpr ⟨by linarith only [h1,h3,h6],by linarith only [h2,h4,h5,h7,h8]⟩

theorem degree_weight_pos {k l : ℕ} (hk : 0<k) (hl : 0<l) {f g : RF}
    (h : 0<dgr f+dgr g) : 0<(k:ℝ)*dgr f+(l:ℝ)*dgr g := by
  rcases Nat.eq_zero_or_pos (dgr f) with hx|hx
  · have hy : 0<dgr g := by omega
    rw [hx,Nat.cast_zero,mul_zero,zero_add]; positivity
  · have hp : 0<(k:ℝ)*(dgr f:ℝ) := mul_pos (by exact_mod_cast hk) (by exact_mod_cast hx)
    exact add_pos_of_pos_of_nonneg hp (by positivity)

theorem param_height_large (wh : WeilHeight) {k l : ℕ} (hk : 0<k) (hl : 0<l)
    {s : BadSeq k l} (p : ParamData s.U s.V) :
    Tendsto (fun i=>hRat (p.t i)) atTop atTop := by
  obtain ⟨C,hC,h⟩ := bound_height wh hk hl p
  let A : ℝ := (k:ℝ)*dgr p.x+(l:ℝ)*dgr p.y
  have hA : 0<A := degree_weight_pos hk hl (param_deg_nonzero p)
  apply tendsto_atTop.2
  intro b
  have hev := (s.large.comp p.sub).eventually_ge_atTop (A*b+C)
  filter_upwards [hev] with i hi
  have hh := (abs_le.mp (h i)).2
  change A*b+C≤L (P k l (s.U (p.sel i)) (s.V (p.sel i))) at hi
  change L (P k l (s.U (p.sel i)) (s.V (p.sel i)))-A*hRat (p.t i)≤C at hh
  apply (le_of_mul_le_mul_left ?_ hA)
  linarith only [hi,hh]
end HB
