import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Convex.Hull
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Topology.Order.Compact
namespace BrownVertex
open Set Real
abbrev Pt := ℝ × ℝ × ℝ
def rr (p : Pt) : ℝ := p.1
def xx (p : Pt) : ℝ := p.2.1
def yy (p : Pt) : ℝ := p.2.2
noncomputable def U (p : Pt) := (rr p + √2 * xx p)/2
noncomputable def V (p : Pt) := (rr p - √2 * xx p)/2
noncomputable def A (p : Pt) := (rr p + √2 * yy p)/2
noncomputable def B (p : Pt) := (rr p - √2 * yy p)/2
noncomputable def chart (p : Pt) : Fin 4 → ℝ := ![1-U p, 1-V p, A p, B p]
def hyp (z : Fin 4 → ℝ) : Prop := (∀ i, 0 ≤ z i ∧ z i ≤ 1) ∧ ∑ i, z i = 2
noncomputable def invChart (z : Fin 4 → ℝ) : Pt :=
  (z 2 + z 3, (z 1-z 0)/√2, (z 2-z 3)/√2)
lemma sq_two : (√(2:ℝ))^2 = 2 := Real.sq_sqrt (by norm_num)
lemma sqrt_two_pos : 0 < √(2:ℝ) := by positivity
lemma sqrt_two_gt : 1 < √(2:ℝ) := by nlinarith [sq_two, sqrt_two_pos]
lemma sqrt_two_lt : √(2:ℝ) < 2 := by nlinarith [sq_two, sqrt_two_pos]
lemma UV (p : Pt) : U p + V p = rr p := by unfold U V; ring
lemma AB (p : Pt) : A p + B p = rr p := by unfold A B; ring
lemma chart_sum (p : Pt) : ∑ i, chart p i = 2 := by
  simp [Fin.sum_univ_succ,chart,U,V,A,B]; ring
lemma chart_left (p : Pt) : invChart (chart p) = p := by
  rcases p with ⟨r,x,y⟩
  apply Prod.ext
  · simp [invChart,chart,A,B,rr,yy]; ring
  · apply Prod.ext
    · simp [invChart,chart,U,V,rr,xx]
      field_simp [sqrt_two_pos.ne']; ring
    · simp [invChart,chart,A,B,rr,yy]
      field_simp [sqrt_two_pos.ne']; ring
lemma chart_right {z : Fin 4 → ℝ} (hz : hyp z) : chart (invChart z) = z := by
  have E := hz.2
  simp [Fin.sum_univ_succ] at E
  have E' := congrArg (fun t : ℝ => √(2:ℝ)*t) E
  funext i
  fin_cases i <;> simp [chart,invChart,U,V,A,B,rr,xx,yy] <;> field_simp [sqrt_two_pos.ne'] <;> nlinarith [E']
lemma chart_isometry (p q : Pt) :
    (∑ i, (chart p i - chart q i)^2) =
      (rr p-rr q)^2 + (xx p-xx q)^2 + (yy p-yy q)^2 := by
  simp [Fin.sum_univ_succ,chart,U,V,A,B]
  ring_nf
  rw [sq_two]
  ring
def cone (p : Pt) : Prop :=
  |√2 * xx p| ≤ rr p ∧ |√2 * yy p| ≤ rr p
def interiorCone (p : Pt) : Prop :=
  |√2 * xx p| < rr p ∧ |√2 * yy p| < rr p
lemma cone_hyp {p : Pt} (h : cone p) (hr : rr p ≤ 1) : hyp (chart p) := by
  have hx := abs_le.mp h.1
  have hy := abs_le.mp h.2
  constructor
  · intro i; fin_cases i <;> simp [chart,U,V,A,B] <;> constructor <;> linarith
  · exact chart_sum p
lemma cone_squares {p : Pt} (h : cone p) : xx p^2 + yy p^2 ≤ rr p^2 := by
  have hr := (abs_nonneg _).trans h.1
  have hx := pow_le_pow_left₀ (abs_nonneg _) h.1 2
  have hy := pow_le_pow_left₀ (abs_nonneg _) h.2 2
  rw [sq_abs,mul_pow,sq_two] at hx hy
  linarith
def facet (p : Pt) : Prop :=
  |√2 * xx p| = rr p ∨ |√2 * yy p| = rr p
lemma facet_coordinate {p : Pt} (h : facet p) :
    U p = 0 ∨ V p = 0 ∨ A p = 0 ∨ B p = 0 := by
  rcases h with hx|hy
  · rw [abs_eq (le_trans (abs_nonneg _) hx.le)] at hx
    rcases hx with hx|hx
    · right; left; unfold V; linarith
    · left; unfold U; linarith
  · rw [abs_eq (le_trans (abs_nonneg _) hy.le)] at hy
    rcases hy with hy|hy
    · right; right; right; unfold B; linarith
    · right; right; left; unfold A; linarith
def negX (p : Pt) : Pt := (rr p,-xx p,yy p)
def negY (p : Pt) : Pt := (rr p,xx p,-yy p)
lemma negXU (p : Pt) : U (negX p)=V p := by simp [U,V,rr,xx,negX]; ring
lemma negYU (p : Pt) : A (negY p)=B p := by simp [A,B,rr,yy,negY]; ring
noncomputable def start (e : ℝ) : Pt := (e,e/4,e/4)
lemma start_chart (e : ℝ) :
    chart (start e) =
      ![1-(1/2+√2/8)*e, 1-(1/2-√2/8)*e,
      (1/2+√2/8)*e,(1/2-√2/8)*e] := by
  funext i; fin_cases i <;> simp [chart,start,rr,xx,yy,U,V,A,B] <;> ring
def D (d : ℝ) (quad : Bool) : Set Pt :=
  {p | d < rr p ∧ rr p < 1/2 ∧ interiorCone p ∧
    (quad = false ∨ (0 < xx p ∧ 0 < yy p))}
def C (d : ℝ) (quad : Bool) : Set Pt :=
  {p | d ≤ rr p ∧ rr p ≤ 1/2 ∧ cone p ∧
    (quad = false ∨ (0 ≤ xx p ∧ 0 ≤ yy p))}
lemma ctR : Continuous rr := continuous_fst
lemma ctX : Continuous xx := continuous_fst.comp continuous_snd
lemma ctY : Continuous yy := continuous_snd.comp continuous_snd
lemma D_open (d : ℝ) (quad : Bool) : IsOpen (D d quad) := by
  rcases quad with _|_
  · convert
      ((isOpen_lt (continuous_const (y:=d)) ctR).inter
       ((isOpen_lt ctR (continuous_const (y:=(1/2:ℝ)))).inter
         ((isOpen_lt ((continuous_const (y:=√(2:ℝ))).mul ctX).abs ctR).inter
          (isOpen_lt ((continuous_const (y:=√(2:ℝ))).mul ctY).abs ctR)))) using 1
    ext p
    simp [D,C,interiorCone,cone]
  · convert
      ((isOpen_lt (continuous_const (y:=d)) ctR).inter
       ((isOpen_lt ctR (continuous_const (y:=(1/2:ℝ)))).inter
         (((isOpen_lt ((continuous_const (y:=√(2:ℝ))).mul ctX).abs ctR).inter
          (isOpen_lt ((continuous_const (y:=√(2:ℝ))).mul ctY).abs ctR)).inter
           ((isOpen_lt (continuous_const (y:=(0:ℝ))) ctX).inter (isOpen_lt (continuous_const (y:=(0:ℝ))) ctY))))) using 1
    ext p
    simp [D,C,interiorCone,cone]
lemma C_closed (d : ℝ) (quad : Bool) : IsClosed (C d quad) := by
  rcases quad with _|_
  · convert
      ((isClosed_le (continuous_const (y:=d)) ctR).inter
       ((isClosed_le ctR (continuous_const (y:=(1/2:ℝ)))).inter
         ((isClosed_le ((continuous_const (y:=√(2:ℝ))).mul ctX).abs ctR).inter
          (isClosed_le ((continuous_const (y:=√(2:ℝ))).mul ctY).abs ctR)))) using 1
    ext p
    simp [D,C,interiorCone,cone]
  · convert
      ((isClosed_le (continuous_const (y:=d)) ctR).inter
       ((isClosed_le ctR (continuous_const (y:=(1/2:ℝ)))).inter
         (((isClosed_le ((continuous_const (y:=√(2:ℝ))).mul ctX).abs ctR).inter
          (isClosed_le ((continuous_const (y:=√(2:ℝ))).mul ctY).abs ctR)).inter
           ((isClosed_le (continuous_const (y:=(0:ℝ))) ctX).inter (isClosed_le (continuous_const (y:=(0:ℝ))) ctY))))) using 1
    ext p
    simp [D,C,interiorCone,cone]
lemma D_sub_C (d : ℝ) (q : Bool) : D d q ⊆ C d q := by
  intro p h
  exact ⟨h.1.le,h.2.1.le,⟨h.2.2.1.1.le,h.2.2.1.2.le⟩,
    h.2.2.2.imp_right fun h => ⟨h.1.le,h.2.le⟩⟩
lemma closure_sub (d : ℝ) (q : Bool) : closure (D d q) ⊆ C d q :=
  closure_minimal (D_sub_C d q) (C_closed d q)
lemma C_compact {d : ℝ} (hd : 0 ≤ d) (q : Bool) : IsCompact (C d q) := by
  apply (isCompact_Icc (a := (-1,-1,-1)) (b := (1,1,1))).of_isClosed_subset (C_closed d q)
  intro p hp
  have hx := abs_le.mp hp.2.2.1.1
  have hy := abs_le.mp hp.2.2.1.2
  have hr := hd.trans hp.1
  have hu := hp.2.1
  have hX : -1 ≤ xx p ∧ xx p ≤ 1 := by
    apply abs_le.mp
    by_contra! h
    have H := mul_lt_mul_of_pos_left h sqrt_two_pos
    rw [← abs_of_pos sqrt_two_pos, ← abs_mul, abs_of_pos sqrt_two_pos, mul_one] at H
    linarith [hp.2.2.1.1, sqrt_two_gt]
  have hY : -1 ≤ yy p ∧ yy p ≤ 1 := by
    apply abs_le.mp
    by_contra! h
    have H := mul_lt_mul_of_pos_left h sqrt_two_pos
    rw [← abs_of_pos sqrt_two_pos, ← abs_mul, abs_of_pos sqrt_two_pos, mul_one] at H
    linarith [hp.2.2.1.2, sqrt_two_gt]
  exact ⟨⟨show (-1:ℝ) ≤ rr p by linarith,hX.1,hY.1⟩,⟨show rr p ≤ 1 by linarith,hX.2,hY.2⟩⟩
lemma frontier_cases {p : Pt} {d : ℝ} {q : Bool} (h : p ∈ frontier (D d q)) :
    p ∈ C d q ∧ (rr p=d ∨ rr p=1/2 ∨ facet p ∨ q=true ∧ (xx p=0 ∨ yy p=0)) := by
  have hc : p ∈ C d q := closure_sub d q h.1
  refine ⟨hc,?_⟩
  have hn : p ∉ D d q := by simpa [(D_open d q).interior_eq] using h.2
  rcases hc with ⟨hr,ht,⟨hx,hy⟩,hs⟩
  by_contra! he
  apply hn
  refine ⟨lt_of_le_of_ne hr (Ne.symm he.1),lt_of_le_of_ne ht he.2.1,
     ⟨lt_of_le_of_ne hx (fun e => he.2.2.1 (Or.inl e)),lt_of_le_of_ne hy (fun e => he.2.2.1 (Or.inr e))⟩,?_⟩
  rcases hs with hs|hs
  · exact Or.inl hs
  · cases q
    · exact Or.inl rfl
    · exact Or.inr ⟨lt_of_le_of_ne hs.1 (fun e=>(he.2.2.2 rfl).1 e.symm),lt_of_le_of_ne hs.2 (fun e=>(he.2.2.2 rfl).2 e.symm)⟩
lemma start_mem {d e : ℝ} (hd : d < e) (he : 0 < e) (ht : e < 1/2) (q : Bool) : start e ∈ D d q := by
  refine ⟨hd,ht,⟨?_,?_⟩,Or.inr ⟨by simp [start,xx]; linarith, by simp [start,yy]; linarith⟩⟩
  all_goals
    simp [start,rr,xx,yy,abs_of_pos (show 0 < √(2:ℝ)*(e/4) by positivity)]
    nlinarith [mul_pos (sub_pos.mpr sqrt_two_lt) he]
end BrownVertex
