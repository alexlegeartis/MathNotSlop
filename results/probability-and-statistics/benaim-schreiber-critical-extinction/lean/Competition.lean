import Base
import Mathlib.Analysis.Calculus.Deriv.MeanValue
open scoped BigOperators ENNReal Topology Matrix
open MeasureTheory Filter Set Function Matrix Finset
namespace BS
noncomputable section
variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
def coord (A : Ω→Vec ι→Mat ι) (ω : Ω) (x : Vec ι) (i j l : ι) : ℝ→ℝ :=
  fun t=>A ω (Function.update x l t) i j
/-- Actual one-coordinate derivatives on the source's nonnegative orthant;
at a boundary coordinate use the derivative within [0,∞). -/
def A5 (A : Ω→Vec ι→Mat ι) : Prop :=
  (∀ ω x,NN x→∀ i j l,∃ d : ℝ,d≤0 ∧ HasDerivWithinAt (coord A ω x i j l) d (Ici 0) (x l)) ∧
  (∀ i,∃ j l, ∀ω x,NN x→∃ d : ℝ,d<0 ∧ HasDerivWithinAt (coord A ω x i j l) d (Ici 0) (x l))
theorem update_nn (x : Vec ι) (l : ι) (t : ℝ) (hx : NN x) (ht : 0≤t) :
    NN (Function.update x l t) := by
  intro i
  by_cases h : i=l
  · subst i; simpa using ht
  · simpa [Function.update_of_ne h] using hx i
theorem coord_update (A : Ω→Vec ι→Mat ι) (ω : Ω) (x : Vec ι) (i j l : ι) (t : ℝ) :
    coord A ω (Function.update x l t) i j l = coord A ω x i j l := by
  funext v
  simp [coord,Function.update_idem]
theorem coord_continuous (A : Ω→Vec ι→Mat ι) (h : A5 A)
    (ω : Ω) (x : Vec ι) (hx : NN x) (i j l : ι) : ContinuousOn (coord A ω x i j l) (Ici 0) := by
  intro t ht
  obtain ⟨d,hd,hder⟩ := h.1 ω (Function.update x l t) (update_nn x l t hx ht) i j l
  rw [coord_update,Function.update_self] at hder
  exact hder.continuousWithinAt
theorem coord_antitone (A : Ω→Vec ι→Mat ι) (h : A5 A)
    (ω : Ω) (x : Vec ι) (hx : NN x) (i j l : ι) : AntitoneOn (coord A ω x i j l) (Ici 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici 0) (coord_continuous A h ω x hx i j l)
  · intro t ht
    obtain ⟨d,hd,hder⟩ := h.1 ω (Function.update x l t) (update_nn x l t hx (interior_subset ht)) i j l
    rw [coord_update,Function.update_self] at hder
    exact (hder.hasDerivAt (mem_interior_iff_mem_nhds.mp ht)).differentiableAt.differentiableWithinAt
  · intro t ht
    obtain ⟨d,hd,hder⟩ := h.1 ω (Function.update x l t) (update_nn x l t hx (interior_subset ht)) i j l
    rw [coord_update,Function.update_self] at hder
    rw [(hder.hasDerivAt (mem_interior_iff_mem_nhds.mp ht)).deriv]
    exact hd
theorem coord_strictAnti (A : Ω→Vec ι→Mat ι) (h : A5 A)
    (i j l : ι)
    (hstrict : ∀ω x,NN x→∃ d : ℝ,d<0 ∧ HasDerivWithinAt (coord A ω x i j l) d (Ici 0) (x l))
    (ω : Ω) (x : Vec ι) (hx : NN x) : StrictAntiOn (coord A ω x i j l) (Ici 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici 0) (coord_continuous A h ω x hx i j l)
  intro t ht
  obtain ⟨d,hd,hder⟩ := hstrict ω (Function.update x l t) (update_nn x l t hx (interior_subset ht))
  rw [coord_update,Function.update_self] at hder
  rw [(hder.hasDerivAt (mem_interior_iff_mem_nhds.mp ht)).deriv]
  exact hd
def mix (x y : Vec ι) (S : Finset ι) : Vec ι := fun i=>if i∈S then y i else x i
theorem mix_nn (x y : Vec ι) (hx : NN x) (hy : NN y) (S : Finset ι) : NN (mix x y S) := by
  intro i; unfold mix; split <;> first | exact hx i | exact hy i
theorem mix_insert (x y : Vec ι) (S : Finset ι) (l : ι) :
    mix x y (insert l S)=Function.update (mix x y S) l (y l) := by
  funext i
  by_cases he : i=l
  · subst i; simp [mix]
  · simp [mix,he,Function.update_of_ne he]
theorem matrix_antitone (A : Ω→Vec ι→Mat ι) (h : A5 A)
    (ω : Ω) (x y : Vec ι) (hx : NN x) (hy : NN y) (hxy : ∀ l,x l≤y l) (i j : ι) :
    A ω y i j≤A ω x i j := by
  have hh : ∀ S : Finset ι,A ω (mix x y S) i j≤A ω x i j := by
    intro S
    induction S using Finset.induction_on with
    | empty=>
      rw [show mix x y ∅=x by funext l; simp [mix]]
    | insert l S hl ih =>
      have hB := coord_antitone A h ω (mix x y S) (mix_nn x y hx hy S) i j l
      have hml : mix x y S l=x l := by simp [mix,hl]
      have hle : coord A ω (mix x y S) i j l (y l)≤
          coord A ω (mix x y S) i j l (mix x y S l) :=
        hB (mix_nn x y hx hy S l) (hy l) (by rw [hml]; exact hxy l)
      have he : Function.update (mix x y S) l (mix x y S l)=mix x y S := Function.update_eq_self _ _
      unfold coord at hle
      rw [he,← mix_insert] at hle
      exact hle.trans ih
  have hu := hh univ
  rw [show mix x y univ=y by funext l; simp [mix]] at hu
  exact hu
theorem row_entry_strict (A : Ω→Vec ι→Mat ι) (h : A5 A)
    (ω : Ω) (x : Vec ι) (hx : PP x) (i : ι) :
    ∃j,A ω x i j<A ω 0 i j := by
  obtain ⟨j,l,hl⟩ := h.2 i
  let z : Vec ι := Function.update 0 l (x l)
  have hz : NN z := update_nn 0 l (x l) nn_zero (hx l).le
  have hzx : ∀ k,z k≤x k := by
    intro k
    by_cases hk : k=l
    · subst k; simp [z]
    · simpa [z,Function.update_of_ne hk] using (hx k).le
  have hcomp := matrix_antitone A h ω z x hz (pp_nn hx) hzx i j
  have ha := coord_strictAnti A h i j l hl ω 0 nn_zero
  have hs : coord A ω 0 i j l (x l)<coord A ω 0 i j l 0 :=
    ha (by simp) (hx l).le (hx l)
  have hzlt : A ω z i j<A ω 0 i j := by
    unfold coord at hs
    simpa [z,show Function.update (0:Vec ι) l 0=0 by ext k; by_cases hk : k=l <;> simp [hk]] using hs
  exact ⟨j,hcomp.trans_lt hzlt⟩
/-- The strict population inequality for every row, although A6 need not
hold; this is the essential novel competition input. -/
theorem strict_competition (A : Ω→Vec ι→Mat ι) (h : A5 A) (ω : Ω) (x : Vec ι) (hx : PP x) :
    ∀ i,pop A ω x i<(A ω 0 *ᵥ x) i := by
  intro i
  change (∑ j,A ω x i j*x j)<(∑ j,A ω 0 i j*x j)
  obtain ⟨j,hj⟩ := row_entry_strict A h ω x hx i
  refine sum_lt_sum (fun k _=>mul_le_mul_of_nonneg_right (matrix_antitone A h ω 0 x nn_zero
    (pp_nn hx) (fun l=>(hx l).le) i k) (hx k).le) ?_
  exact ⟨j,mem_univ _,mul_lt_mul_of_pos_right hj (hx j)⟩
end
end BS
