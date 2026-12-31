import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum

open Finset BigOperators
namespace Bebeacua

/-- Literal one-based indexing, i.e. the rows/columns of an n by n matrix. -/
abbrev Row (n : ℕ) := ↥(Finset.Icc 1 n)
abbrev Perm (n : ℕ) := Equiv.Perm (Row n)

theorem row_bounds {n : ℕ} (r : Row n) : 1 ≤ r.val ∧ r.val ≤ n :=
  Finset.mem_Icc.mp r.property

def mkRow (n r : ℕ) (h1 : 1 ≤ r) (h2 : r ≤ n) : Row n :=
  ⟨r, Finset.mem_Icc.mpr ⟨h1,h2⟩⟩

@[simp] theorem mkRow_val (n r : ℕ) (h1 : 1 ≤ r) (h2 : r ≤ n) :
    (mkRow n r h1 h2).val = r := rfl

/-- A nonzero entry of the permutation matrix, retaining actual permutation
rather than assuming an involution. -/
def Cell {n : ℕ} (p : Perm n) (r c : ℕ) : Prop :=
  ∃ x : Row n, x.val = r ∧ (p x).val = c

theorem cell_bounds {n r c : ℕ} {p : Perm n} (h : Cell p r c) :
    (1 ≤ r ∧ r ≤ n) ∧ (1 ≤ c ∧ c ≤ n) := by
  obtain ⟨x, rfl, rfl⟩ := h
  exact ⟨row_bounds x,row_bounds (p x)⟩

theorem cell_exists_row {n r : ℕ} (p : Perm n) (h1 : 1 ≤ r) (h2 : r ≤ n) :
    ∃ c, Cell p r c :=
  ⟨(p (mkRow n r h1 h2)).val,mkRow n r h1 h2,rfl,rfl⟩

theorem cell_symm {n r c : ℕ} {p : Perm n} :
    Cell p r c ↔ Cell p.symm c r := by
  constructor
  · rintro ⟨x,rfl,rfl⟩
    exact ⟨p x,rfl,by simp⟩
  · rintro ⟨x,rfl,rfl⟩
    exact ⟨p.symm x,rfl,by simp⟩

theorem cell_exists_col {n c : ℕ} (p : Perm n) (h1 : 1 ≤ c) (h2 : c ≤ n) :
    ∃ r, Cell p r c := by
  obtain ⟨r,h⟩ := cell_exists_row p.symm h1 h2
  exact ⟨r,cell_symm.mpr h⟩

theorem cell_row_unique {n r c d : ℕ} {p : Perm n}
    (h1 : Cell p r c) (h2 : Cell p r d) : c=d := by
  obtain ⟨x,hx,hxc⟩ := h1
  obtain ⟨y,hy,hyd⟩ := h2
  have he : x=y := Subtype.ext (hx.trans hy.symm)
  exact hxc.symm.trans (by rw [he,hyd])

theorem cell_col_unique {n r t c : ℕ} {p : Perm n}
    (h1 : Cell p r c) (h2 : Cell p t c) : r=t :=
  cell_row_unique (cell_symm.mp h1) (cell_symm.mp h2)

theorem perm_ext_cell {n : ℕ} {p q : Perm n}
    (h : ∀ r c,Cell p r c → Cell q r c) : p=q := by
  ext x
  exact cell_row_unique (h x.val (p x).val ⟨x,rfl,rfl⟩) ⟨x,rfl,rfl⟩

def antiSum {n : ℕ} (p : Perm n) (r : Row n) : ℕ :=
  r.val+(p r).val

def sumRows {n : ℕ} (p : Perm n) (s : ℕ) : Finset (Row n) :=
  Finset.univ.filter (fun r => antiSum p r=s)

/-- The shifted antidiagonal histogram h_s of the note. -/
def hist {n : ℕ} (p : Perm n) (s : ℕ) : ℕ := (sumRows p s).card

@[simp] theorem mem_sumRows {n s : ℕ} {p : Perm n} {r : Row n} :
    r∈sumRows p s ↔ antiSum p r=s := by
  simp [sumRows]

theorem hist_outside {n s : ℕ} (p : Perm n) (h : s<2 ∨ 2*n<s) : hist p s=0 := by
  unfold hist
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro r hr
  have hr' := mem_sumRows.mp hr
  have hb := row_bounds r
  have hc := row_bounds (p r)
  unfold antiSum at hr'
  omega

theorem hist_pos_cell {n r c : ℕ} {p : Perm n} (h : Cell p r c) :
    0<hist p (r+c) := by
  obtain ⟨x,rfl,rfl⟩ := h
  exact Finset.card_pos.mpr ⟨x,mem_sumRows.mpr rfl⟩

/-- Symmetry of every X-ray under inverse permutations, as in the
original source. -/
theorem hist_symm {n : ℕ} (p : Perm n) (s : ℕ) :
    hist p.symm s=hist p s := by
  have he : (sumRows p s).image p=sumRows p.symm s := by
    ext x
    simp only [Finset.mem_image,mem_sumRows]
    constructor
    · rintro ⟨y,hy,rfl⟩
      simp only [antiSum,Equiv.symm_apply_apply] at *
      omega
    · intro hx
      refine ⟨p.symm x,?_,by simp⟩
      simp only [antiSum,Equiv.apply_symm_apply] at *
      omega
  unfold hist
  rw [← he,Finset.card_image_of_injective _ p.injective]

theorem sumRows_eq_pair {n s : ℕ} {p : Perm n} {x y : Row n}
    (hx : antiSum p x=s) (hy : antiSum p y=s) (hne : x≠y)
    (hs : hist p s=2) :
    sumRows p s={x,y} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro r hr
    simp only [Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl|rfl
    · exact mem_sumRows.mpr hx
    · exact mem_sumRows.mpr hy
  · have hs' : (sumRows p s).card=2 := hs
    rw [hs']
    simp [hne]

/-- If two distinct cells consume both copies of a sum, every cell at
that sum is in one of their two rows. -/
theorem two_cells_exhaust {n r c t d u v s : ℕ} {p : Perm n}
    (h1 : Cell p r c) (h2 : Cell p t d) (h3 : Cell p u v)
    (hre : r+c=s) (hte : t+d=s) (hue : u+v=s)
    (hne : r≠t) (hs : hist p s=2) : u=r ∨ u=t := by
  obtain ⟨x,rfl,rfl⟩ := h1
  obtain ⟨y,rfl,rfl⟩ := h2
  obtain ⟨z,rfl,rfl⟩ := h3
  have he := sumRows_eq_pair (p:=p) hre hte (fun h => hne (congrArg Subtype.val h)) hs
  have hm : z∈sumRows p s := mem_sumRows.mpr hue
  rw [he] at hm
  simp only [Finset.mem_insert,Finset.mem_singleton] at hm
  exact hm.imp (congrArg Subtype.val) (congrArg Subtype.val)

/-- The paper indexes the x-ray by x_1,...,x_{2n-1}.
A Fin index t is zero-based, so x(t) equals h_{t+2}. -/
def xray {n : ℕ} (p : Perm n) : Fin (2*n-1) → ℕ :=
  fun t => hist p (t.val+2)

theorem xray_eq_iff_hist {n : ℕ} (p q : Perm n) :
    xray p=xray q ↔ ∀ s, hist p s=hist q s := by
  constructor
  · intro h s
    by_cases hr : 2≤s ∧ s≤2*n
    · let i : Fin (2*n-1) := ⟨s-2,by omega⟩
      have hh := congrFun h i
      unfold xray at hh
      have he : i.val+2=s := by dsimp [i]; omega
      rwa [he] at hh
    · rw [hist_outside p (by omega),hist_outside q (by omega)]
  · intro h
    funext t
    exact h _

/-- Degeneracy one, in exactly the source sense: no other
permutation has the same antidiagonal x-ray. -/
def UniqueXray {n : ℕ} (p : Perm n) : Prop :=
  ∀ q : Perm n, xray q=xray p → q=p

def PositiveRun {n : ℕ} (p : Perm n) (start len : ℕ) : Prop :=
  ∃ h : start+len≤2*n-1,
    ∀ j : ℕ, ∀ hj : j<len,
      0<xray p ⟨start+j,by omega⟩

#print axioms cell_symm
#print axioms hist_symm
#print axioms two_cells_exhaust
#print axioms xray_eq_iff_hist
end Bebeacua
