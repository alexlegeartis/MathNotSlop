import PS.Bands

/-! A direct discretization of the Presutti–Stromquist order law. This
definition uses only the cuts, the distribution function and ordered
atoms. The index k is an order coordinate. Successive negative keys
increase towards the centre, and their reflections give the other half. -/
noncomputable section
namespace PS
open Cloud Sig

structure Rows where
  B : Line
  T : Line
  k : ℝ

namespace Rows

def nil : Rows := ⟨empty,empty,-1⟩

def bottom (r : Rows) (w : ℝ) (hw : 0 ≤ w) : Rows :=
  ⟨r.B.join (atom r.k w hw), r.T.join empty, r.k/2⟩

def upper (r : Rows) (w : ℝ) (hw : 0 ≤ w) : Rows :=
  ⟨r.B.join empty, r.T.join (atom r.k w hw), r.k/2⟩

def plot (r : Rows) : Cloud Pt :=
  layout (r.B.join (reflect r.T)) (r.T.join (reflect r.B))

end Rows

/-- In each tail cell the two masses add to the cell length. A cell
of the unsplit initial part contributes a single atom on its pure side. -/
inductive Grid (u : ℝ → ℝ) (a b c d : ℝ) : ℝ → Rows → Prop
  | first (ha : 0 ≤ a) (hab : 0 ≤ b-a) (hbc : 0 ≤ c-b) :
    Grid u a b c d c (((Rows.nil.upper a ha).bottom (b-a) hab).upper (c-b) hbc)
  | cell {x y r} (prev : Grid u a b c d x r) (h : x ≤ y) (k : y-x ≤ d)
      (lo : 0 ≤ u y-u x) (hi : 0 ≤ y-x-(u y-u x)) :
    Grid u a b c d y ((r.bottom (u y-u x) lo).upper (y-x-(u y-u x)) hi)

def Grids (u : ℝ → ℝ) (a b c : ℝ) (d : ℕ → ℝ) (L : ℕ → Cloud Pt) :=
  (∀ n, 0 < d n) ∧ Filter.Tendsto d Filter.atTop (nhds 0) ∧
    ∀ n, ∃ r, Grid u a b c (d n) 1 r ∧ L n = r.plot

namespace Rows

def Matches (r : Rows) (s : Sig) := Ready r.B r.T r.k ∧ Reads s r.B r.T

lemma nil_matches : nil.Matches start := by
  refine ⟨⟨fun i => i.elim, fun i => i.elim, fun i => i.elim, fun i => i.elim,
    fun i => i.elim, by norm_num [nil]⟩,?_⟩
  simp [Reads, start, nil, two, three, four]

lemma Matches.bottom {r s} (hr : Matches r s) {w} (hw : 0 ≤ w) :
    Matches (r.bottom w hw) (s.up w) := ⟨hr.1.next w hw,hr.2.up hr.1 hw⟩

lemma Matches.upper {r s} (hr : Matches r s) {w} (hw : 0 ≤ w) :
    Matches (r.upper w hw) (s.flat w) := ⟨(hr.1.flip.next w hw).flip,hr.2.flat hr.1 hw⟩

end Rows

variable {u : ℝ → ℝ} {a b c d x : ℝ} {s : Sig} {r : Rows}

lemma Grid.read (g : Grid u a b c d x r) :
    ∃ s, Scan u d c (initial a b c) x s ∧ r.Matches s := by
  induction g with
  | first ha ab bc =>
    exact ⟨_,.start,((Rows.nil_matches.upper ha).bottom ab).upper bc⟩
  | @cell x y r _ h k lo hi ih =>
    obtain ⟨s,scan,hr⟩ := ih
    refine ⟨_,.step scan h k,?_⟩
    unfold advance
    simp only [add_sub_cancel_left, ← sub_sub]
    exact (hr.bottom lo).upper hi

lemma Grid.from_scan (p : Profile u) (h : Bands u a b c)
    (g : Scan u d c (initial a b c) x s) (h₁ : x ≤ 1) : c ≤ x ∧ ∃ r, Grid u a b c d x r := by
  induction g with
  | start =>
    exact ⟨le_rfl,_,.first h.ha (sub_nonneg.mpr h.ab) (sub_nonneg.mpr h.bc)⟩
  | step _ l k ih =>
    obtain ⟨hl,r,prev⟩ := ih (l.trans h₁)
    obtain ⟨lo,hi⟩ := p.slopes (h.c0.trans hl) l h₁
    exact ⟨hl.trans l,_,.cell prev l k (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)⟩

theorem grids_exist (p : Profile u) (h : Bands u a b c) : ∃ d L, Grids u a b c d L := by
  obtain ⟨d,L,hd,hz,ht⟩ := tracks_exist p h.c0 h.hc (h.fit p).1 (h.fit p).2
  have aux (n) : ∃ r, Grid u a b c (d n) 1 r := by
    obtain ⟨_,scan,_⟩ := ht n
    exact (Grid.from_scan p h scan le_rfl).2
  choose r hr using aux
  exact ⟨d,fun n => (r n).plot,hd,hz,fun n => ⟨_,hr n,rfl⟩⟩

theorem Grids.tracks {d L} (g : Grids u a b c d L) : Tracks u c (initial a b c) d L := by
  refine ⟨g.1,g.2.1,fun n => ?_⟩
  obtain ⟨r,h,e⟩ := g.2.2 n
  obtain ⟨s,scan,j,k⟩ := h.read
  exact ⟨s,scan,_,_,_,j,k,e⟩

/-- Only the first three steps are marked. Their keys are -1, -1/2
and -1/4, and the other half uses the opposite keys. -/
def mark (p : Pt) : Prop := 1/4 ≤ |(ofLex p.1).2|

def mask (x : ℝ) := if 1/4 ≤ |x| then (1:ℝ) else 0

def tagged {α : Type} (A : Cloud α) (f : α → ℝ) := ∑ i, A.w i ^ 4 * f (A.pos i)

@[simp] lemma tagged_join {α} (A B : Cloud α) (f : α → ℝ) :
    tagged (A.join B) f = tagged A f + tagged B f := by
  unfold tagged join
  rw [Fintype.sum_sum_type]
  rfl

@[simp] lemma tagged_map {α β} (A : Cloud α) (g : α → β) (f : β → ℝ) :
    tagged (A.map g) f = tagged A (fun i => f (g i)) := rfl

@[simp] lemma tagged_empty : tagged empty mask = 0 := by simp [tagged, empty]
@[simp] lemma tagged_atom (x w : ℝ) (h) :
    tagged (atom x w h) mask = w^4 * mask x := by simp [tagged, atom]
@[simp] lemma mask_neg (x : ℝ) : mask (-x) = mask x := by simp [mask]

lemma Grid.marked (g : Grid u a b c d x r) :
    -(1/8) ≤ r.k ∧ r.k < 0 ∧ tagged r.B mask + tagged r.T mask = bonus a b c := by
  induction g with
  | first ha ab bc =>
    simp only [Rows.nil, Rows.bottom, Rows.upper, tagged_join, tagged_empty, tagged_atom]
    norm_num [mask,bonus]
    ring
  | @cell x y r _ h k lo hi ih =>
    have e : mask r.k = 0 := if_neg (by rw [abs_of_neg ih.2.1]; linarith [ih.1])
    have e' : mask (r.k/2) = 0 := if_neg (by
      rw [abs_of_neg (by linarith [ih.2.1] : r.k/2 < 0)]; linarith [ih.1])
    simp only [Rows.bottom, Rows.upper, tagged_join, tagged_empty, tagged_atom, e,e',
      mul_zero,add_zero,ih.2.2,and_true]
    constructor <;> linarith [ih.1, ih.2.1]

lemma Grid.tagged_plot (g : Grid u a b c d x r) :
    tagged r.plot (fun p => mask (ofLex p.1).2) = 4 * bonus a b c := by
  simp only [Rows.plot,layout,reflect,tagged_join,tagged_map,bot,top,lft,rgt,
    ofLex_toLex,mask_neg]
  linarith [g.marked.2.2]

end PS
