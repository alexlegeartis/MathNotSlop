import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Connected.PathConnected
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
open scoped ENNReal
open Set Filter Topology MeasureTheory
namespace CS
noncomputable section

abbrev Point := ℝ×ℝ
def a : ℝ := 1/4
lemma apos : 0<a := by norm_num [a]
def Ω : Set Point := {p | -2<p.1 ∧ p.1<2 ∧ -2<p.2 ∧ p.2<2 ∧ (p.1<0 ∨ |p.2|<a)}
def rectangle (l r b t : ℝ) : Set Point := Icc l r ×ˢ Icc b t
def closedShape := rectangle (-2) 0 (-2) 2 ∪ rectangle 0 2 (-a) a
def sqDist (p q : Point) : ℝ := (p.1-q.1)^2+(p.2-q.2)^2
def ball (r : ℝ) (p : Point) : Set Point := {q | sqDist p q<r^2}
def Center (U : Set Point) (r : ℝ) : Set Point := {p | ball r p⊆U}
def C := Center Ω
def NoNeck (U : Set Point) : Prop := ∀ r>0, ∀ x∈Center U r, ∀ y∈Center U r, JoinedIn (Center U r) x y
def R (U : Set Point) : ℝ := sSup {r : ℝ | 0<r ∧ (Center U r).Nonempty}
def area (E : Set Point) : ℝ := volume.real E

lemma Ω_open : IsOpen Ω := by
  unfold Ω
  exact ((isOpen_lt continuous_const continuous_fst).inter ((isOpen_lt continuous_fst continuous_const).inter
    ((isOpen_lt continuous_const continuous_snd).inter ((isOpen_lt continuous_snd continuous_const).inter
      ((isOpen_lt continuous_fst continuous_const).union (isOpen_lt continuous_snd.abs continuous_const))))))
lemma Ω_nonempty : Ω.Nonempty := ⟨(-1,0),by norm_num [Ω,a]⟩
lemma Ω_subset_box : Ω⊆rectangle (-2) 2 (-2) 2 := by
  intro p h
  exact ⟨⟨h.1.le,h.2.1.le⟩,⟨h.2.2.1.le,h.2.2.2.1.le⟩⟩
lemma Ω_bounded : Bornology.IsBounded Ω :=
  (isCompact_Icc.prod isCompact_Icc).isBounded.subset Ω_subset_box
lemma Ω_subset_shape : Ω⊆closedShape := by
  intro p hp
  rcases hp.2.2.2.2 with hx | hy
  · exact Or.inl ⟨⟨hp.1.le,hx.le⟩,⟨hp.2.2.1.le,hp.2.2.2.1.le⟩⟩
  · by_cases hx : p.1≤0
    · exact Or.inl ⟨⟨hp.1.le,hx⟩,⟨hp.2.2.1.le,hp.2.2.2.1.le⟩⟩
    · exact Or.inr ⟨⟨le_of_lt (lt_of_not_ge hx),hp.2.1.le⟩,abs_le.mp hy.le⟩
lemma shape_closed : IsClosed closedShape := (isClosed_Icc.prod isClosed_Icc).union (isClosed_Icc.prod isClosed_Icc)
lemma left_open_subset : Ioo (-2:ℝ) 0 ×ˢ Ioo (-2:ℝ) 2 ⊆ Ω := by
  intro p hp
  exact ⟨hp.1.1,by linarith [hp.1.2],hp.2.1,hp.2.2,Or.inl hp.1.2⟩
lemma right_open_subset : Ioo (0:ℝ) 2 ×ˢ Ioo (-a) a ⊆ Ω := by
  intro p hp
  refine ⟨by linarith [hp.1.1],hp.1.2,by linarith [hp.2.1,show a=1/4 from rfl],by linarith [hp.2.2,show a=1/4 from rfl],Or.inr (abs_lt.mpr hp.2)⟩
lemma closure_Ω : closure Ω=closedShape := by
  apply Subset.antisymm (closure_minimal Ω_subset_shape shape_closed)
  have hl := closure_mono left_open_subset
  have hr := closure_mono right_open_subset
  rw [closure_prod_eq,closure_Ioo (by norm_num : (-2:ℝ)≠0),closure_Ioo (by norm_num : (-2:ℝ)≠2)] at hl
  rw [closure_prod_eq,closure_Ioo (by norm_num : (0:ℝ)≠2),closure_Ioo (by linarith [apos] : -a≠a)] at hr
  exact union_subset hl hr

def gx (p : Point) : ℝ := max 0 (-p.1)
def gy (p : Point) : ℝ := max 0 (a-|p.2|)
lemma gx_nonneg (p : Point) : 0≤gx p := le_max_left _ _
lemma gy_nonneg (p : Point) : 0≤gy p := le_max_left _ _
lemma gy_le (p : Point) : gy p≤a := max_le apos.le (by linarith [abs_nonneg p.2])
lemma center_mem {U : Set Point} {r : ℝ} (hr : 0<r) {p : Point} (hp : p∈Center U r) : p∈U := hp (by simp [ball,sqDist,show 0<r^2 by positivity])

lemma coords_gap {p q : Point} {r : ℝ} (hr : 0<r) (hq : q∈ball r p) :
    |q.1-p.1|<r ∧ |q.2-p.2|<r := by
  change (p.1-q.1)^2+(p.2-q.2)^2<r^2 at hq
  have h1 : (q.1-p.1)^2<r^2 := by nlinarith [sq_nonneg (p.2-q.2)]
  have h2 : (q.2-p.2)^2<r^2 := by nlinarith [sq_nonneg (p.1-q.1)]
  exact ⟨(sq_lt_sq₀ (abs_nonneg _) hr.le).mp (by rwa [sq_abs]),(sq_lt_sq₀ (abs_nonneg _) hr.le).mp (by rwa [sq_abs])⟩

lemma nearest_forbidden (p : Point) :
    ∃ q : Point, 0≤q.1 ∧ a≤|q.2| ∧ sqDist p q=gx p^2+gy p^2 := by
  let q : Point := (max 0 p.1,if 0≤p.2 then max a p.2 else min (-a) p.2)
  refine ⟨q,le_max_left _ _,?_,?_⟩
  · dsimp [q]
    split_ifs with h
    · rw [abs_of_nonneg (le_trans apos.le (le_max_left _ _))]; exact le_max_left _ _
    · rw [abs_of_nonpos (le_trans (min_le_left _ _) (by linarith [apos]))]
      linarith [min_le_left (-a) p.2]
  · unfold sqDist gx gy
    dsimp [q]
    by_cases hx : 0≤p.1
    · rw [max_eq_right hx,max_eq_left (by linarith : -p.1≤0)]
      by_cases hy : 0≤p.2
      · rw [if_pos hy,abs_of_nonneg hy]; by_cases H : a≤p.2
        · rw [max_eq_right H,max_eq_left (by linarith : a-p.2≤0)]; ring
        · rw [max_eq_left (by linarith : p.2≤a),max_eq_right (by linarith : 0≤a-p.2)]; ring
      · rw [if_neg hy,abs_of_neg (lt_of_not_ge hy)]
        by_cases H : p.2≤ -a
        · rw [min_eq_right H,max_eq_left (by linarith : a- -p.2≤0)]; ring
        · rw [min_eq_left (by linarith : -a≤p.2),max_eq_right (by linarith : 0≤a- -p.2)]; ring
    · rw [max_eq_left (le_of_not_ge hx),max_eq_right (by linarith : 0≤ -p.1)]
      by_cases hy : 0≤p.2
      · rw [if_pos hy,abs_of_nonneg hy]; by_cases H : a≤p.2
        · rw [max_eq_right H,max_eq_left (by linarith : a-p.2≤0)]; ring
        · rw [max_eq_left (by linarith : p.2≤a),max_eq_right (by linarith : 0≤a-p.2)]; ring
      · rw [if_neg hy,abs_of_neg (lt_of_not_ge hy)]
        by_cases H : p.2≤ -a
        · rw [min_eq_right H,max_eq_left (by linarith : a- -p.2≤0)]; ring
        · rw [min_eq_left (by linarith : -a≤p.2),max_eq_right (by linarith : 0≤a- -p.2)]; ring

lemma forbidden_dist {p q : Point} (hx : 0≤q.1) (hy : a≤|q.2|) :
    gx p^2+gy p^2≤sqDist p q := by
  have h1 : gx p≤|p.1-q.1| := max_le (abs_nonneg _) (by linarith [neg_le_abs (p.1-q.1)])
  have h2 : gy p≤|p.2-q.2| := max_le (abs_nonneg _) (by
    have H := abs_sub_abs_le_abs_sub q.2 p.2
    rw [abs_sub_comm q.2 p.2] at H
    linarith)
  have H1 := (sq_le_sq₀ (gx_nonneg p) (abs_nonneg _)).mpr h1
  have H2 := (sq_le_sq₀ (gy_nonneg p) (abs_nonneg _)).mpr h2
  rw [sq_abs] at H1 H2
  unfold sqDist
  linarith

def centerSpec (r : ℝ) (p : Point) : Prop :=
  -2+r≤p.1 ∧ p.1≤2-r ∧ -2+r≤p.2 ∧ p.2≤2-r ∧ r^2≤gx p^2+gy p^2

theorem center_iff {r : ℝ} (hr : 0<r) {p : Point} : p∈C r ↔ centerSpec r p := by
  constructor
  · intro hp
    have hΩ := center_mem hr hp
    have hl : -2+r≤p.1 := by
      by_contra! h
      have hh : (-2-p.1)^2<r^2 := by nlinarith [hΩ.1]
      have hq : (-2,p.2)∈ball r p := by change (p.1- -2)^2+(p.2-p.2)^2<r^2; nlinarith
      have hn := hp hq
      exact (lt_irrefl _ hn.1)
    have ht : p.1≤2-r := by
      by_contra! h
      have hh : (2-p.1)^2<r^2 := by nlinarith [hΩ.2.1]
      have hq : (2,p.2)∈ball r p := by change (p.1-2)^2+(p.2-p.2)^2<r^2; nlinarith
      exact (lt_irrefl _ (hp hq).2.1)
    have hb : -2+r≤p.2 := by
      by_contra! h
      have hh : (-2-p.2)^2<r^2 := by nlinarith [hΩ.2.2.1]
      have hq : (p.1,-2)∈ball r p := by change (p.1-p.1)^2+(p.2- -2)^2<r^2; nlinarith
      exact (lt_irrefl _ (hp hq).2.2.1)
    have hu : p.2≤2-r := by
      by_contra! h
      have hh : (2-p.2)^2<r^2 := by nlinarith [hΩ.2.2.2.1]
      have hq : (p.1,2)∈ball r p := by change (p.1-p.1)^2+(p.2-2)^2<r^2; nlinarith
      exact (lt_irrefl _ (hp hq).2.2.2.1)
    refine ⟨hl,ht,hb,hu,?_⟩
    by_contra! h
    obtain ⟨q,hqx,hqy,he⟩ := nearest_forbidden p
    have hq : q∈ball r p := by change sqDist p q<r^2; rw [he]; exact h
    rcases (hp hq).2.2.2.2 with H|H <;> linarith
  · rintro ⟨hl,ht,hb,hu,hs⟩ q hq
    have ⟨h1,h2⟩ := coords_gap hr hq
    obtain ⟨h1a,h1b⟩ := abs_lt.mp h1
    obtain ⟨h2a,h2b⟩ := abs_lt.mp h2
    refine ⟨by linarith,by linarith,by linarith,by linarith,?_⟩
    by_contra! H
    have HD := forbidden_dist (p:=p) H.1 H.2
    change sqDist p q<r^2 at hq
    linarith
lemma center_closed {r : ℝ} (hr : 0<r) : IsClosed (C r) := by
  have he : C r={p |centerSpec r p} := Set.ext fun p=>center_iff hr
  rw [he]
  have hx : Continuous gx := continuous_const.max continuous_fst.neg
  have hy : Continuous gy := continuous_const.max (continuous_const.sub continuous_snd.abs)
  unfold centerSpec
  exact (isClosed_le continuous_const continuous_fst).inter ((isClosed_le continuous_fst continuous_const).inter
    ((isClosed_le continuous_const continuous_snd).inter ((isClosed_le continuous_snd continuous_const).inter
      (isClosed_le continuous_const ((hx.pow 2).add (hy.pow 2))))))

end
end CS
