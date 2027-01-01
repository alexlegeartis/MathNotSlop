import Erosion
import Mathlib.MeasureTheory.Measure.Real
open scoped ENNReal
open Set Filter Topology MeasureTheory
namespace CS
noncomputable section

lemma volume_rect (l r b t : ℝ) : volume (rectangle l r b t) =
    ENNReal.ofReal (r-l)*ENNReal.ofReal (t-b) := by
  rw [rectangle,Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Icc,Real.volume_Icc]
lemma area_rect {l r b t : ℝ} (h1 : l≤r) (h2 : b≤t) :
    area (rectangle l r b t)=(r-l)*(t-b) := by
  rw [area,Measure.real,volume_rect,ENNReal.toReal_mul,ENNReal.toReal_ofReal (sub_nonneg.mpr h1),ENNReal.toReal_ofReal (sub_nonneg.mpr h2)]
lemma finite_subΩ {E : Set Point} (h : E⊆Ω) : volume E≠∞ := by
  have H := measure_mono (μ:=(volume : Measure Point)) (h.trans Ω_subset_box)
  rw [volume_rect] at H
  exact ne_top_of_le_ne_top (by finiteness) H
lemma area_mono {E F : Set Point} (h : E⊆F) (hF : F⊆Ω) : area E≤area F :=
  measureReal_mono h (finite_subΩ hF)

def leftOpen : Set Point := Ioo (-2:ℝ) 0 ×ˢ Ioo (-2:ℝ) 2
def armHalf : Set Point := Ico (0:ℝ) 2 ×ˢ Ioo (-a) a
lemma Ω_partition : Ω=leftOpen∪armHalf := by
  ext p
  constructor
  · intro hp
    by_cases h : p.1<0
    · exact Or.inl ⟨⟨hp.1,h⟩,⟨hp.2.2.1,hp.2.2.2.1⟩⟩
    · refine Or.inr ⟨⟨le_of_not_gt h,hp.2.1⟩,abs_lt.mp (hp.2.2.2.2.resolve_left h)⟩
  · rintro (hp|hp)
    · exact left_open_subset hp
    · refine ⟨by linarith [hp.1.1],hp.1.2,by linarith [hp.2.1,show a=1/4 from rfl],by linarith [hp.2.2,show a=1/4 from rfl],Or.inr (abs_lt.mpr hp.2)⟩
lemma partition_disjoint : Disjoint leftOpen armHalf := by
  refine disjoint_left.mpr ?_
  intro p hp hq
  have h1 : p.1<0 := hp.1.2
  have h2 : 0≤p.1 := hq.1.1
  linarith
lemma area_Ω : area Ω=9 := by
  have hm : volume Ω≠∞ := finite_subΩ Subset.rfl
  have h1 : volume leftOpen≠∞ := finite_subΩ (by rw [Ω_partition]; exact subset_union_left)
  have h2 : volume armHalf≠∞ := finite_subΩ (by rw [Ω_partition]; exact subset_union_right)
  rw [Ω_partition,area,measureReal_union partition_disjoint (measurableSet_Ico.prod measurableSet_Ioo) h1 h2]
  unfold leftOpen armHalf
  rw [Measure.volume_eq_prod,measureReal_prod_prod,measureReal_prod_prod]
  simp [Measure.real,Real.volume_Ioo,Real.volume_Ico,a]
  norm_num

def Sweep (r : ℝ) (S : Set Point) : Set Point := {p | ∃ q∈S, p∈ball r q}
lemma sweep_open (r : ℝ) (S : Set Point) : IsOpen (Sweep r S) := by
  have H : Sweep r S=⋃ q : S,ball r q := by
    ext p; simp [Sweep]
  rw [H]
  apply isOpen_iUnion
  intro q
  exact isOpen_lt (by unfold sqDist; fun_prop) continuous_const
lemma sweep_mono (r : ℝ) {S T : Set Point} (h : S⊆T) : Sweep r S⊆Sweep r T := by
  rintro p ⟨q,hq,hb⟩; exact ⟨q,h hq,hb⟩
lemma sweep_subset {U : Set Point} {r : ℝ} {S : Set Point} (h : S⊆Center U r) : Sweep r S⊆U := by
  rintro p ⟨q,hq,hp⟩; exact h hq hp

def E0 := Sweep a Core
def E1 := Sweep a (C a)
def V0 := area E0
def V1 := area E1
lemma E0_subset_E1 : E0⊆E1 := sweep_mono _ (fun p hp=>(core_subset hp).1)
lemma E1_subset : E1⊆Ω := sweep_subset Subset.rfl
lemma E0_subset : E0⊆Ω := E0_subset_E1.trans E1_subset
lemma E0_open : IsOpen E0 := sweep_open _ _
lemma E1_open : IsOpen E1 := sweep_open _ _
lemma E0_left {p : Point} (hp : p∈E0) : p.1<a := by
  obtain ⟨q,hq,hp'⟩ := hp
  have hx : q.1≤0 := (core_subset hq).2
  have hh := (abs_lt.mp (coords_gap apos hp').1).2
  linarith
lemma V0_lower : 21/4≤V0 := by
  have h : rectangle (-2+a) (-a) (-2+a) (2-a)⊆E0 := by
    intro p hp
    exact ⟨p,core_rect hp,by simp [ball,sqDist,show 0<a^2 by positivity [apos]]⟩
  have H := area_mono h E0_subset
  rw [area_rect (by norm_num [a]) (by norm_num [a])] at H
  norm_num [V0,a] at H ⊢
  exact H
lemma V0_above_inball : Real.pi*(R Ω)^2<V0 := inball_area_lt.trans_le V0_lower

def armPatch := rectangle (1/2) 1 (-a/2) (a/2)
lemma armPatch_area : area armPatch>0 := by unfold armPatch; rw [area_rect (by norm_num) (by norm_num [a])]; norm_num [a]
lemma armPatch_in : armPatch⊆E1 := by
  intro p hp
  have hx : 1/2≤p.1 := hp.1.1
  have hx' : p.1≤1 := hp.1.2
  have hy : |p.2|≤a/2 := abs_le.mpr ⟨by linarith [hp.2.1],hp.2.2⟩
  refine ⟨(p.1,0),arm_center (by linarith) (by linarith [show a=1/4 from rfl]),?_⟩
  change (p.1-p.1)^2+(0-p.2)^2<a^2
  have H := (sq_le_sq₀ (abs_nonneg _) (by positivity [apos])).mpr hy
  rw [sq_abs] at H
  nlinarith [sq_pos_of_pos apos]
lemma armPatch_disjoint : Disjoint E0 armPatch := by
  apply disjoint_left.mpr
  intro p h0 hp
  have h1 : 1/2≤p.1 := hp.1.1
  linarith [E0_left h0,show a=1/4 from rfl]
lemma V0_lt_V1 : V0<V1 := by
  have h : E0∪armPatch⊆E1 := union_subset E0_subset_E1 armPatch_in
  have H := area_mono h E1_subset
  rw [area,measureReal_union armPatch_disjoint (measurableSet_Icc.prod measurableSet_Icc)
    (finite_subΩ E0_subset) (finite_subΩ (armPatch_in.trans E1_subset))] at H
  change V0+area armPatch≤V1 at H
  linarith [armPatch_area]

def cornerPatch := rectangle (-2+a/16) (-2+a/8) (2-a/8) (2-a/16)
lemma cornerPatch_area : area cornerPatch>0 := by unfold cornerPatch; rw [area_rect (by norm_num [a]) (by norm_num [a])]; norm_num [a]
lemma cornerPatch_in : cornerPatch⊆Ω := by
  intro p hp
  have h1 : -2+a/16≤p.1 := hp.1.1
  have h2 : p.1≤ -2+a/8 := hp.1.2
  have h3 : 2-a/8≤p.2 := hp.2.1
  have h4 : p.2≤2-a/16 := hp.2.2
  exact ⟨by linarith [apos],by linarith [show a=1/4 from rfl],by linarith [show a=1/4 from rfl],by linarith [apos],Or.inl (by linarith [show a=1/4 from rfl])⟩
lemma cornerPatch_disjoint : Disjoint E1 cornerPatch := by
  apply disjoint_left.mpr
  rintro p ⟨q,hq,hp⟩ hP
  obtain ⟨hl,hu,hb,ht,hs⟩ := (center_iff apos).mp hq
  have hx : p.1≤ -2+a/8 := hP.1.2
  have hy : 2-a/8≤p.2 := hP.2.1
  have h1 : 7*a/8≤q.1-p.1 := by linarith
  have h2 : 7*a/8≤p.2-q.2 := by linarith
  have hh1 := (sq_le_sq₀ (by positivity [apos] : 0≤7*a/8) (by linarith [apos] : 0≤q.1-p.1)).mpr h1
  have hh2 := (sq_le_sq₀ (by positivity [apos] : 0≤7*a/8) (by linarith [apos] : 0≤p.2-q.2)).mpr h2
  change (q.1-p.1)^2+(q.2-p.2)^2<a^2 at hp
  nlinarith [sq_pos_of_pos apos]
lemma V1_lt_M : V1<area Ω := by
  have H := area_mono (union_subset E1_subset cornerPatch_in) (Subset.rfl : Ω⊆Ω)
  rw [area,measureReal_union cornerPatch_disjoint (measurableSet_Icc.prod measurableSet_Icc)
    (finite_subΩ E1_subset) (finite_subΩ cornerPatch_in)] at H
  change V1+area cornerPatch≤area Ω at H
  linarith [cornerPatch_area]
end
end CS
