import Area
import Mathlib.Analysis.Convex.PathConnected
open Set Filter Topology MeasureTheory
namespace CS
noncomputable section

def vertex : Fin 8→Point := ![(-2,-2),(0,-2),(0,-a),(2,-a),(2,a),(0,a),(0,2),(-2,2)]
def edges : Fin 8→Set Point := ![
  rectangle (-2) 0 (-2) (-2), rectangle 0 0 (-2) (-a),
  rectangle 0 2 (-a) (-a), rectangle 2 2 (-a) a,
  rectangle 0 2 a a, rectangle 0 0 a 2,
  rectangle (-2) 0 2 2, rectangle (-2) (-2) (-2) 2]
def axisEdge (p q : Point) := rectangle (min p.1 q.1) (max p.1 q.1) (min p.2 q.2) (max p.2 q.2)

lemma vertex_injective : Function.Injective vertex := by
  intro i j h
  fin_cases i <;> fin_cases j <;> norm_num [vertex,a] at *
lemma vertex_axis (i : Fin 8) : (vertex i).1=(vertex (i+1)).1 ∨ (vertex i).2=(vertex (i+1)).2 := by
  fin_cases i <;> norm_num [vertex,a,Fin.add_def]
lemma edge_is_box (i : Fin 8) : edges i=axisEdge (vertex i) (vertex (i+1)) := by
  fin_cases i <;> norm_num [edges,vertex,axisEdge,a,Fin.add_def]
lemma edge_inter (i j : Fin 8) (hij : i≠j) {p : Point} (hi : p∈edges i) (hj : p∈edges j) :
    p∈({vertex i,vertex (i+1)}:Set Point) ∧ p∈({vertex j,vertex (j+1)}:Set Point) := by
  rcases p with ⟨x,y⟩
  fin_cases i <;> fin_cases j <;> norm_num [edges,vertex,rectangle,a,Fin.add_def] at * <;> grind

def Boundary := ⋃ i : Fin 8, edges i
lemma mem_boundary {p : Point} : p∈Boundary ↔ ∃ i : Fin 8,p∈edges i := by simp [Boundary]

lemma shape_spec {p : Point} :
    p∈closedShape ↔ -2≤p.1 ∧ p.1≤2 ∧ -2≤p.2 ∧ p.2≤2 ∧ (p.1≤0 ∨ |p.2|≤a) := by
  constructor
  · rcases p with ⟨x,y⟩
    rintro (h|h)
    · exact ⟨h.1.1,by linarith [h.1.2],h.2.1,h.2.2,Or.inl h.1.2⟩
    · exact ⟨by linarith [h.1.1],h.1.2,by linarith [h.2.1,show a=1/4 from rfl],
        by linarith [h.2.2,show a=1/4 from rfl],Or.inr (abs_le.mpr h.2)⟩
  · rintro ⟨h1,h2,h3,h4,h5⟩
    by_cases h : p.1≤0
    · exact Or.inl ⟨⟨h1,h⟩,⟨h3,h4⟩⟩
    · exact Or.inr ⟨⟨(lt_of_not_ge h).le,h2⟩,abs_le.mp (h5.resolve_left h)⟩

lemma Ω_eq_int_shape : Ω=interior closedShape := by
  apply Subset.antisymm (interior_maximal Ω_subset_shape Ω_open)
  intro p hp
  have H := shape_spec.mp (interior_subset hp)
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
  have T (q : Point) (hq : dist q p<ε) : q∈closedShape := interior_subset (hball hq)
  have he (x y : ℝ) (hx : |x|<ε) (hy : |y|<ε) :
      dist (p.1+x,p.2+y) p<ε := by
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
    change max |p.1+x-p.1| |p.2+y-p.2|<ε
    rw [show p.1+x-p.1=x by ring,show p.2+y-p.2=y by ring,max_lt_iff]
    exact ⟨hx,hy⟩
  have epos : |ε/2|<ε := by rw [abs_of_nonneg (by positivity)]; linarith
  have eneg : |-(ε/2)|<ε := by rwa [abs_neg]
  have ez : |(0:ℝ)|<ε := by simpa using hε
  have hp1 : -2<p.1 := by
    by_contra! h
    have hh := (shape_spec.mp (T (p.1-ε/2,p.2) (by simpa only [sub_eq_add_neg,add_zero] using he (-(ε/2)) 0 eneg ez))).1
    change -2≤p.1-ε/2 at hh
    linarith
  have hp2 : p.1<2 := by
    by_contra! h
    have hh := (shape_spec.mp (T (p.1+ε/2,p.2) (by simpa only [add_zero] using he (ε/2) 0 epos ez))).2.1
    change p.1+ε/2≤2 at hh
    linarith
  have hp3 : -2<p.2 := by
    by_contra! h
    have hh := (shape_spec.mp (T (p.1,p.2-ε/2) (by simpa only [sub_eq_add_neg,add_zero] using he 0 (-(ε/2)) ez eneg))).2.2.1
    change -2≤p.2-ε/2 at hh
    linarith
  have hp4 : p.2<2 := by
    by_contra! h
    have hh := (shape_spec.mp (T (p.1,p.2+ε/2) (by simpa only [add_zero] using he 0 (ε/2) ez epos))).2.2.2.1
    change p.2+ε/2≤2 at hh
    linarith
  refine ⟨hp1,hp2,hp3,hp4,?_⟩
  by_contra! h
  by_cases hy : 0≤p.2
  · rw [abs_of_nonneg hy] at h
    have hh := (shape_spec.mp (T (p.1+ε/2,p.2+ε/2) (he _ _ epos epos))).2.2.2.2
    change p.1+ε/2≤0 ∨ |p.2+ε/2|≤a at hh
    rw [abs_of_nonneg (by linarith)] at hh
    rcases hh with hh|hh <;> linarith [h.1,h.2]
  · have hy' := lt_of_not_ge hy
    rw [abs_of_neg hy'] at h
    have hh := (shape_spec.mp (T (p.1+ε/2,p.2-ε/2) (by simpa only [sub_eq_add_neg] using he (ε/2) (-(ε/2)) epos eneg))).2.2.2.2
    change p.1+ε/2≤0 ∨ |p.2-ε/2|≤a at hh
    rw [abs_of_nonpos (by linarith)] at hh
    rcases hh with hh|hh <;> linarith [h.1,h.2]

lemma frontier_Ω : frontier Ω=Boundary := by
  rw [frontier,closure_Ω,Ω_open.interior_eq]
  ext p
  rw [mem_boundary]
  rcases p with ⟨x,y⟩
  constructor
  · rintro ⟨h,hn⟩
    obtain ⟨h1,h2,h3,h4,h5⟩ := shape_spec.mp h
    change ¬(-2<x ∧ x<2 ∧ -2<y ∧ y<2 ∧ (x<0 ∨ |y|<a)) at hn
    by_cases hx1 : x= -2
    · refine ⟨7,?_⟩
      simp [edges,rectangle,hx1,h3,h4]
    by_cases hx2 : x=2
    · have hy : |y|≤a := h5.resolve_left (by simp [hx2])
      exact ⟨3,by simpa [edges,rectangle,hx2] using abs_le.mp hy⟩
    have xlo : -2<x := lt_of_le_of_ne h1 (Ne.symm hx1)
    have xhi : x<2 := lt_of_le_of_ne h2 hx2
    by_cases hy1 : y= -2
    · have hx : x≤0 := h5.resolve_right (by rw [hy1]; norm_num [a])
      refine ⟨0,?_⟩; simp [edges,rectangle,hy1,h1,hx]
    by_cases hy2 : y=2
    · have hx : x≤0 := h5.resolve_right (by rw [hy2]; norm_num [a])
      refine ⟨6,?_⟩; simp [edges,rectangle,hy2,h1,hx]
    have ylo : -2<y := lt_of_le_of_ne h3 (Ne.symm hy1)
    have yhi : y<2 := lt_of_le_of_ne h4 hy2
    have hn' : 0≤x ∧ a≤|y| := by
      push Not at hn
      exact hn xlo xhi ylo yhi
    by_cases hx0 : x=0
    · by_cases yy : y≤ -a
      · refine ⟨1,?_⟩; simp [edges,rectangle,hx0,h3,yy]
      · have yy' : a≤y := by
          by_cases H : 0≤y
          · rw [abs_of_nonneg H] at hn'; exact hn'.2
          · rw [abs_of_neg (lt_of_not_ge H)] at hn'
            linarith
        refine ⟨5,?_⟩; simp [edges,rectangle,hx0,h4,yy']
    · have xx : 0<x := lt_of_le_of_ne hn'.1 (Ne.symm hx0)
      have hy : |y|≤a := h5.resolve_left (by linarith)
      have he : |y|=a := le_antisymm hy hn'.2
      by_cases yy : 0≤y
      · rw [abs_of_nonneg yy] at he
        refine ⟨4,?_⟩; simp [edges,rectangle,he,hn'.1,h2]
      · rw [abs_of_neg (lt_of_not_ge yy)] at he
        have hey : y= -a := by linarith
        refine ⟨2,?_⟩; simp [edges,rectangle,hey,hn'.1,h2]
  · rintro ⟨i,hi⟩
    fin_cases i <;> simp [edges,rectangle,closedShape,Ω,a] at hi ⊢ <;> grind

lemma Ω_conn : IsConnected Ω := by
  have h : Ω=leftOpen∪(Ioo (-2:ℝ) 2 ×ˢ Ioo (-a) a) := by
    ext p
    constructor
    · intro hp
      rcases hp.2.2.2.2 with hx | hy
      · exact Or.inl ⟨⟨hp.1,hx⟩,⟨hp.2.2.1,hp.2.2.2.1⟩⟩
      · exact Or.inr ⟨⟨hp.1,hp.2.1⟩,abs_lt.mp hy⟩
    · rintro (hp|hp)
      · exact left_open_subset hp
      · refine ⟨hp.1.1,hp.1.2,by linarith [hp.2.1,show a=1/4 from rfl],by linarith [hp.2.2,show a=1/4 from rfl],Or.inr (abs_lt.mpr hp.2)⟩
  rw [h]
  refine IsConnected.union ⟨(-1,0),by norm_num [leftOpen,a]⟩
    (((convex_Ioo _ _).prod (convex_Ioo _ _)).isConnected ⟨(-1,0),by norm_num [leftOpen]⟩)
    (((convex_Ioo _ _).prod (convex_Ioo _ _)).isConnected ⟨(-1,0),by norm_num [a]⟩)

abbrev UnitCircle := ↥{p : Point | p.1^2+p.2^2=1}
def Jordan (U : Set Point) : Prop := IsOpen U ∧ Bornology.IsBounded U ∧ IsConnected U ∧
  ∃ f : UnitCircle→Point,Continuous f ∧ Function.Injective f ∧ range f=frontier U

def Frame {n : ℕ} [NeZero n] (v : Fin n→Point) : Prop :=
  Function.Injective v ∧ (∀ i,(v i).1=(v (i+1)).1 ∨ (v i).2=(v (i+1)).2) ∧
  ∀ i j, i≠j → ∀ p∈axisEdge (v i) (v (i+1)), ∀ (_ : p∈axisEdge (v j) (v (j+1))),
      p∈({v i,v (i+1)}:Set Point) ∧ p∈({v j,v (j+1)}:Set Point)

/-- Standard simple polygon/Jordan–Schoenflies fact: an injectively ordered
    finite polygonal loop with only adjacent-endpoint intersections is a Jordan
    curve; its open bounded connected interior is a Jordan domain. -/
def PolygonJordanInput : Prop := ∀ n : ℕ, ∀ [NeZero n],3≤n → ∀ (v : Fin n→Point),Frame v →
  ∀ U : Set Point,IsOpen U → Bornology.IsBounded U → IsConnected U →
  frontier U=⋃ i : Fin n,axisEdge (v i) (v (i+1)) → Jordan U
lemma frame_vertex : Frame vertex := by
  refine ⟨vertex_injective,vertex_axis,?_⟩
  intro i j hij p hp hq
  rw [←edge_is_box] at hp hq
  exact edge_inter i j hij hp hq
lemma Ω_jordan (prior : PolygonJordanInput) : Jordan Ω := by
  apply prior 8 (by norm_num) vertex frame_vertex Ω Ω_open Ω_bounded Ω_conn
  rw [frontier_Ω,Boundary]
  simp_rw [edge_is_box]

lemma edge_volume_zero (i : Fin 8) : volume (edges i)=0 := by
  fin_cases i <;> norm_num [edges,volume_rect,a]
lemma frontier_measure_zero : volume (frontier Ω)=0 := by
  rw [frontier_Ω,Boundary]
  exact measure_iUnion_null_iff.mpr edge_volume_zero
end
end CS
