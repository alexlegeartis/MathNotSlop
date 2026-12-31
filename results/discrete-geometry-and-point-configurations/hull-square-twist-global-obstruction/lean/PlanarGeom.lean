import FaceTopology

namespace SquareTwist

abbrev AllEdge := Fin 60
def wholeEdge (i : AllEdge) : Edge := if h : i.val<40 then (crease ⟨i.val,h⟩).full.edge else boundary ⟨i.val-40,by omega⟩
def xz (k : Bool) (p : ZP) : ℤ := if k then p.1 else p.2
def xr (k : Bool) (p : P) : ℝ := if k then p.1 else p.2

def AxisBefore (k : Bool) (e f : Edge) : Prop :=
  max (xz k e.a) (xz k e.b) ≤ min (xz k f.a) (xz k f.b) ∧
  (xz k e.a≠xz k e.b ∨ xz k f.a≠xz k f.b)
instance instAxisBeforeDec (k : Bool) (e f : Edge) : Decidable (AxisBefore k e f) := by unfold AxisBefore; infer_instance

def SideSep (e f : Edge) : Prop :=
  (0≤cz e.a e.b f.a ∧ 0≤cz e.a e.b f.b ∧ (0<cz e.a e.b f.a ∨ 0<cz e.a e.b f.b)) ∨
  (cz e.a e.b f.a≤0 ∧ cz e.a e.b f.b≤0 ∧ (cz e.a e.b f.a<0 ∨ cz e.a e.b f.b<0))
instance instSideSepDec (e f : Edge) : Decidable (SideSep e f) := by unfold SideSep; infer_instance

def EdgeSep (e f : Edge) : Prop := AxisBefore true e f ∨ AxisBefore true f e ∨
    AxisBefore false e f ∨ AxisBefore false f e ∨ SideSep e f ∨ SideSep f e
instance instEdgeSepDec (e f : Edge) : Decidable (EdgeSep e f) := by unfold EdgeSep; infer_instance

def AxisOutside (k : Bool) (e : Edge) (v : ZP) : Prop := xz k e.a≠xz k e.b ∧
  (xz k v≤min (xz k e.a) (xz k e.b) ∨ max (xz k e.a) (xz k e.b)≤xz k v)
instance instAxisOutsideDec (k : Bool) (e : Edge) (v : ZP) : Decidable (AxisOutside k e v) := by unfold AxisOutside; infer_instance

def VertexOutside (e : Edge) (v : ZP) : Prop := cz e.a e.b v≠0 ∨ AxisOutside true e v ∨ AxisOutside false e v
instance instVertexOutsideDec (e : Edge) (v : ZP) : Decidable (VertexOutside e v) := by unfold VertexOutside; infer_instance

def edgeOpen (e : Edge) (p : P) : Prop := openSeg (rp e.a) (rp e.b) p

lemma axis_cast (k : Bool) (p : ZP) : (xz k p:ℝ)=xr k (rp p) := by cases k <;> rfl
lemma axis_mix (k : Bool) (a b : P) (t : ℝ) : xr k (mix a b t)=(1-t)*xr k a+t*xr k b := by cases k <;> rfl

lemma mix_bounds (a b t : ℝ) (ht : 0<t) (ht1 : t<1) :
   min a b ≤ (1-t)*a+t*b ∧ (1-t)*a+t*b ≤ max a b ∧
   (a≠b → min a b < (1-t)*a+t*b ∧ (1-t)*a+t*b < max a b) := by
  by_cases hab : a≤b
  · rw [min_eq_left hab,max_eq_right hab]
    have h1 := mul_nonneg ht.le (sub_nonneg.mpr hab)
    have h2 := mul_nonneg (by linarith : 0≤1-t) (sub_nonneg.mpr hab)
    refine ⟨by linarith, by linarith,?_⟩
    intro hn
    have hb : 0<b-a := sub_pos.mpr (lt_of_le_of_ne hab hn)
    have h1 := mul_pos ht hb
    have h2 := mul_pos (by linarith : 0<1-t) hb
    exact ⟨by linarith,by linarith⟩
  · have hba : b≤a := le_of_not_ge hab
    rw [min_eq_right hba,max_eq_left hba]
    have h1 := mul_nonneg (by linarith : 0≤1-t) (sub_nonneg.mpr hba)
    have h2 := mul_nonneg ht.le (sub_nonneg.mpr hba)
    refine ⟨by linarith, by linarith,?_⟩
    intro hn
    have hb : 0<a-b := sub_pos.mpr (lt_of_le_of_ne hba hn.symm)
    have h1 := mul_pos (by linarith : 0<1-t) hb
    have h2 := mul_pos ht hb
    exact ⟨by linarith,by linarith⟩

lemma edge_projection_bounds (k : Bool) {e : Edge} {p : P} (hp : edgeOpen e p) :
    ((min (xz k e.a) (xz k e.b):ℤ):ℝ) ≤ xr k p ∧ xr k p ≤ ((max (xz k e.a) (xz k e.b):ℤ):ℝ) ∧
    (xz k e.a≠xz k e.b → ((min (xz k e.a) (xz k e.b):ℤ):ℝ) < xr k p ∧ xr k p < ((max (xz k e.a) (xz k e.b):ℤ):ℝ)) := by
  obtain ⟨t,ht,ht1,rfl⟩ := hp
  rw [axis_mix,←axis_cast,←axis_cast]
  push_cast
  have h := mix_bounds (xz k e.a:ℝ) (xz k e.b:ℝ) t ht ht1
  exact ⟨h.1,h.2.1,fun hn=>h.2.2 (by exact_mod_cast hn)⟩

lemma axis_disjoint {k : Bool} {e f : Edge} (hs : AxisBefore k e f) {p : P} (he : edgeOpen e p) (hf : edgeOpen f p) : False := by
  have h1 := edge_projection_bounds k he
  have h2 := edge_projection_bounds k hf
  have hh : ((max (xz k e.a) (xz k e.b):ℤ):ℝ) ≤ ((min (xz k f.a) (xz k f.b):ℤ):ℝ) := by exact_mod_cast hs.1
  rcases hs.2 with he'|hf'
  · have hr := (h1.2.2 he').2
    exact (not_lt_of_ge ((h2.1.trans' hh).trans (le_refl _))) hr
  · have hl := (h2.2.2 hf').1
    exact (not_lt_of_ge (h1.2.1.trans hh)) hl

lemma edge_open_cross_zero {e : Edge} {p : P} (hp : edgeOpen e p) : cross (rp e.a) (rp e.b) p=0 := by
  obtain ⟨t,_,_,rfl⟩ := hp
  simp [cross_mix]

lemma side_disjoint {e f : Edge} (hs : SideSep e f) {p : P} (he : edgeOpen e p) (hf : edgeOpen f p) : False := by
  have hz := edge_open_cross_zero he
  obtain ⟨t,ht,ht1,rfl⟩ := hf
  rw [cross_mix,←cz_cast,←cz_cast] at hz
  have ht0 : 0<1-t := by linarith
  rcases hs with ⟨ha,hb,hs⟩|⟨ha,hb,hs⟩
  · have ha' : 0≤(cz e.a e.b f.a:ℝ) := by exact_mod_cast ha
    have hb' : 0≤(cz e.a e.b f.b:ℝ) := by exact_mod_cast hb
    rcases hs with hs|hs
    · have hp := add_pos_of_pos_of_nonneg (mul_pos ht0 (by exact_mod_cast hs : 0<(cz e.a e.b f.a:ℝ))) (mul_nonneg ht.le hb')
      linarith
    · have hp := add_pos_of_nonneg_of_pos (mul_nonneg ht0.le ha') (mul_pos ht (by exact_mod_cast hs : 0<(cz e.a e.b f.b:ℝ)))
      linarith
  · have ha' : (cz e.a e.b f.a:ℝ)≤0 := by exact_mod_cast ha
    have hb' : (cz e.a e.b f.b:ℝ)≤0 := by exact_mod_cast hb
    rcases hs with hs|hs
    · have hp := add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg ht0 (by exact_mod_cast hs : (cz e.a e.b f.a:ℝ)<0)) (mul_nonpos_of_nonneg_of_nonpos ht.le hb')
      linarith
    · have hp := add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos ht0.le ha') (mul_neg_of_pos_of_neg ht (by exact_mod_cast hs : (cz e.a e.b f.b:ℝ)<0))
      linarith

lemma edge_sep_disjoint {e f : Edge} (hs : EdgeSep e f) {p : P} (he : edgeOpen e p) (hf : edgeOpen f p) : False := by
  rcases hs with hs|hs|hs|hs|hs|hs
  · exact axis_disjoint hs he hf
  · exact axis_disjoint hs hf he
  · exact axis_disjoint hs he hf
  · exact axis_disjoint hs hf he
  · exact side_disjoint hs he hf
  · exact side_disjoint hs hf he

lemma axis_vertex_outside {k : Bool} {e : Edge} {v : ZP} (h : AxisOutside k e v) (hp : edgeOpen e (rp v)) : False := by
  have hb := (edge_projection_bounds k hp).2.2 h.1
  rw [←axis_cast] at hb
  rcases h.2 with h|h
  · exact (not_lt_of_ge (by exact_mod_cast h)) hb.1
  · exact (not_lt_of_ge (by exact_mod_cast h)) hb.2

lemma vertex_outside_open {e : Edge} {v : ZP} (h : VertexOutside e v) : ¬edgeOpen e (rp v) := by
  intro hp
  rcases h with h|h|h
  · have hz := edge_open_cross_zero hp
    rw [←cz_cast] at hz
    exact h (by exact_mod_cast hz)
  · exact axis_vertex_outside h hp
  · exact axis_vertex_outside h hp

end SquareTwist
