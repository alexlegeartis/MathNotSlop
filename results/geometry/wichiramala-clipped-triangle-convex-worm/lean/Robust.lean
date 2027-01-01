import SourceScope
noncomputable section
open Set
namespace Wichiramala

-- A small error in the displayed first cut height is harmless.
def relax : ℝ := 1/10000
def RelaxedCut (z:Pt):Prop :=
  -z.2≤0 ∧ z.2-z.1≤0 ∧ z.2+z.1≤1 ∧ p*z.1+q*z.2≤c+relax
def RelaxedSet : Set Pt := {z | RelaxedCut z}

lemma convex_relaxed : Convex ℝ RelaxedSet := by
  intro x hx y hy s t hs ht hst
  change RelaxedCut x at hx; change RelaxedCut y at hy
  rcases hx with ⟨hx0,hx1,hx2,hx3⟩
  rcases hy with ⟨hy0,hy1,hy2,hy3⟩
  have H0:=add_le_add (mul_le_mul_of_nonneg_left hx0 hs) (mul_le_mul_of_nonneg_left hy0 ht)
  have H1:=add_le_add (mul_le_mul_of_nonneg_left hx1 hs) (mul_le_mul_of_nonneg_left hy1 ht)
  have H2:=add_le_add (mul_le_mul_of_nonneg_left hx2 hs) (mul_le_mul_of_nonneg_left hy2 ht)
  have H3:=add_le_add (mul_le_mul_of_nonneg_left hx3 hs) (mul_le_mul_of_nonneg_left hy3 ht)
  change RelaxedCut (s•x+t•y)
  change -(s*x.2+t*y.2)≤0 ∧ (s*x.2+t*y.2)-(s*x.1+t*y.1)≤0 ∧
    (s*x.2+t*y.2)+(s*x.1+t*y.1)≤1 ∧
    p*(s*x.1+t*y.1)+q*(s*x.2+t*y.2)≤c+relax
  exact ⟨by linarith only [H0],by linarith only [H1],by nlinarith only [H2,hst],
    by nlinarith only [H3,congrArg (fun z:ℝ=>(c+relax)*z) hst]⟩

def qvAt (b:ℝ) (i:Fin 4):Pt :=
  if i=3 then (b,b) else qv i

def PlaneQAt (b:ℝ):Set Plane :=
  convexHull ℝ (range (fun i:Fin 4=>toPlane (qvAt b i)))

lemma cut_relaxed {z:Pt} (h:Cut z):RelaxedCut z :=
  ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.trans (by unfold relax; linarith)⟩

lemma qvAt_relaxed {b:ℝ} (hb:|b-a|≤relax) (i:Fin 4):RelaxedCut (qvAt b i):=by
  by_cases hi:i=3
  · have hh: -relax≤b-a ∧ b-a≤relax:=abs_le.mp hb
    have H0:0≤b:=by unfold a relax at hh; linarith
    have H1:b≤1/2:=by unfold a relax at hh; linarith
    have H2:b/3≤c+relax:=by unfold c relax at *; linarith
    simp only [qvAt,hi,if_true,RelaxedCut]
    refine ⟨by linarith,by linarith,by linarith,?_⟩
    rw [←add_mul,pq]
    linarith
  · rw [qvAt,if_neg hi]
    exact cut_relaxed (qv_cut i)

lemma planeQAt_relaxed {b:ℝ} (hb:|b-a|≤relax) {z:Plane} (hz:z∈PlaneQAt b):
    RelaxedCut (fromPlane z):=by
  have Himage:PlaneQAt b=toPlane '' convexHull ℝ (range (qvAt b)):=by
    change convexHull ℝ (range (toPlane ∘ qvAt b))=
      planeLE.toLinearMap '' convexHull ℝ (range (qvAt b))
    rw [LinearMap.image_convexHull,Set.range_comp]; rfl
  rw [Himage] at hz
  obtain ⟨w,hw,rfl⟩:=hz
  rw [from_to]
  apply convexHull_min _ convex_relaxed hw
  rintro _ ⟨i,rfl⟩
  exact qvAt_relaxed hb i

def RFits (e t:Pt):Prop := ∀ i:Fin 4,RelaxedCut (place e t (v i))

lemma rfits_formA {e t:Pt} (h:RFits e t) (i j k:Fin 4):formA i j k e≤1:=by
  have H0: n0 (rot e (v i))≤t.2:=by
    have H:-(t.2+(rot e (v i)).2)≤0:=(h i).1
    unfold n0; linarith
  have H1: n1 (rot e (v j))≤t.1-t.2:=by
    have H:(t.2+(rot e (v j)).2)-(t.1+(rot e (v j)).1)≤0:=(h j).2.1
    unfold n1; linarith
  have H2: n2 (rot e (v k))≤1-t.1-t.2:=by
    have H:(t.2+(rot e (v k)).2)+(t.1+(rot e (v k)).1)≤1:=(h k).2.2.1
    unfold n2; linarith
  unfold formA; linarith

lemma rfits_formB {e t:Pt} (h:RFits e t) (i j k:Fin 4):formB i j k e≤1+relax/c:=by
  have H0: n0 (rot e (v i))≤t.2:=by
    have H:-(t.2+(rot e (v i)).2)≤0:=(h i).1
    unfold n0; linarith
  have H1: n1 (rot e (v j))≤t.1-t.2:=by
    have H:(t.2+(rot e (v j)).2)-(t.1+(rot e (v j)).1)≤0:=(h j).2.1
    unfold n1; linarith
  have H3: n3 (rot e (v k))≤c+relax-p*t.1-q*t.2:=by
    have H:p*(t.1+(rot e (v k)).1)+q*(t.2+(rot e (v k)).2)≤c+relax:=(h k).2.2.2
    unfold n3; linarith
  have h0:=mul_le_mul_of_nonneg_left H0 (add_nonneg p_pos.le q_pos.le)
  have h1:=mul_le_mul_of_nonneg_left H1 p_pos.le
  unfold formB
  apply (div_le_iff₀ c_pos).mpr
  have Hright:(1+relax/c)*c=c+relax:=by rw [add_mul,one_mul,div_mul_cancel₀ _ c_pos.ne']
  rw [Hright]
  linarith

lemma no_rfit (e t:Pt) (he:Unit e):¬RFits e t:=by
  intro h
  rcases uniform_margin e he with ⟨i,j,k,hlt⟩|⟨i,j,k,hlt⟩
  · have H:=rfits_formA h i j k
    unfold margin at hlt; linarith
  · have H:=rfits_formB h i j k
    have Hc:1+relax/c<margin:=by norm_num [relax,c,a,margin]
    exact (not_lt_of_ge (H.trans Hc.le)) hlt

lemma flip_rfits (e t:Pt)
    (h:∀ i:Fin 4,RelaxedCut (place e t ((v i).1,-(v i).2))):
    RFits (-e.1,-e.2) (t.1+e.1*(1108/2900),t.2+e.2*(1108/2900)):=by
  intro i
  obtain ⟨j,hj⟩:=reverse_vertex i
  have heq:place (-e.1,-e.2) (t.1+e.1*(1108/2900),t.2+e.2*(1108/2900)) (v i)=
      place e t ((v j).1,-(v j).2):=by
    rw [hj]; apply Prod.ext <;> simp [place,rot] <;> ring
  rw [heq]; exact h j

theorem no_euclidean_placement_at {b:ℝ} (hb:|b-a|≤relax)
    (f:Plane→Plane) (hf:Isometry f):¬f '' PlaneArc⊆PlaneQAt b:=by
  intro h
  let g:Pt→Pt:=fun z=>fromPlane (f (toPlane z))
  have hg:EucIso g:=plane_isometry f hf
  have hv:∀ i:Fin 4,RelaxedCut (g (v i)):=by
    intro i
    exact planeQAt_relaxed hb (h ⟨toPlane (v i),vertex_plane_mem i,rfl⟩)
  obtain ⟨e,t,he,H⟩:=isometry_normal_form g hg
  rcases H with H|H
  · apply no_rfit e t he
    intro i; rw [←H (v i)]; exact hv i
  · have Hfit:∀ i:Fin 4,RelaxedCut (place e t ((v i).1,-(v i).2)):=by
      intro i; rw [←H (v i)]; exact hv i
    exact no_rfit _ _ (flip_unit he) (flip_rfits e t Hfit)

theorem not_cover_perturbation {b:ℝ} (hb:|b-a|≤1/10000):
    ¬∀ s:Set Plane,SourceConvexUnitArc s→∃ f:Plane→Plane,Isometry f∧f '' s⊆PlaneQAt b:=by
  intro h
  obtain ⟨f,hf,hs⟩:=h PlaneArc planeArc_source_class
  exact no_euclidean_placement_at hb f hf hs

end Wichiramala
