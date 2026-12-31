import Faces
namespace Nandakumar
noncomputable section
open Set Metric Function
local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- A locally finite geometric triangulation of the Euclidean plane, together with the
equilateral triangulation and the piecewise affine bi-Lipschitz perturbation witnessing
all conclusions of Nandakumar's basic problem and the note's Theorem 1.
Here P = ℝ × ℝ has its usual plane topology; elen is the actual Euclidean distance. -/
structure RationalTriangulation (R η : ℝ) where
  L : ℝ
  sideLower : 1<L
  sideUpper : L<R
  f : V→P
  rationalVertices : ∀ v,ratPoint (f v)
  distinctVertices : Injective f
  noThreeCollinear : ∀ a b c, a≠b→a≠c→b≠c→noncol (f a) (f b) (f c)
  rationalEdges : ∀ u v,Adj u v→ ratLen (f u) (f v)
  edgeRange : ∀ u v,Adj u v→1<elen (f u) (f v) ∧ elen (f u) (f v)<R
  distinctEdges : ∀ a b c d,Adj a b→Adj c d→elen (f a) (f b)=elen (f c) (f d)→
    (a=c ∧ b=d) ∨ (a=d ∧ b=c)
  original : Arrangement (base L)
  perturbed : Arrangement f
  equilateral : ∀ u v,Adj u v→elen (base L u) (base L v)=L
  baseDisjoint : ∀ t s : Tri,t≠s→Disjoint (interior (Hull (base L) (vertexSet t))) (interior (Hull (base L) (vertexSet s)))
  disjoint : ∀ t s : Tri,t≠s→Disjoint (interior (Hull f (vertexSet t))) (interior (Hull f (vertexSet s)))
  vertexMember : ∀ v t,f v∈Hull f (vertexSet t) ↔ v∈vertexSet t
  actualIncidence : ∀ u v,Adj u v→∃ t s : Tri,t≠s ∧ {q : Tri | Hull f {u,v}⊆Hull f (vertexSet q)}={t,s}
  F : P ≃ₜ P
  mapsVertices : ∀ v,F (base L v)=f v
  mapsFaces : ∀ t : Tri,∀ s : Finset V,s⊆vertexSet t→F '' Hull (base L) s=Hull f s
  piecewiseAffine : ∀ t : Tri,∃ B : P→ₗ[ℝ]P,∃ b : P,∀ x∈Hull (base L) (vertexSet t),F x=B x+b
  close : ∀ x,elen (F x) x<η
  biLipschitz : ∃ α β : ℝ,0<α ∧ 0<β ∧ ∀ x y,α*elen x y≤elen (F x) (F y) ∧ elen (F x) (F y)≤β*elen x y

/-- Full theorem, conditional only on the explicit cited three-anchor density theorem.
No assumption of a triangulation, local-to-global PL extension, or edge-distinct assignment. -/
theorem triangulation_exists (ctz : CTZDensity) {R η : ℝ} (hR : 1<R) (hη : 0<η) :
    Nonempty (RationalTriangulation R η) := by
  let L : ℝ := (1+R)/2
  have hL1 : 1<L := by dsimp [L]; linarith
  have hLR : L<R := by dsimp [L]; linarith
  have hL : 0<L := by linarith
  let ε : ℝ := min (min ((L-1)/8) ((R-L)/8)) (min (L/96) (η/32))
  have hε : 0<ε := by
    dsimp [ε]
    positivity
  have h1 : ε≤(L-1)/8 := (min_le_left _ _).trans (min_le_left _ _)
  have h2 : ε≤(R-L)/8 := (min_le_left _ _).trans (min_le_right _ _)
  have h3 : ε≤L/96 := (min_le_right _ _).trans (min_le_left _ _)
  have h4 : ε≤η/32 := (min_le_right _ _).trans (min_le_right _ _)
  have hsmall : 12*(4/L*ε)<1 := by
    have H := mul_le_mul_of_nonneg_left h3 (show 0≤4/L from by positivity)
    have H' : (4/L)*(L/96)=1/24 := by field_simp [hL.ne']; ring
    rw [H'] at H
    linarith
  obtain ⟨A⟩ := assignment_exists ctz L hε
  let orig := base_arrangement L hL
  let image := assigned_arrangement A hL hε hsmall
  let F := perturbHomeo A hL hε hsmall
  refine ⟨{
    L:=L,sideLower:=hL1,sideUpper:=hLR,f:=A.f,rationalVertices:=A.rational,
    distinctVertices:=A.injective,noThreeCollinear:=A.noncollinear,rationalEdges:=A.ratEdges,
    edgeRange:=fun u v h=>assigned_edge_range A hL (by linarith) (by linarith) h,
    distinctEdges:=fun a b c d h1 h2 he=>assigned_distinct_unordered A h1 h2 he,
    original:=orig,perturbed:=image,equilateral:=fun u v h=>base_edge h L hL,
    baseDisjoint:=fun t s h=>arrangement_interior_disjoint (base_injective L hL) orig h,
    disjoint:=fun t s h=>arrangement_interior_disjoint A.injective image h,
    vertexMember:=assigned_vertex_member A hL hε hsmall,
    actualIncidence:=fun u v h=>geometric_edge_two A.f image (assigned_vertex_member A hL hε hsmall) h,
    F:=F,mapsVertices:=perturb_base A hL hε hsmall,
    mapsFaces:=fun t s h=>perturb_face A hL hε hsmall h,piecewiseAffine:=perturb_affine A hL hε hsmall,
    close:=fun x=>(perturb_close A hL hε hsmall x).trans_lt (by linarith),
    biLipschitz:=?_}⟩
  refine ⟨(1-12*(4/L*ε))/16,16*(1+12*(4/L*ε)),by linarith,by positivity,?_⟩
  intro x y
  exact ⟨perturb_lower A hL hε hsmall x y,perturb_upper A hL hε hsmall x y⟩

/-- Explicit quantification over rational bounds as asked in the original problem. -/
theorem every_rational_bound (ctz : CTZDensity) (R : ℚ) (hR : 1<R) (η : ℝ) (hη : 0<η) :
    Nonempty (RationalTriangulation (R:ℝ) η) :=
  triangulation_exists ctz (by exact_mod_cast hR) hη
theorem basic_question (ctz : CTZDensity) :
    ∃ R : ℚ,1<R ∧ Nonempty (RationalTriangulation (R:ℝ) 1) :=
  ⟨2,by norm_num,every_rational_bound ctz 2 (by norm_num) 1 (by norm_num)⟩

end
end Nandakumar
#print axioms Nandakumar.triangulation_exists
#print axioms Nandakumar.every_rational_bound
#print axioms Nandakumar.basic_question
