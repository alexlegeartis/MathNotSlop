module
public import Samples
@[expose] public section
open scoped BigOperators
open Finset Polynomial Set
namespace TetraGeom

/-- Two-dimensional open-cell case of the classical CAD projection and
lifting theorem: nonzero leading coefficients and resultants over the
interval guarantee a cylindrically arranged sign-invariant stack.
McCallum (1998), Thm 2; Brown (2001), Thm 2.1, §2 and §4.2.
Only this generic classical fact is used, not the finite degree-8 test. -/
def CADStack : Prop :=
  ∀ (n : ℕ) (f : Fin n→BP) (a b : ℝ), (∀ i,0<(f i).natDegree) →
    (∀ x∈Ioo a b,∀ i, (f i).leadingCoeff.eval x≠0 ∧
      (res (f i) (f i).derivative).eval x≠0) →
    (∀ x∈Ioo a b,∀ i j,i≠j → (res (f i) (f j)).eval x≠0) →
    ∀ x∈Ioo a b,∀ x'∈Ioo a b,∀ y : ℝ,∃ y' : ℝ,
      ∀ i,SameSign (evalXY (f i) x y) (evalXY (f i) x' y')

theorem specialize_degree {p : BP} (h : BidegTwo p) (x : ℝ) :
    (specialize p x).natDegree≤2 := natDegree_map_le.trans h.1

theorem evalXY_mul (p q : BP) (x y : ℝ) :
    evalXY (p*q) x y=evalXY p x y*evalXY q x y := by
  simp [evalXY,specialize,Polynomial.map_mul,Polynomial.eval_mul]
theorem evalXY_pow (p : BP) (n : ℕ) (x y : ℝ) :
    evalXY (p^n) x y=(evalXY p x y)^n := by
  simp [evalXY,specialize,Polynomial.map_pow,Polynomial.eval_pow]
theorem evalXY_prod {ι : Type*} (F : Finset ι) (p : ι→BP) (x y : ℝ) :
    evalXY (∏ i∈F,p i) x y=∏ i∈F,evalXY (p i) x y := by
  simp [evalXY,specialize,Polynomial.map_prod,Polynomial.eval_prod]
theorem evalXY_C (p : RP) (x y : ℝ) : evalXY (Polynomial.C p) x y=p.eval x := by
  simp [evalXY,specialize]

theorem eval_factorization {ι : Type} [Fintype ι] {p : ι→BP} (B : FactorBasis p)
    (j : ι) (x y : ℝ) : evalXY (p j) x y = (B.content j).eval x *
      ∏ i,(evalXY (B.factor i) x y)^(B.multiplicity j i) := by
  rw [B.factorization j,evalXY_mul,evalXY_C,evalXY_prod]
  simp_rw [evalXY_pow]

/-- Every sign pattern above an open event-free interval is represented
over *any* other point of that interval. Contents and multiplicities
are restored; zero contents are allowed. -/
theorem factor_stack (cad : CADStack) {ι : Type} [Fintype ι] {p : ι→BP}
    (B : FactorBasis p) {a b : ℝ}
    (ha : a∈events (projection B)) (hb : b∈events (projection B))
    (hc : consecutive (events (projection B)) a b) {x x' : ℝ}
    (hx : x∈Ioo a b) (hx' : x'∈Ioo a b) (y : ℝ) :
    ∃ y',∀ j,SameSign (evalXY (p j) x y) (evalXY (p j) x' y') := by
  have hn : ∀ (r : RP),r∈projection B → ∀ z∈Ioo a b,r.eval z≠0 :=
    fun r hr z hz=>no_event_root _ ha hb hc hr (projection_nonzero B hr) hz
  obtain ⟨y',hy'⟩ := cad B.size B.factor a b B.pos_degree
    (fun z hz i=>⟨hn _ (leading_mem B i) z hz,hn _ (squarefree_mem B i) z hz⟩)
    (fun z hz i j hij=>hn _ (coprime_mem B i j hij) z hz) x hx x' hx' y
  refine ⟨y',?_⟩
  intro j
  rw [eval_factorization B,eval_factorization B]
  apply sameSign_mul
  · by_cases h0 : B.content j=0
    · simp [h0,sameSign_refl]
    · exact sameSign_nozero isPreconnected_Ioo (B.content j).continuousOn
        (hn _ (content_mem B j h0)) hx hx'
  · exact sameSign_prod _ _ _ (fun i _=>sameSign_pow (hy' i) _)

noncomputable def side (b : Bool) : BP :=
  assemble (fun a l=>if a=0 then (if l=0 then -1 else if l=1 then chartSign b else 0) else 0)

theorem side_degree (b : Bool) : BidegTwo (side b) := assemble_bideg _
theorem side_eval (b : Bool) (x y : ℝ) : evalXY (side b) x y = chartSign b*y-1 := by
  rw [side,assemble_eval]
  simp [Fin.sum_univ_three]
  ring

noncomputable def augment {ι : Type} (p : ι→BP) : Sum ι Bool→BP :=
  Sum.elim p side
theorem augment_degree {ι : Type} {p : ι→BP} (hp : ∀ j,BidegTwo (p j)) :
    ∀ j,BidegTwo (augment p j)
  | .inl j => hp j
  | .inr b => side_degree b
theorem sides_iff (x y : ℝ) :
    (∀ b,evalXY (side b) x y≤0) ↔ y∈Icc (-1:ℝ) 1 := by
  simp_rw [side_eval]
  constructor
  · intro h
    have h1 := h false
    have h2 := h true
    norm_num [chartSign] at h1 h2
    exact ⟨by linarith,by linarith⟩
  · intro h b
    cases b <;> simp [chartSign] <;> linarith [h.1,h.2]

noncomputable def yPolys {ι : Type} [Fintype ι] (p : ι→BP) (x : ℝ) : Finset RP := by
  classical
  exact Finset.univ.image (fun i=>specialize (p i) x)

theorem yPolys_degree {ι : Type} [Fintype ι] {p : ι→BP}
    (hp : ∀ i,BidegTwo (p i)) (x : ℝ) {r : RP} (hr : r∈yPolys p x) :
    r.natDegree≤2 := by
  classical
  unfold yPolys at hr
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hr
  exact specialize_degree (hp i) x

noncomputable def xySamples {ι : Type} [Fintype ι] (p : ι→BP)
    (B : FactorBasis (augment p)) : Finset (ℝ×ℝ) := by
  classical
  exact (samples (events (projection B))).biUnion fun x=>
    (samples (events (yPolys p x))).image fun y=>(x,y)

theorem xySamples_mem {ι : Type} [Fintype ι] {p : ι→BP}
    (B : FactorBasis (augment p)) {x y : ℝ} :
    (x,y)∈xySamples p B ↔ x∈samples (events (projection B)) ∧ y∈samples (events (yPolys p x)) := by
  classical
  simp [xySamples,Finset.mem_biUnion,Finset.mem_image]

theorem sample_bivariate (cad : CADStack) {ι : Type} [Fintype ι] (p : ι→BP)
    (B : FactorBasis (augment p)) (x y : ℝ)
    (hx : x∈Icc (-1:ℝ) 1) (hy : y∈Icc (-1:ℝ) 1) :
    ∃ z∈xySamples p B,∀ i,SameSign (evalXY (p i) x y) (evalXY (p i) z.1 z.2) := by
  classical
  have hxrep : ∃ x' y', x'∈samples (events (projection B)) ∧
      y'∈Icc (-1:ℝ) 1 ∧ ∀ i,SameSign (evalXY (p i) x y) (evalXY (p i) x' y') := by
    by_cases h : x∈events (projection B)
    · exact ⟨x,y,event_sample _ h,hy,fun i=>sameSign_refl _⟩
    · obtain ⟨a,b,ha,hb,hx',hc⟩ := bracket (projection B) hx h
      let x' := (a+b)/2
      have hmid : x'∈Ioo a b := ⟨by dsimp [x']; linarith [hc.1],by dsimp [x']; linarith [hc.1]⟩
      obtain ⟨y',hsgn⟩ := factor_stack cad B ha hb hc hx' hmid y
      have hside : ∀ δ,evalXY (side δ) x' y'≤0 := fun δ=>
        (hsgn (.inr δ)).1.mp ((sides_iff x y).mpr hy δ)
      exact ⟨x',y',midpoint_sample _ ha hb hc,(sides_iff x' y').mp hside,
        fun i=>hsgn (.inl i)⟩
  obtain ⟨x',y',hx',hy',hs⟩ := hxrep
  obtain ⟨z,hz,hsgn⟩ := sample_univariate (yPolys p x') hy'
  refine ⟨(x',z),(xySamples_mem B).mpr ⟨hx',hz⟩,?_⟩
  intro i
  have hm : specialize (p i) x'∈yPolys p x' := by
    simp [yPolys,Finset.mem_image]
  exact sameSign_trans (hs i) (hsgn _ hm)

theorem finite_sign_test (cad : CADStack) {ι : Type} [Fintype ι] (p : ι→BP)
    (B : FactorBasis (augment p)) :
    (∃ x y, x∈Icc (-1:ℝ) 1 ∧ y∈Icc (-1:ℝ) 1 ∧ ∀ i,evalXY (p i) x y≤0) ↔
      ∃ z∈xySamples p B,∀ i,evalXY (p i) z.1 z.2≤0 := by
  constructor
  · rintro ⟨x,y,hx,hy,h⟩
    obtain ⟨z,hz,hsgn⟩ := sample_bivariate cad p B x y hx hy
    exact ⟨z,hz,fun i=>(hsgn i).1.mp (h i)⟩
  · rintro ⟨⟨x,y⟩,hz,h⟩
    obtain ⟨hx,hy⟩ := (xySamples_mem B).mp hz
    exact ⟨x,y,samples_bounds _ hx,samples_bounds _ hy,h⟩

#print axioms TetraGeom.factor_stack
#print axioms TetraGeom.sample_bivariate
#print axioms TetraGeom.finite_sign_test
end TetraGeom
