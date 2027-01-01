import MeasureModel
open scoped BigOperators RealInnerProductSpace ENNReal
open MeasureTheory Set Finset
namespace MS
noncomputable section

/-- The four parallel edges coming from pairing each of the four factors of
    the first linear form with a distinct factor of the second. -/
def quadG : MultiGraph where
  vertices := range 2
  edges := range 4
  src := fun _=>0
  dst := fun _=>1
  mem_src e he := by decide
  mem_dst e he := by decide

def graphMon {n : ℕ} (G : MultiGraph) (z : ℕ→E n) : ℝ := ∏ e∈G.edges,inner ℝ (z (G.src e)) (z (G.dst e))
def angularMon {n : ℕ} (r : ℕ) (j : ℕ→ℕ) (z : ℕ→E n) (x : U n) : ℝ := ∏ i∈range r,(inner ℝ (z i) (x:E n))^(2*j i)

/-- Ordinary Wick-Isserlis pairing formula for the spherical moment of
    any ordered family of even powers of linear forms. R is the positive
    common Gaussian radial moment. Each matching has one edge per pair;
    every vertex has an even number of incidences, hence all cuts even.
    Edge labels are arbitrary; in the two fourth-powers case choose the
    canonical labels of one matching giving quadG. No comparison is here. -/
def WickData {n : ℕ} (σ : Measure (U n)) : Prop :=
    ∀ (r : ℕ) (j : ℕ→ℕ), (∀ i∈range r,0<j i) →
      ∃ (m : ℕ) (G : Fin m→MultiGraph) (R : ℝ), 0<R ∧
        (∀ k,(G k).vertices=range r ∧ (G k).EvenCut) ∧
        (∀ z : ℕ→E n,R*(∫ x,angularMon r j z x ∂σ)=∑ k,graphMon (G k) z) ∧
        (r=2 → j 0=2 → j 1=2 → ∃ k,G k=quadG)

def radialSet {n : ℕ} (ρ : U n→ℝ) : Set (E n) := {y|∃ (x : U n) (t : ℝ), 0≤t ∧ t≤ρ x ∧ y=t•(x:E n)}
structure AngularData (n : ℕ) where
  σ : Measure (U n)
  prob : IsProbabilityMeasure σ
  κ : ℝ
  κpos : 0<κ
  wick : WickData σ
  polar : ∀ ρ : U n→ℝ, Continuous ρ → (∀ x,0<ρ x) →
    volume.real (radialSet ρ)=κ*(∫ x,ρ x ^ n ∂σ)
/-- Existence of normalized spherical surface measure, classical polar-coordinate
    formula and Wick formula by Gaussian radial-angular separation. -/
def AngularInput : Prop := ∀ n : ℕ, 2≤n → Nonempty (AngularData n)

section FiniteIntegration
variable {S X : Type} [Fintype S] [MeasurableSpace X] (w : S→ℝ) (σ : Measure X)
def intFamily (l : List ℕ) (f : (ℕ→S)→X→ℝ) (a : ℕ→S) (x : X) := integrate w l (fun a=>f a x) a
lemma intFamily_cons (l : List ℕ) (v : ℕ) (f : (ℕ→S)→X→ℝ) (a : ℕ→S) :
    intFamily w (v::l) f a=intFamily w l (fun a x=>∑ s,w s*f (Function.update a v s) x) a := rfl
lemma intFamily_integrable (l : List ℕ) (f : (ℕ→S)→X→ℝ) (hf : ∀ a,Integrable (f a) σ) (a : ℕ→S) :
    Integrable (intFamily w l f a) σ := by
  induction l generalizing f with
  | nil => exact hf a
  | cons v l ih =>
    rw [intFamily_cons]
    apply ih
    intro a
    apply integrable_finsetSum; intro s hs
    exact (hf (Function.update a v s)).const_mul _
lemma intFamily_comm (l : List ℕ) (f : (ℕ→S)→X→ℝ) (hf : ∀ a,Integrable (f a) σ) (a : ℕ→S) :
    (∫ x,intFamily w l f a x ∂σ)=integrate w l (fun a=>∫ x,f a x ∂σ) a := by
  induction l generalizing f with
  | nil => rfl
  | cons v l ih =>
    rw [intFamily_cons,ih]
    · have h : (fun a=>∫ x,∑ s,w s*f (Function.update a v s) x ∂σ)=avg w v (fun a=>∫ x,f a x ∂σ) := by
        funext a
        rw [integral_finsetSum]
        · unfold avg; simp_rw [integral_const_mul]
        · intro s hs; exact (hf (Function.update a v s)).const_mul _
      rw [h]; rfl
    · intro a; exact integrable_finsetSum _ (fun s _=>(hf (Function.update a v s)).const_mul _)
end FiniteIntegration

section ProductSums
variable {S : Type} [Fintype S] (w : S→ℝ)
lemma int_sum {I : Type} (T : Finset I) (l : List ℕ) (f : I→Fun S ℕ) :
    integrate w l (fun a=>∑ i∈T,f i a)=fun a=>∑ i∈T,integrate w l (f i) a := by
  classical
  induction T using Finset.induction_on with
  | empty => simp only [sum_empty]; exact int_zero w l
  | insert i T hi ih =>
    simp only [sum_insert hi]
    have he : (fun a=>f i a+∑ j∈T,f j a)=f i+(fun a=>∑ j∈T,f j a) := rfl
    rw [he,int_add,ih]; rfl

def evalProd (l : List ℕ) (f : ℕ→S→ℝ) : Fun S ℕ := fun a=>(l.map fun v=>f v (a v)).prod
lemma evalProd_indep {l : List ℕ} (f : ℕ→S→ℝ) {v : ℕ} (hv : v∉l) : Indep v (evalProd l f) := by
  intro a s
  unfold evalProd
  congr 1
  apply List.map_congr_left
  intro x hx
  rw [Function.update_of_ne (show x≠v from fun h=>hv (h ▸ hx))]
lemma int_product (l : List ℕ) (hl : l.Nodup) (f : ℕ→S→ℝ) :
    integrate w l (evalProd l f)=fun _=>(l.map fun v=>∑ s,w s*f v s).prod := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    obtain ⟨hv,hl⟩ := List.nodup_cons.mp hl
    have he : evalProd (v::l) f=(fun a=>f v (a v))*evalProd l f := rfl
    have h : avg w v (fun a=>f v (a v)) = fun _=>∑ s,w s*f v s := by funext a; simp [avg]
    rw [integrate,he,avg_mul_indep w v _ _ (evalProd_indep f hv),h]
    change integrate w l (fun a=>(∑ s,w s*f v s)*evalProd l f a) = _
    rw [int_mul_const,ih hl]; rfl
lemma evalProd_toList (T : Finset ℕ) (f : ℕ→S→ℝ) (a : ℕ→S) :
    evalProd T.toList f a=∏ v∈T,f v (a v) := by
  unfold evalProd
  exact Finset.prod_map_toList T _
lemma int_finset_product (T : Finset ℕ) (f : ℕ→S→ℝ) (a : ℕ→S) :
    integrate w T.toList (fun a=>∏ v∈T,f v (a v)) a=∏ v∈T,∑ s,w s*f v s := by
  have he : (fun a=>∏ v∈T,f v (a v))=evalProd T.toList f := funext fun a=>(evalProd_toList T f a).symm
  rw [he,int_product w _ (nodup_toList _) f]
  exact Finset.prod_map_toList T _
end ProductSums

variable {n : ℕ} {S : Type} [Fintype S]
lemma angular_integrable (D : AngularData n) (r : ℕ) (j : ℕ→ℕ) (z : ℕ→E n) :
    Integrable (angularMon r j z) D.σ := by
  letI : IsProbabilityMeasure D.σ := D.prob
  apply Integrable.of_bound (C:=∏ i∈range r,‖z i‖^(2*j i))
  · apply Continuous.aestronglyMeasurable
    unfold angularMon
    exact continuous_finset_prod _ (fun i _=>(continuous_const.inner continuous_subtype_val).pow _)
  · apply ae_of_all; intro x
    unfold angularMon
    rw [Real.norm_eq_abs,Finset.abs_prod]
    apply Finset.prod_le_prod (fun _ _=>abs_nonneg _)
    intro i hi; rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (by simpa [unit_norm] using abs_real_inner_le_norm (z i) (x:E n)) _

def finitePower (w : S→ℝ) (u : S→E n) (j : ℕ) (x : E n) := ∑ s,w s*(inner ℝ x (u s))^(2*j)

theorem wick_weighted (D : AngularData n) {r : ℕ} {j : ℕ→ℕ} {m : ℕ} {G : Fin m→MultiGraph} {R : ℝ}
    (hV : ∀ k,(G k).vertices=range r) (hW : ∀ z : ℕ→E n,R*(∫ x,angularMon r j z x ∂D.σ)=∑ k,graphMon (G k) z)
    (w : S→ℝ) (u : S→E n) (a : ℕ→S) :
    R*(∫ x : U n,∏ i∈range r,finitePower w u (j i) (x:E n) ∂D.σ)=
      ∑ k,integrate w (G k).vertices.toList (fun a=>graphMon (G k) (u∘a)) a := by
  have hI : (fun x : U n =>∏ i∈range r,finitePower w u (j i) (x:E n)) =
      intFamily w (range r).toList (fun a x=>angularMon r j (u∘a) x) a := by
    funext x
    unfold intFamily angularMon
    change (∏ i∈range r,finitePower w u (j i) (x:E n))=integrate w (range r).toList (fun a=>∏ i∈range r,(inner ℝ (u (a i)) (x:E n))^(2*j i)) a
    rw [int_finset_product w (range r) (fun i s=>(inner ℝ (u s) (x:E n))^(2*j i)) a]
    simp [finitePower,real_inner_comm]
  rw [hI,intFamily_comm w D.σ _ _ (fun a=>angular_integrable D r j (u∘a)) a]
  have he := congrFun (int_mul_const w (range r).toList (fun a=>∫ x,angularMon r j (u∘a) x ∂D.σ) R) a
  rw [←he]
  simp_rw [hW]
  rw [int_sum w univ]
  simp_rw [hV]

end
end MS
