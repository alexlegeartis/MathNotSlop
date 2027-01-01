import Faces
namespace CubeFacet
open Filter Topology
noncomputable section

def evalLin (a : V) : V→ₗ[ℝ]ℝ :=
  {toFun:=Eval a, map_add':=eval_add a, map_smul':=fun r x=>eval_smul a x r}

@[simp] lemma evalLin_apply (a x : V) : evalLin a x=Eval a x := rfl
lemma eval_symm (a x : V) : Eval a x=Eval x a := by
  unfold Eval; apply Finset.sum_congr rfl; intro j _; ring

lemma eval_sum {ι : Type*} (S : Finset ι) (f : ι→V) (a : V) :
    Eval a (∑ i∈S,f i)=∑ i∈S,Eval a (f i) := by
  simpa only [evalLin_apply] using map_sum (evalLin a) f S

lemma cell_exposed {m : ℕ} (A : Fin m→V) (b : Fin m→ℝ) (s : Finset (Fin m)) :
    Exposed A b (Cell A b s) := by
  let a := ∑ i∈s,A i
  let r := ∑ i∈s,b i
  have he (x : V) : Eval a x=∑ i∈s,Eval (A i) x := by
    dsimp [a]
    rw [eval_symm,eval_sum]
    apply Finset.sum_congr rfl
    intro i hi
    exact eval_symm _ _
  refine ⟨a,r,fun x hx=>?_,?_⟩
  · rw [he]
    exact Finset.sum_le_sum (fun i _ => hx i)
  · ext x
    constructor
    · intro hx
      refine ⟨hx.1,?_⟩
      rw [he]
      exact Finset.sum_congr rfl (fun i hi=>mem_active.mp (hx.2 hi))
    · rintro ⟨hx,hh⟩
      refine ⟨hx,?_⟩
      have hzero : (∑ i∈s,(b i-Eval (A i) x))=0 := by
        rw [Finset.sum_sub_distrib,← he,hh,sub_self]
      have h' := (Finset.sum_eq_zero_iff_of_nonneg (fun i _=>sub_nonneg.mpr (hx i))).mp hzero
      intro i hi
      exact mem_active.mpr (sub_eq_zero.mp (h' i hi)).symm

lemma exposed_hull {m : ℕ} {A : Fin m→V} {b : Fin m→ℝ} {F : Set V}
    (hb : Bounded A b) (hF : Exposed A b F) :
    F=convexHull ℝ {x : V | Vertex A b x ∧ x∈F} := by
  classical
  have hsub := exposed_subset hF
  have hconv := exposed_convex hF
  apply Set.Subset.antisymm
  · intro x hx
    have hP := hsub hx
    rw [poly_eq_hull_vertices hb] at hP
    obtain ⟨ι,_,w,z,hw,hws,hz,hxz⟩ :=
      mem_convexHull_iff_exists_fintype.mp hP
    obtain ⟨a,r,hr,he⟩ := hF
    have Hx : Eval a x=r := (he ▸ hx).2
    have hEval : ∑ i,w i*Eval a (z i)=r := by
      rw [← Hx,← hxz,eval_sum]
      exact Finset.sum_congr rfl (fun i hi => (eval_smul a _ _).symm)
    have hgap : ∑ i,w i*(r-Eval a (z i))=0 := by
      simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hws,one_mul,hEval,sub_self]
    have hnon (i : ι) : 0≤w i*(r-Eval a (z i)) :=
      mul_nonneg (hw i) (sub_nonneg.mpr (hr _ (hz i).1))
    have htight (i : ι) (hi : w i≠0) : z i∈F := by
      have hg := (Finset.sum_eq_zero_iff_of_nonneg (fun j _=>hnon j)).mp hgap i (Finset.mem_univ _)
      have hr' := (mul_eq_zero.mp hg).resolve_left hi
      rw [he]
      exact ⟨(hz i).1,(sub_eq_zero.mp hr').symm⟩
    obtain ⟨j,hj⟩ : ∃ j,w j≠0 := by
      by_contra! h
      simp [h] at hws
    let z' : ι→V := fun i=>if w i=0 then z j else z i
    apply mem_convexHull_of_exists_fintype w z' hw hws
    · intro i
      by_cases hi : w i=0
      · rw [show z' i=z j by simp [z',hi]]
        exact ⟨hz j,htight j hj⟩
      · rw [show z' i=z i by simp [z',hi]]
        exact ⟨hz i,htight i hi⟩
    · rw [← hxz]
      apply Finset.sum_congr rfl
      intro i hi
      by_cases H : w i=0 <;> simp [z',H]
  · exact convexHull_min (fun x hx=>hx.2) hconv

lemma face_eq_of_vertices {m : ℕ} {A : Fin m→V} {b : Fin m→ℝ}
    (hb : Bounded A b) {F G : Set V} (hF : Exposed A b F) (hG : Exposed A b G)
    (H : ∀ x, Vertex A b x → (x∈F ↔ x∈G)) : F=G := by
  rw [exposed_hull hb hF,exposed_hull hb hG]
  congr 1
  ext x
  constructor
  · rintro ⟨hv,hx⟩; exact ⟨hv,(H x hv).mp hx⟩
  · rintro ⟨hv,hx⟩; exact ⟨hv,(H x hv).mpr hx⟩

lemma exposed_le_iff {m : ℕ} {A : Fin m→V} {b : Fin m→ℝ}
    (hb : Bounded A b) {F G : Set V} (hF : Exposed A b F) (hG : Exposed A b G) :
    F⊆G ↔ ∀ x, Vertex A b x → x∈F → x∈G := by
  constructor
  · exact fun h x hv hx=>h hx
  · intro h
    rw [exposed_hull hb hF]
    exact convexHull_min (fun x hx=>h x hx.1 hx.2) (exposed_convex hG)

-- Exact finite convex hull, nonempty Euclidean interior, and genuine facets.
lemma eval_cont (a : V) : Continuous (Eval a) := by
  unfold Eval
  apply continuous_finsetSum
  intro j hj
  exact continuous_const.mul (continuous_apply j)

lemma full_interior {m : ℕ} {A : Fin m→V} {b : Fin m→ℝ}
    (hI : StrictInterior A b) : (interior (Poly A b)).Nonempty := by
  obtain ⟨x,hx⟩ := hI
  refine ⟨x,mem_interior_iff_mem_nhds.mpr ?_⟩
  change ∀ᶠ y in 𝓝 x, ∀ i,Eval (A i) y ≤ b i
  rw [Filter.eventually_all]
  intro i
  exact ((eval_cont (A i)).continuousAt.eventually (gt_mem_nhds (hx i))).mono (fun y hy=>hy.le)

lemma poly_closed {m : ℕ} (A : Fin m→V) (b : Fin m→ℝ) : IsClosed (Poly A b) := by
  have he : Poly A b=⋂ i, {x : V | Eval (A i) x≤b i} := by ext x; simp [Poly]
  rw [he]
  exact isClosed_iInter fun i=>isClosed_le (eval_cont _) continuous_const

lemma actual_simple {m : ℕ} {A : Fin m→V} {b : Fin m→ℝ}
    (hI : StrictInterior A b) (hW : FacetWitness A b) (hS : Simple A b) {x : V}
    (hx : Vertex A b x) :
    ∃ e : Fin 4 ≃ {F : Set V // Facet A b F ∧ x∈F}, True := by
  classical
  let e : {i : Fin m // i∈active A b x} ≃ {F : Set V // Facet A b F ∧ x∈F} :=
    Equiv.ofBijective (fun i=>⟨FaceAt A b i.val,face_is_facet hI hW _,⟨hx.1,mem_active.mp i.property⟩⟩)
      ⟨fun i j he=>Subtype.ext (faces_injective hW (congrArg Subtype.val he)),fun F=>by
        obtain ⟨i,hi⟩ := (facets_exact hI hW F.val).mp F.property.1
        have hmem : x∈FaceAt A b i := hi ▸ F.property.2
        exact ⟨⟨i,mem_active.mpr hmem.2⟩,Subtype.ext hi.symm⟩⟩
  have hcard : Fintype.card {i : Fin m // i∈active A b x}=4 := by
    rw [Fintype.card_coe]
    exact hS x hx
  exact ⟨(Fintype.equivFinOfCardEq hcard).symm.trans e,trivial⟩

end
end CubeFacet
