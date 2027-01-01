import Hull
namespace CubeFacet
open Filter Topology
noncomputable section

def Exposed {m : ℕ} (A : Fin m→V) (b : Fin m→ℝ) (F : Set V) : Prop :=
  ∃ a : V, ∃ r : ℝ, (∀ x∈Poly A b, Eval a x≤r) ∧ F={x | x∈Poly A b ∧ Eval a x=r}

def Cell {m : ℕ} (A : Fin m→V) (b : Fin m→ℝ) (s : Finset (Fin m)) : Set V :=
  {x | x∈Poly A b ∧ s⊆active A b x}

def Facet {m : ℕ} (A : Fin m→V) (b : Fin m→ℝ) (F : Set V) : Prop :=
  Exposed A b F ∧ F.Nonempty ∧ F≠Poly A b ∧
  ∀ G, Exposed A b G → F⊆G → G≠Poly A b → G=F

lemma exposed_subset {m : ℕ} {A : Fin m→V} {b : Fin m→ℝ} {F : Set V}
    (hF : Exposed A b F) : F⊆Poly A b := by
  obtain ⟨a,r,hr,rfl⟩ := hF
  exact fun _ hx => hx.1

lemma exposed_convex {m : ℕ} {A : Fin m→V} {b : Fin m→ℝ} {F : Set V}
    (hF : Exposed A b F) : Convex ℝ F := by
  obtain ⟨a,r,hr,rfl⟩ := hF
  intro x hx y hy s t hs ht hst
  refine ⟨poly_convex A b hx.1 hy.1 hs ht hst,?_⟩
  rw [eval_add,eval_smul,eval_smul,hx.2,hy.2,← add_mul,hst,one_mul]

lemma active_ray {m : ℕ} {A : Fin m→V} {b : Fin m→ℝ} {x d : V}
    (hx : x∈Poly A b)
    (hd : ∀ i, Eval (A i) x=b i → Eval (A i) d=0) :
    ∃ t : ℝ, 0<t ∧ x+t • d∈Poly A b := by
  have E (i : Fin m) (t : ℝ) :
      Eval (A i) (x+t • d)=Eval (A i) x+t*Eval (A i) d := by rw [eval_add,eval_smul]
  have H : ∀ᶠ t : ℝ in 𝓝 0, x+t • d∈Poly A b := by
    change ∀ᶠ t : ℝ in 𝓝 0, ∀ i, Eval (A i) (x+t • d)≤b i
    rw [Filter.eventually_all]
    intro i
    rcases lt_or_eq_of_le (hx i) with h|h
    · have P : Continuous (fun t : ℝ => Eval (A i) x+t*Eval (A i) d) :=
        continuous_const.add (continuous_id.mul continuous_const)
      filter_upwards [(P.continuousAt (x:=(0:ℝ))).eventually
        (gt_mem_nhds (by simpa using h : Eval (A i) x+(0:ℝ)*Eval (A i) d < b i))]
        with t ht
      rw [E]; exact ht.le
    · exact Eventually.of_forall fun t => by rw [E,h,hd i h,mul_zero,add_zero]
  obtain ⟨t,ht,ht'⟩ := ((H.filter_mono (nhdsWithin_le_nhds :
    𝓝[>] (0:ℝ) ≤ 𝓝 0)).and self_mem_nhdsWithin).exists
  exact ⟨t,ht',ht⟩

lemma exposed_cell {m : ℕ} {A : Fin m→V} {b : Fin m→ℝ} {F : Set V}
    (hF : Exposed A b F) (hne : F.Nonempty) :
    ∃ s : Finset (Fin m), F=Cell A b s := by
  classical
  let p : ℕ→Prop := fun n => ∃ x∈F, (active A b x).card=n
  have he : ∃ n, p n := by
    obtain ⟨x,hx⟩ := hne
    exact ⟨_,x,hx,rfl⟩
  obtain ⟨x,hx,hmin⟩ := Nat.find_spec he
  have hsub := exposed_subset hF
  have hconv := exposed_convex hF
  refine ⟨active A b x,Set.Subset.antisymm ?_ ?_⟩
  · intro y hy
    refine ⟨hsub hy,?_⟩
    let z := (1/2:ℝ) • (x+y)
    have hz : z∈F := by
      convert hconv hx hy (show 0≤(1/2:ℝ) by norm_num) (show 0≤(1/2:ℝ) by norm_num)
        (by norm_num : (1/2:ℝ)+1/2=1) using 1
      simp [z,smul_add]
    have hzx : active A b z⊆active A b x := by
      intro i hi
      exact mem_active.mpr (midpoint_active (hsub hx) (hsub hy) rfl (mem_active.mp hi)).1
    have hzy : active A b z⊆active A b y := by
      intro i hi
      exact mem_active.mpr (midpoint_active (hsub hx) (hsub hy) rfl (mem_active.mp hi)).2
    have hc : (active A b x).card≤(active A b z).card := by
      rw [hmin]
      exact Nat.find_min' he ⟨z,hz,rfl⟩
    have hzx' := Finset.eq_of_subset_of_card_le hzx hc
    exact hzx' ▸ hzy
  · intro y hy
    obtain ⟨a,r,hr,hEq⟩ := hF
    have hxa : Eval a x=r := (congrArg (fun s : Set V => x∈s) hEq ▸ hx).2
    have hya : Eval a y≤r := hr y hy.1
    have hd : ∀ i, Eval (A i) x=b i → Eval (A i) (x-y)=0 := by
      intro i hi
      rw [eval_sub,hi,mem_active.mp (hy.2 (mem_active.mpr hi)),sub_self]
    obtain ⟨t,ht,htP⟩ := active_ray (hsub hx) hd
    have h := hr (x+t • (x-y)) htP
    rw [eval_add,eval_smul,eval_sub,hxa] at h
    rw [hEq]
    exact ⟨hy.1,by nlinarith⟩

lemma face_exposed {m : ℕ} (A : Fin m→V) (b : Fin m→ℝ) (i : Fin m) :
    Exposed A b (FaceAt A b i) :=
  ⟨A i,b i,fun x hx=>hx i,rfl⟩

lemma cell_empty {m : ℕ} (A : Fin m→V) (b : Fin m→ℝ) : Cell A b ∅=Poly A b := by
  ext x; simp [Cell]

lemma cell_single {m : ℕ} (A : Fin m→V) (b : Fin m→ℝ) (i : Fin m) :
    Cell A b {i}=FaceAt A b i := by
  ext x; simp [Cell,FaceAt]

lemma witness_mem {m : ℕ} {A : Fin m→V} {b : Fin m→ℝ} (hW : FacetWitness A b) (i : Fin m) :
    ∃ x∈FaceAt A b i, active A b x={i} := by
  obtain ⟨x,hx,hs⟩ := hW i
  have hP : x∈Poly A b := by
    intro j
    by_cases h : j=i
    · subst j; exact hx.le
    · exact (hs j h).le
  refine ⟨x,⟨hP,hx⟩,?_⟩
  ext j
  simp only [mem_active,Finset.mem_singleton]
  constructor
  · intro h
    by_contra hn
    exact (hs j hn).ne h
  · rintro rfl; exact hx

lemma face_proper {m : ℕ} {A : Fin m→V} {b : Fin m→ℝ} (hI : StrictInterior A b) (i : Fin m) :
    FaceAt A b i≠Poly A b := by
  obtain ⟨x,hx⟩ := hI
  intro he
  have hP : x∈Poly A b := fun j => (hx j).le
  have hF : x∈FaceAt A b i := he.symm ▸ hP
  exact (hx i).ne hF.2

lemma face_is_facet {m : ℕ} {A : Fin m→V} {b : Fin m→ℝ}
    (hI : StrictInterior A b) (hW : FacetWitness A b) (i : Fin m) :
    Facet A b (FaceAt A b i) := by
  obtain ⟨x,hx,hs⟩ := witness_mem hW i
  refine ⟨face_exposed A b i,⟨x,hx⟩,face_proper hI i,?_⟩
  intro G hG hsub hpr
  obtain ⟨s,rfl⟩ := exposed_cell hG ⟨x,hsub hx⟩
  have hne : s.Nonempty := by
    by_contra! h
    have he : s=∅ := h
    exact hpr (he ▸ cell_empty A b)
  obtain ⟨j,hj⟩ := hne
  have hxs := (hsub hx).2
  have hji : j=i := Finset.mem_singleton.mp (hs ▸ hxs hj)
  have he : s={i} := by
    apply Finset.eq_of_subset_of_card_le
    · simpa [hs] using hxs
    · subst j; simpa using Finset.card_pos.mpr ⟨i,hj⟩
  rw [he,cell_single]

lemma facets_exact {m : ℕ} {A : Fin m→V} {b : Fin m→ℝ}
    (hI : StrictInterior A b) (hW : FacetWitness A b) (F : Set V) :
    Facet A b F ↔ ∃ i, F=FaceAt A b i := by
  constructor
  · rintro ⟨hF,hne,hpr,hmax⟩
    obtain ⟨s,rfl⟩ := exposed_cell hF hne
    have hne' : s.Nonempty := by
      by_contra! h
      have he : s=∅ := h
      exact hpr (he ▸ cell_empty A b)
    obtain ⟨i,hi⟩ := hne'
    have hsub : Cell A b s⊆FaceAt A b i := fun x hx => ⟨hx.1,mem_active.mp (hx.2 hi)⟩
    exact ⟨i,(hmax _ (face_exposed A b i) hsub (face_proper hI i)).symm⟩
  · rintro ⟨i,rfl⟩
    exact face_is_facet hI hW i

lemma faces_injective {m : ℕ} {A : Fin m→V} {b : Fin m→ℝ}
    (hW : FacetWitness A b) : Function.Injective (FaceAt A b) := by
  intro i j he
  obtain ⟨x,hx,hs⟩ := witness_mem hW i
  have hxj : x∈FaceAt A b j := he ▸ hx
  exact (Finset.mem_singleton.mp (hs ▸ mem_active.mpr hxj.2)).symm

end
end CubeFacet
