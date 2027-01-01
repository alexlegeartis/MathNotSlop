import Standard
namespace CubeFacet
noncomputable section

def RelExposed (F G : Set V) : Prop :=
  ∃ (a : V) (r : ℝ), (∀ x∈F,Eval a x≤r) ∧ G={x | x∈F ∧ Eval a x=r}

lemma eval_first_add (a b x : V) : Eval (a+b) x=Eval a x+Eval b x := by
  rw [eval_symm,eval_add,eval_symm x a,eval_symm x b]
lemma eval_first_smul (t : ℝ) (a x : V) : Eval (t • a) x=t*Eval a x := by
  rw [eval_symm,eval_smul,eval_symm x a]

lemma relative_face_lift {m : ℕ} {A : Fin m→V} {b : Fin m→ℝ} {F G : Set V}
    (hb : Bounded A b) (hF : Exposed A b F) (hG : RelExposed F G) :
    Exposed A b G := by
  classical
  have hFP := exposed_subset hF
  have hFC := exposed_convex hF
  obtain ⟨a,r,hr,hEq⟩ := hF
  obtain ⟨c,s,hs,hG⟩ := hG
  let S := (vertices_finite A b).toFinset
  let w : V→ℝ := fun v=>if Eval a v<r then |Eval c v-s|/(r-Eval a v) else 0
  have hw (v : V) : 0≤w v := by
    dsimp [w]; split_ifs with h
    · exact div_nonneg (abs_nonneg _) (by linarith)
    · exact le_rfl
  let K := 1+∑ v∈S,w v
  have hK : 0<K := by dsimp [K]; linarith [Finset.sum_nonneg (s:=S) (fun v _=>hw v)]
  let d := K • a+c
  let t := K*r+s
  have hform (v : V) : Eval d v=K*Eval a v+Eval c v := by
    dsimp [d]; rw [eval_first_add,eval_first_smul]
  have hstrict {v : V} (hv : Vertex A b v) (hn : v∉F) : Eval d v<t := by
    have ha := hr v hv.1
    have ha' : Eval a v<r := lt_of_le_of_ne ha (fun h=>hn (by rw [hEq]; exact ⟨hv.1,h⟩))
    have hvS : v∈S := (Set.Finite.mem_toFinset _).mpr hv
    have hbound : |Eval c v-s|/(r-Eval a v) ≤ ∑ u∈S,w u := by
      have hh := Finset.single_le_sum (fun u (_ : u∈S)=>hw u) hvS
      simpa [w,ha'] using hh
    have hratio : |Eval c v-s|/(r-Eval a v)<K := by dsimp [K]; linarith
    have he := (div_lt_iff₀ (sub_pos.mpr ha')).mp hratio
    rw [hform]
    dsimp [t]
    nlinarith [le_abs_self (Eval c v-s)]
  have hvertex (v : V) (hv : Vertex A b v) : Eval d v≤t := by
    by_cases h : v∈F
    · have he : Eval a v=r := (congrArg (fun S : Set V=>v∈S) hEq ▸ h).2
      have hh := hs v h
      rw [hform,he]; dsimp [t]; linarith
    · exact (hstrict hv h).le
  have hP (x : V) (hx : x∈Poly A b) : Eval d x≤t := by
    have hconv : Convex ℝ {v : V | Eval d v≤t} := by
      intro u hu v hv α β hα hβ hab
      change Eval d u≤t at hu
      change Eval d v≤t at hv
      change Eval d (α • u+β • v)≤t
      rw [eval_add,eval_smul,eval_smul]
      calc α*Eval d u+β*Eval d v ≤ α*t+β*t :=
        add_le_add (mul_le_mul_of_nonneg_left hu hα) (mul_le_mul_of_nonneg_left hv hβ)
      _=t := by rw [← add_mul,hab,one_mul]
    rw [poly_eq_hull_vertices hb] at hx
    exact (convexHull_min (fun v hv=>hvertex v hv) hconv) hx
  let H : Set V := {v | v∈Poly A b ∧ Eval d v=t}
  have hH : Exposed A b H := ⟨d,t,hP,rfl⟩
  have hGc : Convex ℝ G := by
    rw [hG]
    intro u hu v hv α β hα hβ hsum
    refine ⟨hFC hu.1 hv.1 hα hβ hsum,?_⟩
    rw [eval_add,eval_smul,eval_smul,hu.2,hv.2,← add_mul,hsum,one_mul]
  have hGH : G⊆H := by
    intro x hx
    have hxF : x∈F ∧ Eval c x=s := by rw [hG] at hx; exact hx
    have hxa : Eval a x=r := (congrArg (fun S : Set V=>x∈S) hEq ▸ hxF.1).2
    exact ⟨hFP hxF.1,by rw [hform,hxa,hxF.2]⟩
  have hHG : H⊆G := by
    rw [exposed_hull hb hH]
    apply convexHull_min _ hGc
    intro x hx
    have hxe : Eval d x=t := hx.2.2
    have hxF : x∈F := by
      by_contra hn
      exact (hstrict hx.1 hn).ne hxe
    have hxa : Eval a x=r := (congrArg (fun S : Set V=>x∈S) hEq ▸ hxF).2
    rw [hform,hxa] at hxe
    rw [hG]
    exact ⟨hxF,by dsimp [t] at hxe; linarith⟩
  exact (Set.Subset.antisymm hGH hHG).symm ▸ hH

def RelFaces (F G : Set V) : Prop := G=∅ ∨ RelExposed F G

lemma relative_interval_iff (G : Set V) :
    RelFaces (FaceAt A₀ b₀ 0) G ↔ FFace G := by
  constructor
  · intro h
    rcases h with rfl|h
    · exact ⟨Or.inl rfl,Set.empty_subset _⟩
    · refine ⟨Or.inr (relative_face_lift P_bounded (face_exposed _ _ _) h),?_⟩
      obtain ⟨a,r,hr,rfl⟩ := h
      exact fun _ hx=>hx.1
  · intro h
    rcases h.1 with h'|h'
    · exact Or.inl h'
    · right
      obtain ⟨a,r,hr,hEq⟩ := h'
      refine ⟨a,r,fun x hx=>hr x hx.1,?_⟩
      ext x
      constructor
      · intro hx
        have hxe : x∈Poly A₀ b₀ ∧ Eval a x=r := by rw [hEq] at hx; exact hx
        exact ⟨h.2 hx,hxe.2⟩
      · rintro ⟨hx,hxe⟩
        rw [hEq]
        exact ⟨hx.1,hxe⟩

def relative_cube_lattice :
    {G : Set V // RelFaces (FaceAt A₀ b₀ 0) G} ≃o {G : Set V3 // StdFaces G} :=
  (show {G : Set V // RelFaces (FaceAt A₀ b₀ 0) G} ≃o {G : Set V // FFace G} from
    {toFun:=fun G=>⟨G.val,(relative_interval_iff _).mp G.property⟩
     invFun:=fun G=>⟨G.val,(relative_interval_iff _).mpr G.property⟩
     left_inv:=fun _=>rfl
     right_inv:=fun _=>rfl
     map_rel_iff':=Iff.rfl}).trans actual_cube_lattice

end
end CubeFacet
