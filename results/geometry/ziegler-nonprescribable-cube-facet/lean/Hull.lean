import Obstruction
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Combination
namespace CubeFacet
noncomputable section

lemma vertex_eq_of_active_subset {m : ℕ} {A : Fin m→V} {b : Fin m→ℝ} {x y : V}
    (hx : Vertex A b x) (h : active A b x⊆active A b y) : x=y := by
  have E := vertex_dir hx (y-x) (fun i hi => by
    rw [eval_sub,hi,mem_active.mp (h (mem_active.mpr hi)),sub_self])
  exact (sub_eq_zero.mp E).symm

lemma vertices_finite {m : ℕ} (A : Fin m→V) (b : Fin m→ℝ) :
    {x : V | Vertex A b x}.Finite := by
  classical
  let f : {x : V // Vertex A b x}→Finset (Fin m) := fun x => active A b x.val
  have hinj : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    apply vertex_eq_of_active_subset x.property
    intro i hi
    change i∈f x at hi
    rwa [he] at hi
  apply Set.finite_def.mpr
  refine ⟨@Fintype.ofFinite _ ?_⟩
  exact Finite.of_injective f hinj

lemma positive_slope {m : ℕ} {A : Fin m→V} {b : Fin m→ℝ} (hb : Bounded A b)
    {x d : V} (hx : x∈Poly A b) (hd : d≠0) : ∃ i, 0<Eval (A i) d := by
  by_contra! h
  obtain ⟨M,hM,hB⟩ := hb
  have hray (t : ℝ) (ht : 0≤t) : x+t • d∈Poly A b := by
    intro i
    rw [eval_add,eval_smul]
    have he := mul_nonpos_of_nonneg_of_nonpos ht (h i)
    linarith [hx i]
  obtain ⟨j,hj⟩ : ∃ j, d j≠0 := by
    by_contra! h
    exact hd (funext h)
  obtain ⟨hl,hu⟩ := abs_le.mp (hB x hx j)
  rcases lt_or_gt_of_ne hj with hn|hp
  · let t := (M+x j+1)/(-d j)
    have ht : 0<t := div_pos (by linarith) (by linarith)
    have hq := (abs_le.mp (hB (x+t • d) (hray t ht.le) j)).1
    have he : t*(-d j)=M+x j+1 := div_mul_cancel₀ _ (by linarith)
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hq
    linarith
  · let t := (M-x j+1)/(d j)
    have ht : 0<t := div_pos (by linarith) hp
    have hq := (abs_le.mp (hB (x+t • d) (hray t ht.le) j)).2
    have he : t*d j=M-x j+1 := div_mul_cancel₀ _ hj
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hq
    linarith

lemma endpoint {m : ℕ} {A : Fin m→V} {b : Fin m→ℝ} (hb : Bounded A b)
    {x d : V} (hx : x∈Poly A b) (hd : d≠0)
    (H : ∀ i, Eval (A i) x=b i → Eval (A i) d=0) :
    ∃ t : ℝ, 0<t ∧ x+t • d∈Poly A b ∧ (active A b x).card<(active A b (x+t • d)).card := by
  classical
  let S : Finset (Fin m) := Finset.univ.filter fun i => 0<Eval (A i) d
  let rat : Fin m→ℝ := fun i => (b i-Eval (A i) x)/Eval (A i) d
  obtain ⟨i,hi⟩ := positive_slope hb hx hd
  have hS : S.Nonempty := ⟨i,by simp [S,hi]⟩
  obtain ⟨k,hk,hmin⟩ := S.exists_min_image rat hS
  have hkpos : 0<Eval (A k) d := (Finset.mem_filter.mp hk).2
  have hslack : Eval (A k) x<b k :=
    lt_of_le_of_ne (hx k) (fun he => hkpos.ne' (H k he))
  let t := rat k
  have ht : 0<t := div_pos (sub_pos.mpr hslack) hkpos
  have hg (j : Fin m) : Eval (A j) (x+t • d)=Eval (A j) x+t*Eval (A j) d := by
    rw [eval_add,eval_smul]
  have hnew : x+t • d∈Poly A b := by
    intro j
    rw [hg]
    by_cases hj : 0 < Eval (A j) d
    · have hle : t≤rat j := hmin j (by simp [S,hj])
      have hh := (le_div_iff₀ hj).mp hle
      change t*Eval (A j) d≤b j-Eval (A j) x at hh
      linarith
    · have hh := mul_nonpos_of_nonneg_of_nonpos ht.le (le_of_not_gt hj)
      linarith [hx j]
  have hsub : active A b x⊆active A b (x+t • d) := by
    intro j hj
    have he := mem_active.mp hj
    apply mem_active.mpr
    rw [hg,he,H j he,mul_zero,add_zero]
  have hnew_k : k∈active A b (x+t • d) := by
    apply mem_active.mpr
    rw [hg]
    change Eval (A k) x+(b k-Eval (A k) x)/Eval (A k) d*Eval (A k) d=b k
    rw [div_mul_cancel₀ _ hkpos.ne']
    ring
  have hold_k : k∉active A b x := fun h => hslack.ne (mem_active.mp h)
  have hlt : (active A b x).card<(active A b (x+t • d)).card :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨hsub,fun he => hold_k (he ▸ hnew_k)⟩)
  exact ⟨t,ht,hnew,hlt⟩

lemma active_card_le_m {m : ℕ} (A : Fin m→V) (b : Fin m→ℝ) (x : V) :
    (active A b x).card≤m := by
  simpa using Finset.card_le_card (Finset.subset_univ (active A b x))

lemma poly_subset_hull_vertices {m : ℕ} {A : Fin m→V} {b : Fin m→ℝ} (hb : Bounded A b) :
    Poly A b ⊆ convexHull ℝ {x : V | Vertex A b x} := by
  classical
  have H (n : ℕ) : ∀ x∈Poly A b, m-(active A b x).card=n →
      x∈convexHull ℝ {x : V | Vertex A b x} := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro x hx hn
      by_cases hvx : Vertex A b x
      · exact subset_convexHull ℝ _ hvx
      have hh : ¬∀ u v : V, u∈Poly A b → v∈Poly A b →
          x=(1/2:ℝ) • (u+v) → u=v := fun h => hvx ⟨hx,h⟩
      push Not at hh
      obtain ⟨u,v,hu,hv,hm,hne⟩ := hh
      let d := u-x
      have hd : d≠0 := by
        intro he
        have hux : u=x := sub_eq_zero.mp he
        have hvx : v=x := by
          funext j
          have H := congrFun hm j
          rw [hux] at H
          simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul] at H
          linarith
        exact hne (hux.trans hvx.symm)
      have hdact (i : Fin m) (he : Eval (A i) x=b i) : Eval (A i) d=0 := by
        dsimp [d]
        rw [eval_sub,(midpoint_active hu hv hm he).1,he,sub_self]
      obtain ⟨s,hs,hsP,hsC⟩ := endpoint hb hx hd hdact
      have hdn : -d≠0 := neg_ne_zero.mpr hd
      have hdnact (i : Fin m) (he : Eval (A i) x=b i) : Eval (A i) (-d)=0 := by
        rw [← neg_one_smul ℝ d,eval_smul,hdact i he,mul_zero]
      obtain ⟨t,ht,htP,htC⟩ := endpoint hb hx hdn hdnact
      have hcs := active_card_le_m A b (x+s • d)
      have hct := active_card_le_m A b (x+t • (-d))
      have hslt : m-(active A b (x+s • d)).card<n := by omega
      have htlt : m-(active A b (x+t • (-d))).card<n := by omega
      have hsH := ih _ hslt (x+s • d) hsP rfl
      have htH := ih _ htlt (x+t • (-d)) htP rfl
      let r := t/(s+t)
      have hr : 0≤r := (div_pos ht (by linarith)).le
      have hr' : 0≤1-r := sub_nonneg.mpr ((div_le_one (by linarith : 0<s+t)).2 (by linarith))
      have hm' : r • (x+s • d)+(1-r) • (x+t • (-d))=x := by
        funext j
        simp only [Pi.add_apply,Pi.smul_apply,Pi.neg_apply,smul_eq_mul]
        dsimp [r]
        field_simp [show s+t≠0 by linarith]
        ring
      rw [← hm']
      exact convex_convexHull ℝ _ hsH htH hr hr' (by ring)
  intro x hx
  exact H _ x hx rfl

theorem poly_eq_hull_vertices {m : ℕ} {A : Fin m→V} {b : Fin m→ℝ} (hb : Bounded A b) :
    Poly A b = convexHull ℝ {x : V | Vertex A b x} :=
  le_antisymm (poly_subset_hull_vertices hb) (convexHull_min (fun _ hx => hx.1) (poly_convex A b))

end
end CubeFacet
