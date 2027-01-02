import PolyBasics
noncomputable section
open Set
namespace BL
variable {m : ℕ} (hm : 2≤m)
lemma alongAff (j : Cap (Fin m)) : Aff (fun p => along j p.1) := by
  intro p q a b hab; exact along_affine j p.1 q.1 a b hab
lemma levelAff (j : Cap (Fin m)) : Aff (fun p => level j p.1) := by
  intro p q a b hab; exact level_affine j p.1 q.1 a b hab
lemma heightAff : Aff (fun p=>p.2) := by intro p q a b hab; simp [smul_eq_mul]
lemma formAff (j : Cap (Fin m)) (f : LocalF) (t : ℝ) : Aff (form j f t) := by
  intro p q a b hab
  have A := alongAff j p q a b hab
  have B := levelAff j p q a b hab
  change along j (a • p.1+b • q.1)=_ at A
  change level j (a • p.1+b • q.1)=_ at B
  have hb : b=1-a := by linarith
  cases f <;> simp only [form,scaled,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,A,B] <;> subst b <;> ring
lemma expose_cap (t : ℝ) (ht : 0<t) (outside : ∀j f w, w∉Set.range (inCap hm j) → form j f t (pos hm t w)<0)
    (j : Cap (Fin m)) (f : LocalF) : Exposed (pos hm t) (faceVerts hm j f) :=
  ⟨form j f t,formAff j f t,global_support hm t ht outside j f⟩
def lid (s : Bool) : Set (Vertex (Fin m)) := Set.range (fun j : Cap (Fin m) => Vertex.old j s)
lemma lid_exposed (s : Bool) (t : ℝ) : Exposed (pos hm t) (lid (m:=m) s) := by
  refine ⟨fun p=>sign s*p.2-1,?_ ,?_⟩
  · intro p q a b hab
    have hb : b=1-a := by linarith
    subst b; simp [smul_eq_mul]; ring
  · intro v; cases v with
    | old j r => cases s <;> cases r <;> norm_num [pos,lid,sign]
    | a j i =>
      have hy := abs_lt.mp (ring_inside_y i).1
      cases s <;> simp [pos,patch,lid,sign] <;> constructor <;> linarith
    | b j i =>
      have hy := abs_lt.mp (ring_inside_y i).2
      cases s <;> simp [pos,patch,lid,sign] <;> constructor <;> linarith
lemma inCap_inj (j : Cap (Fin m)) : Function.Injective (inCap hm j) := by
  intro u v h
  cases u <;> cases v <;> simp [inCap] at h ⊢
  all_goals try exact h
  all_goals rename_i i k
  all_goals fin_cases i <;> fin_cases k <;> simp [outer,cycle_ne hm j,Ne.symm (cycle_ne hm j)] at h ⊢
lemma faceVerts_inter (j : Cap (Fin m)) (f g : LocalF) :
    faceVerts hm j f∩faceVerts hm j g = inCap hm j '' ((localFace f∩localFace g : Finset LocalV):Set LocalV) := by
  simp [faceVerts,Finset.coe_inter, Set.image_inter (inCap_inj hm j)]
lemma loc_single (u : LocalV) : ∃ f g h : LocalF, (localFace f∩localFace g)∩localFace h = {u} := by
  cases u
  case v i => refine ⟨.va i,.va (i-1),.va i,?_⟩; fin_cases i <;> decide
  case a i => refine ⟨.va i,.ab i,.va i,?_⟩; fin_cases i <;> decide
  case b i => refine ⟨.ab i,.ab (i-1),.top,?_⟩; fin_cases i <;> decide
lemma global_singletons (t : ℝ) (ht : 0<t) (outside : ∀j f w, w∉Set.range (inCap hm j) → form j f t (pos hm t w)<0) :
    ∀ w, Exposed (pos hm t) ({w}:Set (Vertex (Fin m))) := by
  intro w
  have hw : ∃ j u, inCap hm j u=w := by
    cases w with
    | old j s =>
      cases s
      · exact ⟨j,.v 3,by simp [inCap,outer,Matrix.cons_val_three]⟩
      · exact ⟨j,.v 0,rfl⟩
    | a j i => exact ⟨j,.a i,rfl⟩
    | b j i => exact ⟨j,.b i,rfl⟩
  obtain ⟨j,u,rfl⟩ := hw; obtain ⟨f,g,h,H⟩ := loc_single u
  have e := exposed_inter (exposed_inter (expose_cap hm t ht outside j f) (expose_cap hm t ht outside j g))
    (expose_cap hm t ht outside j h)
  have he : (faceVerts hm j f∩faceVerts hm j g)∩faceVerts hm j h={inCap hm j u} := by
    rw [faceVerts_inter hm j f g]; unfold faceVerts
    rw [←Set.image_inter (inCap_inj hm j)]; rw [←Finset.coe_inter,H,Finset.coe_singleton,Set.image_singleton]
  rwa [he] at e
/-- First three displayed cyclic corners of every cap facet. -/
def three : LocalF→LocalV×LocalV×LocalV
  | .va i => (.v i,.v (i+1),.a i)
  | .av i => (.a i,.a (i+1),.v (i+1))
  | .ab i => (.a i,.a (i+1),.b (i+1))
  | .top => (.b 0,.b 1,.b 2)
lemma three_mem (f : LocalF) : (three f).1∈localFace f ∧ (three f).2.1∈localFace f ∧ (three f).2.2∈localFace f := by
  cases f
  case va i => fin_cases i <;> decide
  case av i => fin_cases i <;> decide
  case ab i => fin_cases i <;> decide
  case top => decide
lemma three_nc (f : LocalF) :
    let x := loca (three f).1; let y := loca (three f).2.1; let z := loca (three f).2.2
    det2 (y.1-x.1) (y.2.1-x.2.1) (z.1-x.1) (z.2.1-x.2.1)≠0 := by
  cases f
  all_goals try (rename_i i; fin_cases i)
  all_goals norm_num [three,loca,corner,aring,bring,det2,Fin.add_def,Fin.sub_def,Matrix.cons_val_two,Matrix.cons_val_three]
lemma cap_nc (j : Cap (Fin m)) (f : LocalF) (t : ℝ) : NC (pos hm t) (faceVerts hm j f) := by
  have H := three_mem f
  refine ⟨inCap hm j (three f).1,⟨_,H.1,rfl⟩,inCap hm j (three f).2.1,⟨_,H.2.1,rfl⟩,
    inCap hm j (three f).2.2,⟨_,H.2.2,rfl⟩,fun p=>along j p.1,fun p=>p.2,alongAff j,heightAff,?_⟩
  simp only [patch_local hm]
  simp only [patch_along hm]
  exact three_nc f
lemma cap_proper (j : Cap (Fin m)) (f : LocalF) : faceVerts hm j f≠univ := by
  intro h
  have H : Vertex.a (opp j) 0 ∈ faceVerts hm j f := h.symm ▸ Set.mem_univ _
  rcases H with ⟨w,_,hw⟩
  cases w with
  | v i => fin_cases i <;> simp [inCap,outer] at hw
  | b i => simp [inCap] at hw
  | a i =>
    have he : j=opp j := (Vertex.a.inj hw).1
    have H := congrArg Prod.snd he
    cases j.2 <;> simp [opp] at H

lemma cap_facet (t : ℝ) (ht : 0<t) (outside : ∀j f w, w∉Set.range (inCap hm j) → form j f t (pos hm t w)<0)
    (j : Cap (Fin m)) (f : LocalF) : EFacet (pos hm t) (faceVerts hm j f) :=
  ⟨cap_proper hm j f,expose_cap hm t ht outside j f,cap_nc hm j f t⟩
end BL
