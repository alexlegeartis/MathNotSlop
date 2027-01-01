import Fibres
open Finset
namespace Trace
variable {n d s a b k c : ℕ}
abbrev Choice (n d s a b : ℕ) := (Layer n d × Layer s a) ⊕ (Layer n d × Layer s b)
abbrev Ground (n s : ℕ) := Fin n ⊕ Fin s
def decode : Choice n d s a b → Finset (Ground n s)
  | .inl u => u.1.valᶜ.disjSum u.2.val
  | .inr u => u.1.val.disjSum u.2.val
abbrev Available (n s k c d : ℕ) :=
  {u : Finset (Ground n s) // u.card=k ∧ (u.toLeft.card=c ∨ u.toLeft.card=d)}
lemma decode_available (hc : c+d=n) (hca : c+a=k) (hdb : d+b=k) (w : Choice n d s a b) :
    (decode w).card=k ∧ ((decode w).toLeft.card=c ∨ (decode w).toLeft.card=d) := by
  cases w with
  | inl v =>
    simp only [decode,card_disjSum,toLeft_disjSum,v.2.property,compl_card]
    have C : n-d=c := by omega
    rw [C]; exact ⟨hca,Or.inl rfl⟩
  | inr v =>
    simp only [decode,card_disjSum,toLeft_disjSum,v.1.property,v.2.property]
    exact ⟨hdb,Or.inr trivial⟩
lemma decode_inj (hdc : 2*d<n) : Function.Injective (decode (n:=n) (d:=d) (s:=s) (a:=a) (b:=b)) := by
  intro u v E
  cases u with
  | inl u =>
    cases v with
    | inl v =>
      apply congrArg Sum.inl
      have H := disjSum_inj.mp E
      exact Prod.ext (Subtype.ext (compl_inj_iff.mp H.1)) (Subtype.ext H.2)
    | inr v =>
      have H := disjSum_inj.mp E
      have C := congrArg Finset.card H.1
      rw [compl_card u.1,v.1.property] at C
      omega
  | inr u =>
    cases v with
    | inl v =>
      have H := disjSum_inj.mp E
      have C := congrArg Finset.card H.1
      rw [u.1.property,compl_card v.1] at C
      omega
    | inr v =>
      apply congrArg Sum.inr
      have H := disjSum_inj.mp E
      exact Prod.ext (Subtype.ext H.1) (Subtype.ext H.2)
lemma decode_surj (hc : c+d=n) (hca : c+a=k) (hdb : d+b=k) (w : Available n s k c d) :
    ∃ z : Choice n d s a b, decode z=w.val := by
  have H := card_toLeft_add_card_toRight (u:=w.val)
  rw [w.property.1] at H
  rcases w.property.2 with hl|hl
  · have hr : w.val.toRight.card=a := by omega
    have hu : w.val.toLeftᶜ.card=d := by rw [card_compl,Fintype.card_fin,hl]; omega
    refine ⟨Sum.inl (⟨w.val.toLeftᶜ,hu⟩,⟨w.val.toRight,hr⟩),?_⟩
    simp [decode,toLeft_disjSum_toRight]
  · have hr : w.val.toRight.card=b := by omega
    exact ⟨Sum.inr (⟨w.val.toLeft,hl⟩,⟨w.val.toRight,hr⟩),toLeft_disjSum_toRight⟩
noncomputable def choiceEquiv (hc : c+d=n) (hca : c+a=k) (hdb : d+b=k) (hdc : 2*d<n) :
    Choice n d s a b ≃ Available n s k c d :=
  Equiv.ofBijective (fun w => ⟨decode w,decode_available hc hca hdb w⟩)
    ⟨fun _ _ h => decode_inj hdc (congrArg Subtype.val h),
     fun w => by obtain ⟨z,hz⟩ := decode_surj hc hca hdb w; exact ⟨z,Subtype.ext hz⟩⟩
theorem disjoint_pair {x x' : Finset (Fin n)} {y y' : Finset (Fin s)} :
    Disjoint (x.disjSum y) (x'.disjSum y') ↔ Disjoint x x' ∧ Disjoint y y' := by
  simp only [Finset.disjoint_left]
  constructor
  · intro h; exact ⟨fun u h1 h2 => h (inl_mem_disjSum.mpr h1) (inl_mem_disjSum.mpr h2),
      fun u h1 h2 => h (inr_mem_disjSum.mpr h1) (inr_mem_disjSum.mpr h2)⟩
  · rintro ⟨hx,hy⟩ u hu hv
    cases u with
    | inl u => exact hx (inl_mem_disjSum.mp hu) (inl_mem_disjSum.mp hv)
    | inr u => exact hy (inr_mem_disjSum.mp hu) (inr_mem_disjSum.mp hv)
noncomputable def collect (F : Family n d s a b) : Finset (Choice n d s a b) := by
  classical
  exact univ.filter (fun w => match w with
    | Sum.inl p => p.2 ∈ F.1 p.1
    | Sum.inr p => p.2 ∈ F.2 p.1)
noncomputable def fibre (S : Finset (Choice n d s a b)) : Family n d s a b := by
  classical
  exact (fun U => univ.filter (fun u => Sum.inl (U,u) ∈ S),
   fun U => univ.filter (fun v => Sum.inr (U,v) ∈ S))
@[simp] lemma collect_inl (F : Family n d s a b) (U : Layer n d) (u : Layer s a) :
    Sum.inl (U,u) ∈ collect F ↔ u ∈ F.1 U := by simp [collect]
@[simp] lemma collect_inr (F : Family n d s a b) (U : Layer n d) (v : Layer s b) :
    Sum.inr (U,v) ∈ collect F ↔ v ∈ F.2 U := by simp [collect]
@[simp] lemma fibre_collect (F : Family n d s a b) : fibre (collect F)=F := by
  apply Prod.ext <;> funext U <;> ext x <;> simp [fibre]
@[simp] lemma collect_fibre (S : Finset (Choice n d s a b)) : collect (fibre S)=S := by
  ext w
  cases w with
  | inl w => rcases w with ⟨U,u⟩; simp [fibre]
  | inr w => rcases w with ⟨U,v⟩; simp [fibre]
lemma card_collect (F : Family n d s a b) : (collect F).card=size F := by
  classical
  have E : (collect F).card=∑ w : Choice n d s a b, if w∈collect F then 1 else 0 := by
     simp
  rw [E,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type,← sum_add_distrib]
  unfold size; apply sum_congr rfl
  intro U _
  simp only [collect_inl,collect_inr]
  simp [sum_boole]
def Intersecting (S : Finset (Choice n d s a b)) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ¬ Disjoint (decode u) (decode v)
lemma valid_iff (hdc : 2*d<n) (F : Family n d s a b) : Valid F ↔ Intersecting (collect F) := by
  constructor
  · intro h u hu v hv hd
    cases u with
    | inl u =>
      cases v with
      | inl v =>
        have H := disjoint_card (disjoint_pair.mp hd).1
        rw [compl_card u.1,compl_card v.1] at H; omega
      | inr v =>
        have E := compl_disjoint_iff.mp (disjoint_pair.mp hd).1
        exact h.1 u.1 u.2 (collect_inl _ _ _ |>.mp hu) v.2
          (by simpa [E] using collect_inr _ _ _ |>.mp hv) (disjoint_pair.mp hd).2
    | inr u =>
      cases v with
      | inl v =>
        have E := compl_disjoint_iff.mp ((disjoint_pair.mp hd).1.symm)
        exact h.1 v.1 v.2 (collect_inl _ _ _ |>.mp hv) u.2
          (by simpa [E] using collect_inr _ _ _ |>.mp hu) ((disjoint_pair.mp hd).2.symm)
      | inr v =>
        exact h.2 u.1 v.1 (disjoint_pair.mp hd).1 u.2 (collect_inr _ _ _ |>.mp hu) v.2
          (collect_inr _ _ _ |>.mp hv) (disjoint_pair.mp hd).2
  · intro h
    refine ⟨?_,?_⟩
    · intro U u hu v hv hd
      exact h (Sum.inl (U,u)) (collect_inl _ _ _ |>.mpr hu) (Sum.inr (U,v))
        (collect_inr _ _ _ |>.mpr hv) (disjoint_pair.mpr ⟨disjoint_compl_left,hd⟩)
    · intro U V hUV u hu v hv hd
      exact h (Sum.inr (U,u)) (collect_inr _ _ _ |>.mpr hu) (Sum.inr (V,v))
        (collect_inr _ _ _ |>.mpr hv) (disjoint_pair.mpr ⟨hUV,hd⟩)
lemma max_iff (hdc : 2*d<n) (F : Family n d s a b) :
    Maximal F ↔ Intersecting (collect F) ∧ ∀ T : Finset (Choice n d s a b), Intersecting T → T.card ≤ (collect F).card := by
  constructor
  · intro h; refine ⟨(valid_iff hdc F).mp h.1,fun T ht => ?_⟩
    have hV : Valid (fibre T) := (valid_iff hdc _).mpr (by simpa using ht)
    simpa [← card_collect] using h.2 _ hV
  · rintro ⟨h,hM⟩
    exact ⟨(valid_iff hdc F).mpr h,fun T ht => by simpa [card_collect] using hM _ ((valid_iff hdc T).mp ht)⟩
end Trace
