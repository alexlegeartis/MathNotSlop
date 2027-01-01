import Global
namespace ZB
open Finset
noncomputable section

abbrev Shape (D : ℕ) := {T : Finset (Fin (D+1)) // (0 : Fin (D+1)) ∈ T ∧ Fin.last D ∈ T}
abbrev NZSet (n : ℕ) := {S : Finset (Fin n) // S.Nonempty}
abbrev ShapeChoice (n : ℕ) := Σ D : Fin n, Σ l : Fin (n-D.val), Shape D.val
noncomputable instance (D : ℕ) : Fintype (Shape D) := Fintype.ofFinite _
noncomputable instance (n : ℕ) : Fintype (NZSet n) := Fintype.ofFinite _

variable {n : ℕ}
def shiftEmb (D : Fin n) (l : Fin (n-D.val)) : Fin (D.val+1) ↪ Fin n where
  toFun t := ⟨l.val+t.val,by have hD := D.isLt; have hl := l.isLt; have ht := t.isLt; omega⟩
  inj' := by intro x y he; apply Fin.ext; have H := congrArg Fin.val he; change l.val+x.val=l.val+y.val at H; omega
@[simp] lemma shiftEmb_val (D : Fin n) (l : Fin (n-D.val)) (t : Fin (D.val+1)) : (shiftEmb D l t).val=l.val+t.val := rfl

def place (D : Fin n) (l : Fin (n-D.val)) (T : Shape D.val) : NZSet n :=
  ⟨T.val.map (shiftEmb D l),⟨shiftEmb D l 0,mem_map.mpr ⟨0,T.property.1,rfl⟩⟩⟩
lemma place_min (D : Fin n) (l : Fin (n-D.val)) (T : Shape D.val) :
    (place D l T).val.min' (place D l T).property=shiftEmb D l 0 := by
  apply (Finset.min'_eq_iff _ _ _).mpr
  refine ⟨mem_map.mpr ⟨0,T.property.1,rfl⟩,?_⟩
  intro x hx
  obtain ⟨t,ht,rfl⟩ := mem_map.mp hx
  change (shiftEmb D l 0).val≤(shiftEmb D l t).val
  simp
lemma place_max (D : Fin n) (l : Fin (n-D.val)) (T : Shape D.val) :
    (place D l T).val.max' (place D l T).property=shiftEmb D l (Fin.last D.val) := by
  apply (Finset.max'_eq_iff _ _ _).mpr
  refine ⟨mem_map.mpr ⟨_,T.property.2,rfl⟩,?_⟩
  intro x hx
  obtain ⟨t,ht,rfl⟩ := mem_map.mp hx
  change (shiftEmb D l t).val≤(shiftEmb D l (Fin.last D.val)).val
  simp only [shiftEmb_val,Fin.val_last]
  omega
lemma place_leftLen (D : Fin n) (l : Fin (n-D.val)) (T : Shape D.val) : leftLen (place D l T).val (place D l T).property=l.val := by
  change ((place D l T).val.min' (place D l T).property).val=l.val
  rw [place_min]; simp
lemma place_high (D : Fin n) (l : Fin (n-D.val)) (T : Shape D.val) : label (place D l T).val (hi (place D l T).val (place D l T).property)=l.val+D.val := by
  change ((place D l T).val.max' (place D l T).property).val=l.val+D.val
  rw [place_max]; simp
lemma place_rightLen (D : Fin n) (l : Fin (n-D.val)) (T : Shape D.val) : rightLen (place D l T).val (place D l T).property=n-1-D.val-l.val := by
  unfold rightLen; rw [place_high]; omega
@[simp] lemma place_card (D : Fin n) (l : Fin (n-D.val)) (T : Shape D.val) : (place D l T).val.card=T.val.card := by simp [place]

def placeChoice (n : ℕ) (p : ShapeChoice n) : NZSet n := place p.1 p.2.1 p.2.2

lemma placeChoice_inj (n : ℕ) : Function.Injective (placeChoice n) := by
  rintro ⟨D,l,T⟩ ⟨D',l',T'⟩ he
  change place D l T = place D' l' T' at he
  have h1 := congrArg (fun S : NZSet n => leftLen S.val S.property) he
  have h2 := congrArg (fun S : NZSet n => label S.val (hi S.val S.property)) he
  simp only [place_leftLen,place_high] at h1 h2
  have hd : D=D' := Fin.ext (by omega)
  subst D'
  have hl : l=l' := Fin.ext h1
  subst l'
  have ht : T=T' := by
    apply Subtype.ext
    have H := congrArg Subtype.val he
    exact Finset.map_injective (shiftEmb D l) H
  subst T'; rfl

lemma placeChoice_surj (n : ℕ) : Function.Surjective (placeChoice n) := by
  intro S
  let a := leftLen S.val S.property
  let b := label S.val (hi S.val S.property)
  have hab : a≤b := lo_hi S.val S.property
  have hb : b<n := hi_lt_n S.val S.property
  let D : Fin n := ⟨b-a,by omega⟩
  let l : Fin (n-D.val) := ⟨a,by change a<n-(b-a); omega⟩
  let T : Finset (Fin (D.val+1)) := univ.filter (fun t => shiftEmb D l t∈S.val)
  have ha0 : (0:Fin (D.val+1))∈T := by
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    have he : shiftEmb D l 0=(lo S.val S.property).val := by apply Fin.ext; change a+0=a; simp
    rw [he]; exact (lo S.val S.property).property
  have hlast : Fin.last D.val ∈ T := by
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    have he : shiftEmb D l (Fin.last D.val)=(hi S.val S.property).val := by apply Fin.ext; change a+(b-a)=b; omega
    rw [he]; exact (hi S.val S.property).property
  let TT : Shape D.val := ⟨T,ha0,hlast⟩
  refine ⟨⟨D,l,TT⟩,Subtype.ext ?_⟩
  change T.map (shiftEmb D l)=S.val
  ext x
  constructor
  · intro hx
    obtain ⟨t,ht,rfl⟩ := mem_map.mp hx
    exact (mem_filter.mp ht).2
  · intro hx
    have hx1 : a≤x.val := lo_le S.val S.property ⟨x,hx⟩
    have hx2 : x.val≤b := le_hi S.val S.property ⟨x,hx⟩
    let t : Fin (D.val+1) := ⟨x.val-a,by change x.val-a<b-a+1; omega⟩
    have he : shiftEmb D l t=x := by apply Fin.ext; change a+(x.val-a)=x.val; omega
    exact mem_map.mpr ⟨t,mem_filter.mpr ⟨mem_univ _,he ▸ hx⟩,he⟩

def placeEquiv (n : ℕ) : ShapeChoice n ≃ NZSet n := Equiv.ofBijective (placeChoice n) ⟨placeChoice_inj n,placeChoice_surj n⟩

-- Every finite set is either empty or a single nonempty-set choice.
def nzEquiv (n : ℕ) : Option (NZSet n) ≃ Finset (Fin n) := Equiv.ofBijective
  (fun p => match p with | none => ∅ | some S => S.val) (by
    constructor
    · intro a b h
      cases a with
      | none => cases b with
        | none => rfl
        | some T => exact (T.property.ne_empty h.symm).elim
      | some S => cases b with
        | none => exact (S.property.ne_empty h).elim
        | some T => exact congrArg some (Subtype.ext h)
    · intro S
      by_cases h : S.Nonempty
      · exact ⟨some ⟨S,h⟩,rfl⟩
      · exact ⟨none,(Finset.not_nonempty_iff_eq_empty.mp h).symm⟩)

end
end ZB
