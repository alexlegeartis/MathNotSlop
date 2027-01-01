import Base
namespace ZB
open Finset
noncomputable section
variable {ι : Type*} {m : ℕ}

def after (a : Fin m) : Fin (m-(a.val+1)) ↪ Fin m where
  toFun k := ⟨a.val+1+k.val,by omega⟩
  inj' := by intro k l h; apply Fin.ext; have he := congrArg Fin.val h; change a.val+1+k.val=a.val+1+l.val at he; omega
@[simp] lemma after_val (a : Fin m) (k : Fin (m-(a.val+1))) : (after a k).val=a.val+1+k.val := rfl

def cutTail (f : Fin m→Option ι) (a : Fin m) : Fin (m-(a.val+1))→Option ι := fun k => f (after a k)
def joinTail (a : Fin m) (j : ι) (f : Fin (m-(a.val+1))→Option ι) : Fin m→Option ι := fun k =>
  if h : k.val<a.val then none else if h' : k=a then some j else f ⟨k.val-(a.val+1),by
    have he : k.val≠a.val := fun he => h' (Fin.ext he)
    omega⟩

@[simp] lemma join_before (a k : Fin m) (j : ι) (f : Fin (m-(a.val+1))→Option ι) (h:k.val<a.val) : joinTail a j f k=none := by simp [joinTail,h]
@[simp] lemma join_at (a : Fin m) (j : ι) (f : Fin (m-(a.val+1))→Option ι) : joinTail a j f a=some j := by simp [joinTail]
@[simp] lemma join_after (a : Fin m) (j : ι) (f : Fin (m-(a.val+1))→Option ι) (k : Fin (m-(a.val+1))) : joinTail a j f (after a k)=f k := by
  have h : ¬ (after a k).val<a.val := by simp; omega
  have hn : after a k≠a := by intro hh; have he := congrArg Fin.val hh; simp at he; omega
  simp only [joinTail,dif_neg h,dif_neg hn]
  congr 1
  apply Fin.ext
  simp

lemma after_cover (a k : Fin m) (h : a.val<k.val) : ∃ t, after a t=k := by
  refine ⟨⟨k.val-(a.val+1),by omega⟩,Fin.ext ?_⟩
  simp; omega

lemma join_cases {a : Fin m} {j : ι} {f : Fin (m-(a.val+1))→Option ι} {k : Fin m} {w : ι}
    (h : joinTail a j f k=some w) : (k=a ∧ w=j) ∨ ∃ t, after a t=k ∧ f t=some w := by
  by_cases hk : k=a
  · subst k
    rw [join_at,Option.some.injEq] at h
    exact Or.inl ⟨rfl,h.symm⟩
  · have hl : ¬ k.val<a.val := by intro hl; rw [join_before _ _ _ _ hl] at h; contradiction
    have hne : a.val≠k.val := fun he => hk (Fin.ext he.symm)
    obtain ⟨t,ht⟩ := after_cover a k (by omega)
    rw [← ht,join_after] at h
    exact Or.inr ⟨t,ht,h⟩

lemma cut_good {z : ι→ℕ} {i j : ι} {f : Fin m→Option ι} (hf : TailGood z i f)
    {a : Fin m} (ha : f a=some j) : TailGood z j (cutTail f a) := by
  constructor
  · intro k w hw
    have h := hf.2 a (after a k) j w ha hw
    simp only [Nat.dist,after_val] at h ⊢
    omega
  · intro k l w t hw ht
    have h := hf.2 (after a k) (after a l) w t hw ht
    simpa [after_val,Nat.dist_add_add_left] using h

lemma join_good {z : ι→ℕ} {i j : ι} {a : Fin m} (ha : Nat.dist (z i) (z j)≤a.val+1)
    {f : Fin (m-(a.val+1))→Option ι} (hf : TailGood z j f) : TailGood z i (joinTail a j f) := by
  constructor
  · intro k w hw
    rcases join_cases hw with ⟨rfl,rfl⟩|⟨t,ht,htw⟩
    · exact ha
    · have h1 := Nat.dist.triangle_inequality (z i) (z j) (z w)
      have h2 := hf.1 t w htw
      have he := congrArg Fin.val ht
      simp at he
      omega
  · intro k l w t hw ht
    rcases join_cases hw with ⟨rfl,rfl⟩|⟨u,hu,hu'⟩ <;> rcases join_cases ht with ⟨rfl,rfl⟩|⟨v,hv,hv'⟩
    · simp
    · subst l
      have h1 := hf.1 v t hv'
      simp only [after_val,Nat.dist] at h1 ⊢
      omega
    · subst k
      have h1 := hf.1 u w hu'
      unfold Nat.dist at h1 ⊢
      simp only [after_val]
      omega
    · subst k; subst l
      simpa [after_val,Nat.dist_add_add_left] using hf.2 u v w t hu' hv'

lemma none_good (z : ι→ℕ) (i : ι) (m : ℕ) : TailGood z i (fun _ : Fin m => none) := by
  constructor <;> intros <;> contradiction

abbrev FirstChoice (z : ι→ℕ) (i : ι) (m : ℕ) :=
  Unit ⊕ (Σ a : Fin m, Σ j : {j : ι // Nat.dist (z i) (z j)≤a.val+1}, Tail z j.1 (m-(a.val+1)))

def firstJoin (z : ι→ℕ) (i : ι) (m : ℕ) : FirstChoice z i m → Tail z i m
  | .inl _ => ⟨fun _ => none,none_good z i m⟩
  | .inr ⟨a,j,t⟩ => ⟨joinTail a j.1 t.val,join_good j.property t.property⟩

lemma firstJoin_inj (z : ι→ℕ) (i : ι) (m : ℕ) : Function.Injective (firstJoin z i m) := by
  intro x y he
  rcases x with u|⟨a,j,t⟩ <;> rcases y with v|⟨b,k,s⟩
  · cases u; cases v; rfl
  · have h := congrFun (congrArg Subtype.val he) b
    change none=joinTail b k.val s.val b at h
    rw [join_at] at h; contradiction
  · have h := congrFun (congrArg Subtype.val he) a
    change joinTail a j.val t.val a=none at h
    rw [join_at] at h; contradiction
  · have hf : joinTail a j.val t.val=joinTail b k.val s.val := congrArg Subtype.val he
    have hab : a=b := by
      apply Fin.ext
      by_contra hn
      rcases lt_or_gt_of_ne hn with hl|hl
      · have hh := congrFun hf a
        rw [join_at,join_before _ _ _ _ hl] at hh
        contradiction
      · have hh := congrFun hf b
        rw [join_before _ _ _ _ hl,join_at] at hh
        contradiction
    subst b
    have hjk : j=k := by
      apply Subtype.ext
      have hh := congrFun hf a
      rw [join_at,join_at,Option.some.injEq] at hh
      exact hh
    subst k
    have hts : t=s := by
      apply Subtype.ext
      funext l
      have hh := congrFun hf (after a l)
      rwa [join_after,join_after] at hh
    subst s; rfl

lemma firstJoin_surj (z : ι→ℕ) (i : ι) (m : ℕ) : Function.Surjective (firstJoin z i m) := by
  intro f
  let S : Finset (Fin m) := univ.filter (fun k => (f.val k).isSome)
  by_cases hS : S.Nonempty
  · let a := S.min' hS
    have haMem : a∈S := S.min'_mem hS
    have ha' : (f.val a).isSome := (mem_filter.mp haMem).2
    obtain ⟨j,hj⟩ := Option.isSome_iff_exists.mp ha'
    have hj' : f.val a=some j := hj
    let J : {j:ι // Nat.dist (z i) (z j)≤a.val+1} := ⟨j,f.property.1 a j hj'⟩
    refine ⟨.inr ⟨a,J,⟨cutTail f.val a,cut_good f.property hj'⟩⟩,Subtype.ext ?_⟩
    funext k
    change joinTail a j (cutTail f.val a) k=f.val k
    by_cases hk : k=a
    · subst k; rw [join_at,hj']
    · by_cases hl : k.val<a.val
      · rw [join_before _ _ _ _ hl]
        cases hh : f.val k with
        | none => rfl
        | some t =>
          have hmem : k∈S := by simp [S,hh]
          have hle : a.val≤k.val := S.min'_le k hmem
          omega
      · have hne : a.val≠k.val := fun h => hk (Fin.ext h.symm)
        obtain ⟨t,ht⟩ := after_cover a k (by omega)
        rw [← ht,join_after]
        rfl
  · refine ⟨.inl (),Subtype.ext ?_⟩
    funext k
    change none=f.val k
    cases hk : f.val k with
    | none => rfl
    | some j =>
      have hmem : k∈S := by simp [S,hk]
      exact (hS ⟨k,hmem⟩).elim

def firstEquiv (z : ι→ℕ) (i : ι) (m : ℕ) : FirstChoice z i m ≃ Tail z i m :=
  Equiv.ofBijective (firstJoin z i m) ⟨firstJoin_inj z i m,firstJoin_surj z i m⟩

lemma occupied_empty : occupied (fun _ : Fin m => (none : Option ι))=0 := by simp [occupied]
lemma occupied_join (a : Fin m) (j : ι) (f : Fin (m-(a.val+1))→Option ι) :
    occupied (joinTail a j f)=1+occupied f := by
  let S : Finset (Fin (m-(a.val+1))) := univ.filter (fun k => (f k).isSome)
  have he : univ.filter (fun k => (joinTail a j f k).isSome) = insert a (S.map (after a)) := by
    ext k
    simp only [mem_filter,mem_univ,true_and,mem_insert,mem_map]
    constructor
    · intro h
      obtain ⟨w,hw⟩ := Option.isSome_iff_exists.mp h
      rcases join_cases hw with ⟨ha,_⟩|⟨t,ht,ht'⟩
      · exact Or.inl ha
      · exact Or.inr ⟨t,by simp [S,ht'],ht⟩
    · rintro (rfl|⟨t,ht,rfl⟩)
      · simp
      · rw [join_after]
        exact (mem_filter.mp ht).2
  have hn : a ∉ S.map (after a) := by
    rintro h
    obtain ⟨t,ht,he'⟩ := mem_map.mp h
    have H := congrArg Fin.val he'; simp at H; omega
  unfold occupied
  rw [he,card_insert_of_notMem hn,card_map]
  change S.card+1=1+S.card
  omega

end
end ZB
