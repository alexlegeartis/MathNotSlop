import Blocks
open scoped BigOperators
open Set Function
namespace Kontorovich
noncomputable section

def maskPair {m : ℕ} (P : Coord m→Prop) (r : Fin m) (s : Pair) : Pair := by
  classical
  exact (if P (r,false) then s.1 else false, if P (r,true) then s.2 else false)

def maskWord {m : ℕ} (P : Coord m→Prop) (x : BlockWord m) : BlockWord m :=
  fun r=>maskPair P r (x r)

theorem mask_eq_iff {m : ℕ} (P : Coord m→Prop) (x y : BlockWord m) :
    maskWord P x=maskWord P y ↔ ∀i,P i→bit x i=bit y i := by
  classical
  constructor
  · intro h
    rintro ⟨r,b⟩ hb
    have H := congrFun h r
    cases b
    · have Hr := congrArg Prod.fst H
      simpa [maskWord,maskPair,bit,hb] using Hr
    · have Hr := congrArg Prod.snd H
      simpa [maskWord,maskPair,bit,hb] using Hr
  · intro h
    funext r
    apply Prod.ext
    · by_cases hr : P (r,false)
      · simpa [maskWord,maskPair,hr,bit] using h (r,false) hr
      · simp [maskWord,maskPair,hr]
    · by_cases hr : P (r,true)
      · simpa [maskWord,maskPair,hr,bit] using h (r,true) hr
      · simp [maskWord,maskPair,hr]

def preLocal {m : ℕ} (i : Coord m) (r : Fin m) : Pair→Pair :=
  maskPair (fun j=>num j≤num i) r

def tailLocal {m : ℕ} (j : Coord m) (r : Fin m) : Pair→Pair :=
  maskPair (fun i=>num j≤num i) r

def prefixMask {m : ℕ} (i : Coord m) (x : BlockWord m) : BlockWord m :=
  fun r=>preLocal i r (x r)

def suffixMask {m : ℕ} (j : Coord m) (x : BlockWord m) : BlockWord m :=
  fun r=>tailLocal j r (x r)

theorem prefix_eq_iff {m : ℕ} (i : Coord m) (x y : BlockWord m) :
    prefixMask i x=prefixMask i y↔∀k,num k≤num i→bit x k=bit y k :=
  mask_eq_iff _ _ _

theorem suffix_eq_iff {m : ℕ} (j : Coord m) (x y : BlockWord m) :
    suffixMask j x=suffixMask j y↔∀k,num j≤num k→bit x k=bit y k :=
  mask_eq_iff _ _ _

def nilPair : Pair := (false,false)
def firstOnly (s : Pair) : Pair := (s.1,false)
def secondOnly (s : Pair) : Pair := (false,s.2)

theorem pre_before {m : ℕ} (i : Coord m) (r : Fin m) (hr : r<i.1) :
    preLocal i r=id := by
  funext s
  have H := hr
  change r.val<i.1.val at H
  have h0 : num (r,false)≤num i := by obtain ⟨q,b⟩:=i; cases b <;> simp [num] at * <;> omega
  have h1 : num (r,true)≤num i := by obtain ⟨q,b⟩:=i; cases b <;> simp [num] at * <;> omega
  simp [preLocal,maskPair,h0,h1]

theorem pre_after {m : ℕ} (i : Coord m) (r : Fin m) (hr : i.1<r) :
    preLocal i r=fun _=>nilPair := by
  funext s
  have H := hr
  change i.1.val<r.val at H
  have h0 : ¬num (r,false)≤num i := by obtain ⟨q,b⟩:=i; cases b <;> simp [num] at * <;> omega
  have h1 : ¬num (r,true)≤num i := by obtain ⟨q,b⟩:=i; cases b <;> simp [num] at * <;> omega
  simp [preLocal,maskPair,h0,h1,nilPair]

theorem pre_first {m : ℕ} (r : Fin m) : preLocal (r,false) r=firstOnly := by
  funext s; simp [preLocal,maskPair,num,firstOnly]

theorem pre_second {m : ℕ} (r : Fin m) : preLocal (r,true) r=id := by
  funext s; simp [preLocal,maskPair,num]

theorem tail_before {m : ℕ} (j : Coord m) (r : Fin m) (hr : r<j.1) :
    tailLocal j r=fun _=>nilPair := by
  funext s
  have H := hr
  change r.val<j.1.val at H
  have h0 : ¬num j≤num (r,false) := by obtain ⟨q,b⟩:=j; cases b <;> simp [num] at * <;> omega
  have h1 : ¬num j≤num (r,true) := by obtain ⟨q,b⟩:=j; cases b <;> simp [num] at * <;> omega
  simp [tailLocal,maskPair,h0,h1,nilPair]

theorem tail_after {m : ℕ} (j : Coord m) (r : Fin m) (hr : j.1<r) :
    tailLocal j r=id := by
  funext s
  have H := hr
  change j.1.val<r.val at H
  have h0 : num j≤num (r,false) := by obtain ⟨q,b⟩:=j; cases b <;> simp [num] at * <;> omega
  have h1 : num j≤num (r,true) := by obtain ⟨q,b⟩:=j; cases b <;> simp [num] at * <;> omega
  simp [tailLocal,maskPair,h0,h1]

theorem tail_first {m : ℕ} (r : Fin m) : tailLocal (r,false) r=id := by
  funext s; simp [tailLocal,maskPair,num]

theorem tail_second {m : ℕ} (r : Fin m) : tailLocal (r,true) r=secondOnly := by
  funext s; simp [tailLocal,maskPair,num,secondOnly]

theorem num_order_cases {m : ℕ} {i j : Coord m} (h : num i<num j) :
    i.1<j.1 ∨ (∃r,i=(r,false)∧j=(r,true)) := by
  rcases i with ⟨r,b⟩; rcases j with ⟨s,c⟩
  have he : r.val<s.val∨r=s := by
    by_cases hlt : r.val<s.val
    · exact Or.inl hlt
    · apply Or.inr; apply Fin.ext
      cases b <;> cases c <;> simp [num] at h <;> omega
  rcases he with he|he
  · exact Or.inl he
  · subst s
    cases b <;> cases c <;> simp [num] at h
    exact Or.inr ⟨r,rfl,rfl⟩

theorem num_less_of_block_less {m : ℕ} {i j : Coord m} (h : i.1<j.1) : num i<num j := by
  rcases i with ⟨r,b⟩; rcases j with ⟨s,c⟩
  change r.val<s.val at h
  cases b <;> cases c <;> simp [num] <;> omega

/-- All assignments to the genuine observed prefixes have positive mass
because every binary word has positive mass. -/
theorem prefix_positive (m : ℕ) (i : Coord m) (h : BlockWord m) :
    0<pushWeight (mu m) (prefixMask i) (prefixMask i h) := push_pos_fiber (mu_full m) _ _

end
end Kontorovich
