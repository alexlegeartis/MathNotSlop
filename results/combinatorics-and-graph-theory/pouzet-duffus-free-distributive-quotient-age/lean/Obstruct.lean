import Cycle
import Blocks
import Number
open Finset
namespace Pouzet
variable {n : ℕ} {E : Type*} [DecidableEq E] {f : Finset E → FD n}
variable (h : AgeMap f)
include h

noncomputable def numColor (num : Fin n → ℕ) (x y : E) : ℕ :=
  if hn : x=y then 0 else num (col h x y hn)

theorem num_distinct (num : Fin n → ℕ) {x y : E} (hn : x≠y) :
    numColor h num x y = num (col h x y hn) := dif_neg hn

theorem num_zero (num : Fin n → ℕ) (x : E) : numColor h num x x = 0 := dif_pos rfl

theorem num_sym (num : Fin n → ℕ) (x y : E) : numColor h num x y = numColor h num y x := by
  by_cases hn : x=y
  · subst y; rfl
  · rw [num_distinct h num hn,num_distinct h num (Ne.symm hn),col_sym h hn]

theorem num_positive (num : Fin n → ℕ) (hp : ∀ i, 0<num i) (x y : E) (hn : x≠y) :
    0<numColor h num x y := by rw [num_distinct h num hn]; exact hp _

theorem num_bound (num : Fin n → ℕ) (hp : ∀i, num i≤n) (x y : E) :
    numColor h num x y ≤ n := by
  by_cases hn : x=y
  · subst y; rw [num_zero]; omega
  · rw [num_distinct h num hn]; exact hp _

theorem num_triple (num : Fin n → ℕ) (ord : ∀i j, beats (f:=f) i j → num j < num i)
    {x y z : E} (hxy : x≠y) (hxz : x≠z) (hyz : y≠z) :
    (numColor h num x y = numColor h num x z ∧ numColor h num y z < numColor h num x y) ∨
    (numColor h num x y = numColor h num y z ∧ numColor h num x z < numColor h num x y) ∨
    (numColor h num x z = numColor h num y z ∧ numColor h num x y < numColor h num x z) := by
  rw [num_distinct h num hxy,num_distinct h num hxz,num_distinct h num hyz]
  obtain ⟨i,j,hij,he⟩ := triangle_flat h hxy hxz hyz
  rcases beats_trich h i j hij with hb|hb
  · have H := beats_pattern h hxy hxz hyz hb he
    have H' := ord i j hb
    rcases H with ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩ <;> simp [a,b,c,H']
  · have he' : f {x,y,z} = flat {j,i} := by rw [he,pair_comm]
    have H := beats_pattern h hxy hxz hyz hb he'
    have H' := ord j i hb
    rcases H with ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩ <;> simp [a,b,c,H']

theorem num_tri (num : Fin n → ℕ) (ord : ∀i j, beats (f:=f) i j → num j < num i) (x y z : E) :
    numColor h num x z ≤ max (numColor h num x y) (numColor h num y z) := by
  by_cases hxy : x=y
  · subst y; exact le_max_right _ _
  by_cases hxz : x=z
  · subst z; rw [num_zero]; omega
  by_cases hyz : y=z
  · subst z; exact le_max_left _ _
  rcases num_triple h num ord hxy hxz hyz with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩ <;> omega

theorem num_noMono (num : Fin n → ℕ) (ord : ∀i j, beats (f:=f) i j → num j < num i)
    (x y z : E) (hp : 0<numColor h num x y)
    (h1 : numColor h num x y=numColor h num y z)
    (h2 : numColor h num x y=numColor h num x z) : False := by
  have neq (a b : E) (hp : 0<numColor h num a b) : a≠b := by
    rintro rfl; rw [num_zero] at hp; omega
  have hxy := neq x y hp
  have hxz := neq x z (by omega)
  have hyz := neq y z (by omega)
  rcases num_triple h num ord hxy hxz hyz with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩ <;> omega

omit h in
theorem triple_cross (T : Finset E) (x y u v : E)
    (hT : T ⊆ {x,y,u,v}) (hc : T.card=3) :
    ∃ a∈T, ∃ b∈T, a∈({x,y}:Finset E) ∧ b∈({u,v}:Finset E) := by
  have hleft : ∃ a∈T, a∈({x,y}:Finset E) := by
    by_contra hn
    have H : T⊆({u,v}:Finset E) := by
      intro a ha
      have hh := hT ha
      simp only [mem_insert,mem_singleton] at hh ⊢
      rcases hh with rfl|rfl|rfl|rfl
      · exact (hn ⟨a,ha,by simp⟩).elim
      · exact (hn ⟨a,ha,by simp⟩).elim
      · exact Or.inl rfl
      · exact Or.inr rfl
    have h1 := card_le_card H
    have h2 : ({u,v}:Finset E).card ≤ 2 := by rw [show ({u,v}:Finset E) = insert u {v} from rfl]; have := card_insert_le u ({v}:Finset E); simpa using this
    omega
  have hright : ∃ b∈T, b∈({u,v}:Finset E) := by
    by_contra hn
    have H : T⊆({x,y}:Finset E) := by
      intro a ha
      have hh := hT ha
      simp only [mem_insert,mem_singleton] at hh ⊢
      rcases hh with rfl|rfl|rfl|rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact (hn ⟨a,ha,by simp⟩).elim
      · exact (hn ⟨a,ha,by simp⟩).elim
    have h1 := card_le_card H
    have h2 : ({x,y}:Finset E).card ≤ 2 := by have := card_insert_le x ({y}:Finset E); simpa using this
    omega
  obtain ⟨a,ha,ha'⟩ := hleft
  obtain ⟨b,hb,hb'⟩ := hright
  exact ⟨a,ha,b,hb,ha',hb'⟩

theorem obstruction (hn : 3≤n) : False := by
  classical
  obtain ⟨num,inj,range,ord⟩ := FDColor.number (beats (f:=f)) beats_irr (beats_trich h)
    (fun i j => beats_asym h) (fun i j k => beats_trans h)
  let c := numColor h num
  obtain ⟨S,hS,_⟩ := ground_full h
  have pos := num_positive h num (fun i => (range i).1)
  have sy := num_sym h num
  have tri := num_tri h num ord
  have noMono := num_noMono h num ord
  have bound : FDColor.Small c S n := fun x _ y _ => num_bound h num (fun i => (range i).2) x y
  obtain ⟨x,_,y,_,u,_,v,_,hxy,huv,hxu,hxv,hyu,hyv⟩ :=
    FDColor.saturated_top c pos sy tri noMono hn bound hS
  have neq (a b : E) (hp : 0<c a b) : a≠b := by
    rintro rfl; change 0<numColor h num a a at hp; rw [num_zero] at hp; omega
  have dxy := neq x y (by omega)
  have duv := neq u v (by omega)
  have dxu := neq x u (by omega)
  have dxv := neq x v (by omega)
  have dyu := neq y u (by omega)
  have dyv := neq y v (by omega)
  let i := col h x y dxy
  let j := col h u v duv
  let k := col h x u dxu
  have ei : num i = n-1 := (num_distinct h num dxy).symm.trans hxy
  have ej : num j = n-2 := (num_distinct h num duv).symm.trans huv
  have ek : num k = n := (num_distinct h num dxu).symm.trans hxu
  have hij : i≠j := by intro e; rw [e] at ei; omega
  have hik : i≠k := by intro e; rw [e] at ei; omega
  have hjk : j≠k := by intro e; rw [e] at ej; omega
  let R : Finset E := {x,y,u,v}
  have li : colorClass i ≤ f R := by
    rw [←col_spec h dxy]; apply mono h; simp [R,insert_subset_iff]
  have lj : colorClass j ≤ f R := by
    rw [←col_spec h duv]; apply mono h; simp [R,insert_subset_iff]
  have lk : colorClass k ≤ f R := by
    rw [←col_spec h dxu]; apply mono h; simp [R,insert_subset_iff]
  have hr : rank (f R)=4 := by rw [rank_eq h]; simp [R,dxy,duv,dxu,dxv,dyu,dyv]
  have he := flat_of_rank4 _ i j k li lj lk hij hik hjk hr
  have ht : flat ({i,j}:Finset (Fin n)) ≤ f R := by rw [he,flat_le]; simp
  obtain ⟨T,ht1,ht2⟩ := (below h _ R).mp ht
  have ht3 : T.card=3 := by rw [←rank_eq h,ht2,flat_rank]; simp [hij]
  obtain ⟨a,ha,b,hb,ha',hb'⟩ := triple_cross T x y u v ht1 ht3
  have hab : c a b=n := by
    simp only [mem_insert,mem_singleton] at ha' hb'
    rcases ha' with rfl|rfl <;> rcases hb' with rfl|rfl <;> assumption
  have dn := neq a b (by omega)
  have hcol : col h a b dn=k := inj ((num_distinct h num dn).symm.trans (hab.trans ek.symm))
  have hk : colorClass k ≤ f T := (pair_exists h T k).mpr ⟨a,ha,b,hb,dn,hcol⟩
  rw [ht2,colorClass,flat_le,singleton_subset_iff,mem_insert,mem_singleton] at hk
  exact hk.elim hik.symm hjk.symm

theorem ageMap_bound : n≤2 := by
  by_contra hn
  exact obstruction h (by omega)
end Pouzet
