import Colors
open Finset
namespace Pouzet
variable {n : ℕ} {E : Type*} [DecidableEq E] {f : Finset E → FD n}
variable (h : AgeMap f)
include h

theorem triangle_type {x y z : E} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    f {x,y,z} = flat {col h x y hxy,col h x z hxz,col h y z hyz} := by
  obtain ⟨i,j,hij,H⟩ := triangle_flat h hxy hxz hyz
  rw [triangle_colors h hxy hxz hyz H,H]

theorem triangle_two {x y z : E} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ({col h x y hxy,col h x z hxz,col h y z hyz}:Finset (Fin n)).card = 2 := by
  obtain ⟨i,j,hij,H⟩ := triangle_flat h hxy hxz hyz
  rw [triangle_colors h hxy hxz hyz H]
  simp [hij]

omit h in
def beats (i j : Fin n) : Prop :=
  i ≠ j ∧ ∃ T : Finset E, f T = flat {i,j} ∧ count f T (colorClass i) = 2
omit h in
theorem beats_irr (i : Fin n) : ¬ beats (f:=f) i i := fun H => H.1 rfl

theorem beats_iff {i j : Fin n} {T : Finset E} (he : f T = flat {i,j}) :
    beats (f:=f) i j ↔ i ≠ j ∧ count f T (colorClass i) = 2 := by
  constructor
  · rintro ⟨hn,U,hu,hc⟩
    exact ⟨hn,(h.counts T U _ (he.trans hu.symm)).trans hc⟩
  · rintro ⟨hn,hc⟩; exact ⟨hn,T,he,hc⟩

theorem beats_trich (i j : Fin n) (hn : i ≠ j) :
    beats (f:=f) i j ∨ beats (f:=f) j i := by
  obtain ⟨T,he⟩ := h.onto (flat {i,j})
  have hc := rank_eq h T
  rw [he,flat_rank] at hc
  simp [hn] at hc
  obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := card_eq_three.mp hc.symm
  have H := triangle_colors h hxy hxz hyz he
  let a := col h x y hxy
  let b := col h x z hxz
  let c := col h y z hyz
  change ({a,b,c}:Finset (Fin n)) = {i,j} at H
  have ha : a=i ∨ a=j := by
    have := show a ∈ ({i,j}:Finset (Fin n)) from H ▸ (by simp : a∈({a,b,c}:Finset (Fin n)))
    simpa using this
  have hb : b=i ∨ b=j := by
    have := show b ∈ ({i,j}:Finset (Fin n)) from H ▸ (by simp : b∈({a,b,c}:Finset (Fin n)))
    simpa using this
  have hc : c=i ∨ c=j := by
    have := show c ∈ ({i,j}:Finset (Fin n)) from H ▸ (by simp : c∈({a,b,c}:Finset (Fin n)))
    simpa using this
  have e : f {x,y,z} = flat {j,i} := by rw [he,pair_comm]
  rw [beats_iff h he,beats_iff h e,edge_count h hxy hxz hyz,edge_count h hxy hxz hyz]
  change i ≠ j ∧ ((if a=i then 1 else 0)+(if b=i then 1 else 0)+(if c=i then 1 else 0))=2 ∨
    j ≠ i ∧ ((if a=j then 1 else 0)+(if b=j then 1 else 0)+(if c=j then 1 else 0))=2
  have C : ({a,b,c}:Finset (Fin n)).card=2 := by rw [H]; simp [hn]
  rcases ha with ha|ha <;> rcases hb with hb|hb <;> rcases hc with hc|hc <;>
    simp [ha,hb,hc,hn,hn.symm] at C ⊢

theorem beats_asym {i j : Fin n} (hb : beats (f:=f) i j) :
    ¬ beats (f:=f) j i := by
  rintro hb'
  obtain ⟨hn,T,he,hc⟩ := hb
  have H := rank_eq h T
  rw [he,flat_rank] at H
  simp [hn] at H
  obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := card_eq_three.mp H.symm
  have e : f {x,y,z} = flat {j,i} := by rw [he,pair_comm]
  have hc' := ((beats_iff h e).mp hb').2
  rw [edge_count h hxy hxz hyz] at hc hc'
  have H := triangle_colors h hxy hxz hyz he
  split_ifs at hc hc' <;> omega

theorem beat_edge {x y z : E} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    {i j : Fin n} (hb : beats (f:=f) i j)
    (hi : col h x y hxy = i) (hj : col h x z hxz = j) :
    col h y z hyz = i := by
  have hcard := triangle_two h hxy hxz hyz
  rw [hi,hj] at hcard
  let k := col h y z hyz
  change ({i,j,k}:Finset (Fin n)).card=2 at hcard
  have hn := hb.1
  have hk : k=i ∨ k=j := by
    by_contra H
    push_neg at H
    simp [hn,H.1.symm,H.2.symm] at hcard
  have he := triangle_type h hxy hxz hyz
  rw [hi,hj] at he
  change f {x,y,z} = flat {i,j,k} at he
  rcases hk with hk|hk
  · exact hk
  · rw [hk] at he
    have he' : f {x,y,z} = flat {i,j} := by simpa using he
    have hc := ((beats_iff h he').mp hb).2
    rw [edge_count h hxy hxz hyz,hi,hj] at hc
    change (if i=i then 1 else 0)+(if j=i then 1 else 0)+(if k=i then 1 else 0)=2 at hc
    simp [hk,hn.symm] at hc

theorem beats_of_repeat {x y z : E} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    {i j : Fin n} (hn : i ≠ j) (hi : col h x y hxy = i) (hj : col h x z hxz = i)
    (hk : col h y z hyz = j) : beats (f:=f) i j := by
  have he := triangle_type h hxy hxz hyz
  rw [hi,hj,hk,insert_idem] at he
  apply (beats_iff h he).mpr
  rw [edge_count h hxy hxz hyz,hi,hj,hk]
  simp [hn,hn.symm]

end Pouzet
