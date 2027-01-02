import Tournament
open Finset
namespace Pouzet
variable {n : ℕ} {E : Type*} [DecidableEq E] {f : Finset E → FD n}
variable (h : AgeMap f)
include h

omit h in
theorem overlap_triples {S U V : Finset E} (hs : S.card=4) (hu : U⊆S) (hv : V⊆S)
    (hU : U.card=3) (hV : V.card=3) (hne : U≠V) :
    ∃ x y u v : E, x≠y ∧ x≠u ∧ x≠v ∧ y≠u ∧ y≠v ∧ u≠v ∧
      U={x,u,v} ∧ V={y,u,v} := by
  classical
  have H := card_union_add_card_inter U V
  have H' := card_le_card (union_subset hu hv)
  have HI := card_le_card (inter_subset_left : U∩V ⊆ U)
  have he : (U∩V).card=2 := by
    by_contra hn
    have hc : (U∩V).card=3 := by omega
    have e1 : U∩V=U := eq_of_subset_of_card_le inter_subset_left (by omega)
    have e2 : U∩V=V := eq_of_subset_of_card_le inter_subset_right (by omega)
    exact hne (e1.symm.trans e2)
  obtain ⟨u,v,huv,heq⟩ := card_eq_two.mp he
  have hsubU : ({u,v}:Finset E) ⊆ U := by rw [←heq]; exact inter_subset_left
  have hsubV : ({u,v}:Finset E) ⊆ V := by rw [←heq]; exact inter_subset_right
  have c1 : (U \ {u,v}).card=1 := by rw [card_sdiff_of_subset hsubU,hU]; simp [huv]
  have c2 : (V \ {u,v}).card=1 := by rw [card_sdiff_of_subset hsubV,hV]; simp [huv]
  obtain ⟨x,hx⟩ := card_eq_one.mp c1
  obtain ⟨y,hy⟩ := card_eq_one.mp c2
  have hx' := mem_sdiff.mp (show x ∈ U \ {u,v} by rw [hx]; simp)
  have hy' := mem_sdiff.mp (show y ∈ V \ {u,v} by rw [hy]; simp)
  have hx1 : x≠u := by simpa using fun e : x=u => hx'.2 (by simp [e])
  have hx2 : x≠v := by simpa using fun e : x=v => hx'.2 (by simp [e])
  have hy1 : y≠u := by simpa using fun e : y=u => hy'.2 (by simp [e])
  have hy2 : y≠v := by simpa using fun e : y=v => hy'.2 (by simp [e])
  have eU : U={x,u,v} := by
    symm; apply eq_of_subset_of_card_le (insert_subset hx'.1 hsubU); simp [hU,hx1,hx2,huv]
  have eV : V={y,u,v} := by
    symm; apply eq_of_subset_of_card_le (insert_subset hy'.1 hsubV); simp [hV,hy1,hy2,huv]
  refine ⟨x,y,u,v,?_,hx1,hx2,hy1,hy2,huv,eU,eV⟩
  intro e; exact hne (by rw [eU,eV,e])

theorem beats_pattern {x y z : E} (hxy : x≠y) (hxz : x≠z) (hyz : y≠z) {i j : Fin n}
    (hb : beats (f:=f) i j) (he : f {x,y,z}=flat {i,j}) :
    (col h x y hxy=i ∧ col h x z hxz=i ∧ col h y z hyz=j) ∨
    (col h x y hxy=i ∧ col h x z hxz=j ∧ col h y z hyz=i) ∨
    (col h x y hxy=j ∧ col h x z hxz=i ∧ col h y z hyz=i) := by
  have hc := ((beats_iff h he).mp hb).2
  rw [edge_count h hxy hxz hyz] at hc
  have H := triangle_colors h hxy hxz hyz he
  let a := col h x y hxy
  let b := col h x z hxz
  let c := col h y z hyz
  change ({a,b,c}:Finset (Fin n))={i,j} at H
  have ha : a=i ∨ a=j := by
    have H' : a ∈ ({i,j}:Finset (Fin n)) := H ▸ (by simp : a∈({a,b,c}:Finset (Fin n)))
    simpa using H'
  have hb' : b=i ∨ b=j := by
    have H' : b ∈ ({i,j}:Finset (Fin n)) := H ▸ (by simp : b∈({a,b,c}:Finset (Fin n)))
    simpa using H'
  have hc' : c=i ∨ c=j := by
    have H' : c ∈ ({i,j}:Finset (Fin n)) := H ▸ (by simp : c∈({a,b,c}:Finset (Fin n)))
    simpa using H'
  change (if a=i then 1 else 0)+(if b=i then 1 else 0)+(if c=i then 1 else 0)=2 at hc
  change (a=i ∧ b=i ∧ c=j) ∨ (a=i ∧ b=j ∧ c=i) ∨ (a=j ∧ b=i ∧ c=i)
  have hn := hb.1
  rcases ha with ha|ha <;> rcases hb' with hb'|hb' <;> rcases hc' with hc'|hc' <;>
    simp [ha,hb',hc',hn,hn.symm] at hc ⊢

theorem no_cycle {i j k : Fin n} (hi : beats (f:=f) i j) (hj : beats (f:=f) j k)
    (hk : beats (f:=f) k i) : False := by
  classical
  have hij := hi.1
  have hjk := hj.1
  have hki := hk.1
  obtain ⟨S,hs⟩ := h.onto (flat {i,j,k})
  have hS := rank_eq h S
  rw [hs,flat_rank] at hS
  have hS' : S.card=4 := by simpa [hij,hjk,hki.symm] using hS.symm
  have l1 : flat ({i,j}:Finset (Fin n)) ≤ f S := by rw [hs,flat_le]; simp
  have l2 : flat ({j,k}:Finset (Fin n)) ≤ f S := by rw [hs,flat_le]; simp
  obtain ⟨U,hu,hU⟩ := (below h _ S).mp l1
  obtain ⟨V,hv,hV⟩ := (below h _ S).mp l2
  have cU : U.card=3 := by rw [←rank_eq h,hU,flat_rank]; simp [hij]
  have cV : V.card=3 := by rw [←rank_eq h,hV,flat_rank]; simp [hjk]
  have hn : U≠V := by
    intro e
    rw [e,hV] at hU
    have H := flat_inj hU
    have M : i∈({j,k}:Finset (Fin n)) := H ▸ (by simp : i∈({i,j}:Finset (Fin n)))
    simp [hij,hki.symm] at M
  obtain ⟨x,y,u,v,hxy,hxu,hxv,hyu,hyv,huv,rfl,rfl⟩ :=
    overlap_triples hS' hu hv cU cV hn
  have p := beats_pattern h hxu hxv huv hi hU
  have q := beats_pattern h hyu hyv huv hj hV
  let a := col h x u hxu
  let b := col h x v hxv
  let c := col h y u hyu
  let d := col h y v hyv
  let e := col h u v huv
  change (a=i ∧ b=i ∧ e=j) ∨ (a=i ∧ b=j ∧ e=i) ∨ (a=j ∧ b=i ∧ e=i) at p
  change (c=j ∧ d=j ∧ e=k) ∨ (c=j ∧ d=k ∧ e=j) ∨ (c=k ∧ d=j ∧ e=j) at q
  have H : a=i ∧ b=i ∧ ((c=j ∧ d=k) ∨ (c=k ∧ d=j)) := by
    rcases p with hp|hp|hp <;> rcases q with hq|hq|hq <;> grind
  have ah : col h u x hxu.symm = i := (col_sym h hxu.symm).trans H.1
  have bh : col h v x hxv.symm = i := (col_sym h hxv.symm).trans H.2.1
  rcases H.2.2 with ⟨hc,hd⟩|⟨hc,hd⟩
  · have ch : col h u y hyu.symm=j := (col_sym h hyu.symm).trans hc
    have dh : col h v y hyv.symm=k := (col_sym h hyv.symm).trans hd
    have A := beat_edge h hxu.symm hyu.symm hxy hi ah ch
    have B := beat_edge h hyv.symm hxv.symm hxy.symm hk dh bh
    rw [col_sym h hxy.symm, A] at B
    exact hki B.symm
  · have ch : col h u y hyu.symm=k := (col_sym h hyu.symm).trans hc
    have dh : col h v y hyv.symm=j := (col_sym h hyv.symm).trans hd
    have A := beat_edge h hxv.symm hyv.symm hxy hi bh dh
    have B := beat_edge h hyu.symm hxu.symm hxy.symm hk ch ah
    rw [col_sym h hxy.symm,A] at B
    exact hki B.symm

theorem beats_trans {i j k : Fin n} (hi : beats (f:=f) i j) (hj : beats (f:=f) j k) :
    beats (f:=f) i k := by
  have hn : i≠k := by
    intro e; subst k; exact beats_asym h hi hj
  rcases beats_trich h i k hn with a|a
  · exact a
  · exact (no_cycle h hi hj a).elim

end Pouzet
