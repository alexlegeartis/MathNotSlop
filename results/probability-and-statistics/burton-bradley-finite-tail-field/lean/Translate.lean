import Seeds
namespace Burton
open Set
open scoped BigOperators

def tau (t:Site) : Site≃Site where
  toFun x:=x+t
  invFun x:=x-t
  left_inv x:=by simp
  right_inv x:=by simp

theorem tau_apply (t x:Site) : tau t x=x+t:=rfl
theorem tau_symm_apply (t x:Site) : (tau t).symm x=x-t:=rfl

theorem adj_tau (t x y:Site) : Adj (tau t x) (tau t y) ↔ Adj x y := by
  simp [Adj,tau_apply]
  constructor <;> intro h <;> rcases h with h|h|h|h|h|h <;> omega

def shiftSet (t:Site) (S:Set Site) : Set Site := tau t '' S
def shiftFin (t:Site) (C:Finset Site) : Finset Site := C.map (tau t).toEmbedding

@[simp] theorem mem_shiftSet (t x:Site) (S:Set Site) : tau t x∈shiftSet t S ↔ x∈S := by
  simp [shiftSet]
@[simp] theorem mem_shiftFin (t x:Site) (C:Finset Site) : tau t x∈shiftFin t C ↔ x∈C := by
  simp [shiftFin]
theorem shiftFin_coe (t:Site) (C:Finset Site) :
    (shiftFin t C:Set Site)=shiftSet t (C:Set Site) := by
  ext x
  obtain ⟨z,rfl⟩:=(tau t).surjective x
  simp
@[simp] theorem shiftSet_compl (t:Site) (C:Set Site) :
    shiftSet t Cᶜ=(shiftSet t C)ᶜ := by
  ext x
  obtain ⟨z,rfl⟩:=(tau t).surjective x
  simp
@[simp] theorem shift_card (t:Site) (C:Finset Site) : (shiftFin t C).card=C.card := by simp [shiftFin]

theorem reach_tau (t:Site) {S:Set Site} {x y:Site} (h:Reach S x y) :
    Reach (shiftSet t S) (tau t x) (tau t y) := by
  induction h with
  | refl h=>exact .refl ((mem_shiftSet _ _ _).2 h)
  | step _ ha hz ih=>exact .step ih ((adj_tau _ _ _).2 ha) ((mem_shiftSet _ _ _).2 hz)

theorem reach_untau (t:Site) {S:Set Site} {x y:Site}
    (h:Reach (shiftSet t S) x y) :
    Reach S ((tau t).symm x) ((tau t).symm y) := by
  induction h with
  | refl h=>
    apply Reach.refl
    rwa [←mem_shiftSet t ((tau t).symm _) S,Equiv.apply_symm_apply]
  | step h ha hz ih=>
    refine .step ih ?_ ?_
    · apply (adj_tau t _ _).1
      simpa using ha
    · rwa [←mem_shiftSet t ((tau t).symm _) S,Equiv.apply_symm_apply]

theorem reach_tau_iff (t:Site) {S:Set Site} {x y:Site} :
    Reach (shiftSet t S) (tau t x) (tau t y) ↔ Reach S x y :=
  ⟨fun h=>by simpa using reach_untau t h,reach_tau t⟩

theorem component_tau (t:Site) (S:Set Site) (x:Site) :
    Component (shiftSet t S) (tau t x)=shiftSet t (Component S x) := by
  ext y
  obtain ⟨z,rfl⟩:=(tau t).surjective y
  rw [mem_shiftSet]
  exact reach_tau_iff t

theorem hole_tau (t:Site) (C:Set Site) (x:Site) :
    Hole (shiftSet t C) (tau t x)↔Hole C x := by
  unfold Hole
  rw [mem_shiftSet,←shiftSet_compl,component_tau]
  have hfin : (shiftSet t (Component Cᶜ x)).Finite ↔ (Component Cᶜ x).Finite :=
    Set.finite_image_iff (tau t).injective.injOn
  rw [hfin]

theorem hull_tau (t:Site) (C:Set Site) : Hull (shiftSet t C)=shiftSet t (Hull C) := by
  ext x
  obtain ⟨z,rfl⟩:=(tau t).surjective x
  rw [mem_shiftSet]
  change ((tau t z∈shiftSet t C) ∨ Hole (shiftSet t C) (tau t z)) ↔ (z∈C ∨ Hole C z)
  rw [mem_shiftSet,hole_tau]

theorem near_tau (t:Site) (C:Set Site) : Near (shiftSet t C)=shiftSet t (Near C) := by
  ext x
  obtain ⟨z,rfl⟩:=(tau t).surjective x
  rw [mem_shiftSet]
  change ((tau t z∈shiftSet t C) ∨ ∃y∈shiftSet t C,Adj (tau t z) y) ↔
    (z∈C ∨ ∃y∈C,Adj z y)
  rw [mem_shiftSet]
  constructor
  · intro h
    rcases h with h|⟨y,hy,ha⟩
    · exact Or.inl h
    · obtain ⟨w,rfl⟩:=(tau t).surjective y
      exact Or.inr ⟨w,(mem_shiftSet _ _ _).1 hy,(adj_tau _ _ _).1 ha⟩
  · intro h
    rcases h with h|⟨y,hy,ha⟩
    · exact Or.inl h
    · exact Or.inr ⟨tau t y,(mem_shiftSet _ _ _).2 hy,(adj_tau _ _ _).2 ha⟩

theorem interior_tau (t:Site) (C:Set Site) :
    Interior (shiftSet t C)=shiftSet t (Interior C) := by
  ext x
  obtain ⟨z,rfl⟩:=(tau t).surjective x
  rw [mem_shiftSet]
  change (Hole (shiftSet t C) (tau t z) ∧ ∀y∈shiftSet t C,¬Adj (tau t z) y) ↔
    (Hole C z ∧ ∀y∈C,¬Adj z y)
  rw [hole_tau]
  constructor
  · rintro ⟨hz,h⟩
    refine ⟨hz,?_⟩
    intro y hy ha
    exact h (tau t y) ((mem_shiftSet _ _ _).2 hy) ((adj_tau _ _ _).2 ha)
  · rintro ⟨hz,h⟩
    refine ⟨hz,?_⟩
    intro y hy ha
    obtain ⟨w,rfl⟩:=(tau t).surjective y
    exact h w ((mem_shiftSet _ _ _).1 hy) ((adj_tau _ _ _).1 ha)

theorem interiorFin_tau (t:Site) (C:Finset Site) :
    interiorFin (shiftFin t C)=shiftFin t (interiorFin C) := by
  ext x
  obtain ⟨z,rfl⟩:=(tau t).surjective x
  rw [mem_shiftFin,mem_interiorFin,mem_interiorFin,shiftFin_coe,interior_tau,mem_shiftSet]

def tauPort (t:Site) : Port≃Port := (tau t).prodCongr (Equiv.refl _)
@[simp] theorem tauPort_fst (t:Site) (p:Port) : (tauPort t p).1=tau t p.1 := rfl
@[simp] theorem tauPort_snd (t:Site) (p:Port) : (tauPort t p).2=p.2 := rfl
theorem dst_tau (t:Site) (p:Port) : dst (tauPort t p)=tau t (dst p) := by
  simp [dst,tau_apply,add_right_comm]

theorem portBlock_tau (t:Site) (C:Finset Site) :
    portBlock (shiftFin t C)=(portBlock C).map (tauPort t).toEmbedding := by
  ext p
  obtain ⟨q,rfl⟩:=(tauPort t).surjective p
  rw [mem_portBlock]
  have he:tauPort t q∈(portBlock C).map (tauPort t).toEmbedding ↔ q∈portBlock C:=by simp
  rw [he,mem_portBlock]
  simp [ownsPort,dst_tau]

theorem sourcePorts_tau (t:Site) (C:Finset Site) :
    sourcePorts (shiftFin t C)=(sourcePorts C).map (tauPort t).toEmbedding := by
  ext p
  obtain ⟨q,rfl⟩:=(tauPort t).surjective p
  simp [sourcePorts,interiorFin_tau]

def push {A:Type*} (t:Site) (x:Site→A) : Site→A := x ∘ (tau t).symm
def pushMask (t:Site) (u:Port→Bit) : Port→Bit := u ∘ (tauPort t).symm
@[simp] theorem push_tau {A:Type*} (t:Site) (x:Site→A) (z:Site) : push t x (tau t z)=x z := by simp [push]
@[simp] theorem pushMask_tau (t:Site) (u:Port→Bit) (p:Port) : pushMask t u (tauPort t p)=u p := by simp [pushMask]

theorem cluster_tau (t:Site) (η:Color) (C:Finset Site) :
    Cluster (push t η) (shiftFin t C) ↔ Cluster η C := by
  constructor
  · intro h
    refine ⟨?_,?_,?_,?_⟩
    · obtain ⟨x,hx⟩:=h.1
      obtain ⟨z,rfl⟩:=(tau t).surjective x
      exact ⟨z,(mem_shiftFin _ _ _).1 hx⟩
    · intro x hx y hy
      have hh:=h.2.1 (tau t x) ((mem_shiftFin _ _ _).2 hx) (tau t y) ((mem_shiftFin _ _ _).2 hy)
      rw [shiftFin_coe] at hh
      exact (reach_tau_iff t).1 hh
    · intro x hx
      simpa using h.2.2.1 (tau t x) ((mem_shiftFin _ _ _).2 hx)
    · intro x hx y ha hy
      simpa using h.2.2.2 (tau t x) ((mem_shiftFin _ _ _).2 hx) (tau t y) ((adj_tau _ _ _).2 ha)
        (by simpa using hy)
  · intro h
    refine ⟨?_,?_,?_,?_⟩
    · obtain ⟨x,hx⟩:=h.1
      exact ⟨tau t x,(mem_shiftFin _ _ _).2 hx⟩
    · intro x hx y hy
      obtain ⟨a,rfl⟩:=(tau t).surjective x
      obtain ⟨b,rfl⟩:=(tau t).surjective y
      rw [shiftFin_coe]
      exact reach_tau t (h.2.1 a ((mem_shiftFin _ _ _).1 hx) b ((mem_shiftFin _ _ _).1 hy))
    · intro x hx
      obtain ⟨z,rfl⟩:=(tau t).surjective x
      simpa using h.2.2.1 z ((mem_shiftFin _ _ _).1 hx)
    · intro x hx y ha hy
      obtain ⟨z,rfl⟩:=(tau t).surjective x
      obtain ⟨w,rfl⟩:=(tau t).surjective y
      simpa using h.2.2.2 z ((mem_shiftFin _ _ _).1 hx) w ((adj_tau _ _ _).1 ha)
        (by simpa using hy)

theorem shiftFin_surj (t:Site) : Function.Surjective (shiftFin t) := by
  intro C
  use C.map (tau t).symm.toEmbedding
  ext x
  obtain ⟨z,rfl⟩:=(tau t).surjective x
  simp [shiftFin]

theorem ordered_tau (t:Site) (C:Finset Site) :
    ordered (shiftFin t C)=(ordered C).map (tau t) := by
  symm
  exact Finset.map_sort (tau t).toEmbedding C lexLE lexLE (by
    intro x hx y hy
    change lexLE x y ↔ lexLE (tau t x) (tau t y)
    simp only [lexLE,Prod.Lex.toLex_le_toLex,tau_apply,Prod.fst_add,Prod.snd_add]
    omega)

theorem anchor_tau (t:Site) (C:Finset Site) (h:C.Nonempty) :
    anchor (shiftFin t C)=tau t (anchor C) := by
  unfold anchor
  rw [ordered_tau]
  have hn:ordered C≠[]:=by
    intro he
    have hh:=ordered_length C
    rw [he] at hh
    exact h.ne_empty (Finset.card_eq_zero.mp hh.symm)
  cases he:ordered C with
  | nil=>contradiction
  | cons a l=>rfl

theorem q_tau (t:Site) (C:Finset Site) : qSize (shiftFin t C)=qSize C := by simp [qSize]

theorem seedIndex_tau (t:Site) (C:Finset Site) (h:C.Nonempty) (z:Site) (b:Fin 9) :
    seedIndex (shiftFin t C) (tau t z) b=seedIndex C z b := by
  unfold seedIndex
  rw [q_tau,anchor_tau t C h]
  simp [tau_apply]

theorem seedSite_tau (t:Site) (C:Finset Site) {i:ℕ} (hi:i<C.card) :
    seedSite (shiftFin t C) i=tau t (seedSite C i) := by
  have hh:i<(ordered C).length:=by simpa using hi
  unfold seedSite
  rw [ordered_tau]
  simp [hi]

theorem coefficient_tau (t:Site) (ξ:Seed) (C:Finset Site) (h:C.Nonempty) (z:Site) (b:Fin 9) :
    coefficient (push t ξ) (shiftFin t C) (tau t z) b=coefficient ξ C z b := by
  unfold coefficient
  rw [q_tau]
  split_ifs with hq
  · rfl
  · rw [seedIndex_tau t C h,seedSite_tau t C (seedIndex_lt C (Nat.pos_of_ne_zero hq) z b),push_tau]

theorem constTerm_tau (t:Site) (η:Color) (ξ:Seed) (C:Finset Site) (h:C.Nonempty) :
    constTerm (push t η) (push t ξ) (shiftFin t C)=constTerm η ξ C := by
  unfold constTerm
  rw [interiorFin_tau]
  unfold shiftFin
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro z hz
  change coefficient (push t ξ) (shiftFin t C) (tau t z) 0*colorBit (push t η (tau t z))+
    coefficient (push t ξ) (shiftFin t C) (tau t z) 1*push t ξ (tau t z) = _
  rw [coefficient_tau t ξ C h,coefficient_tau t ξ C h,push_tau,push_tau]

theorem maskCoeff_tau (t:Site) (ξ:Seed) (C:Finset Site) (h:C.Nonempty) (p:Port) :
    maskCoeff (push t ξ) (shiftFin t C) (tauPort t p)=maskCoeff ξ C p := by
  unfold maskCoeff
  rw [tauPort_fst,tauPort_snd,coefficient_tau t ξ C h]

/-- The mask solution translates equivariantly, by exact uniqueness of
the well-founded parity solution. -/
theorem masks_tau (t:Site) (η:Color) (ξ:Seed) (u:Port→Bit) :
    masks (push t η) (push t ξ) (pushMask t u)=pushMask t (masks η ξ u) := by
  symm
  apply solves_unique (actualSystem (push t η) (push t ξ)) (actualPivot (push t η) (push t ξ))
    (pushMask t u)
  constructor
  · intro p hp
    obtain ⟨q,rfl⟩:=(tauPort t).surjective p
    have hq:owner η q=none:=by
      cases he:owner η q with
      | none=>rfl
      | some C=>
        let D:OpenCluster (push t η):=⟨shiftFin t C.val,(cluster_tau _ _ _).2 C.property⟩
        have hmem:q∈portBlock C.val:=(owner_iff _ _ _).1 he
        have hmem':tauPort t q∈portBlock D.val:=by
          change tauPort t q∈portBlock (shiftFin t C.val)
          rw [portBlock_tau]; exact Finset.mem_map.mpr ⟨q,hmem,rfl⟩
        have hd:owner (push t η) (tauPort t q)=some D:=(owner_iff _ _ _).2 hmem'
        change owner (push t η) (tauPort t q)=none at hp
        rw [hd] at hp
        contradiction
    simp only [pushMask_tau]
    exact mask_free _ _ _ hq
  · constructor
    · intro p D hD hp
      obtain ⟨C,hC⟩:=shiftFin_surj t D.val
      let C':OpenCluster η:=⟨C,(cluster_tau t η C).1 (hC ▸ D.property)⟩
      obtain ⟨q,rfl⟩:=(tauPort t).surjective p
      have hmem:tauPort t q∈portBlock D.val:=(owner_iff _ _ _).1 hD
      rw [←hC,portBlock_tau] at hmem
      have hmem':q∈portBlock C:=by simpa using hmem
      have hq:owner η q=some C':=(owner_iff _ _ _).2 hmem'
      have hneq:q≠(actualPivot η ξ C').val:=by
        intro he
        apply hp
        rw [he]
        change (tauPort t (anchor C,0))=(anchor D.val,0)
        rw [←hC,anchor_tau t C C'.property.1]
        rfl
      simp only [pushMask_tau]
      exact mask_nonpivot _ _ _ hq hneq
    · intro D
      obtain ⟨C,hC⟩:=shiftFin_surj t D.val
      let C':OpenCluster η:=⟨C,(cluster_tau t η C).1 (hC ▸ D.property)⟩
      change ∑p∈portBlock D.val,pushMask t (masks η ξ u) p =
        constTerm (push t η) (push t ξ) D.val+
        ∑p∈sourcePorts D.val,maskCoeff (push t ξ) D.val p*pushMask t (masks η ξ u) p
      rw [←hC,portBlock_tau,sourcePorts_tau,Finset.sum_map,Finset.sum_map,
        constTerm_tau t η ξ C C'.property.1]
      have H:=mask_equation (actualSystem η ξ) (actualPivot η ξ) u C'
      change ∑p∈portBlock C,masks η ξ u p=constTerm η ξ C+
        ∑p∈sourcePorts C,maskCoeff ξ C p*masks η ξ u p at H
      simpa only [Equiv.coe_toEmbedding,pushMask_tau,maskCoeff_tau t ξ C C'.property.1] using H

theorem observed_tau (t:Site) (η:Color) (ξ:Seed) (u:Port→Bit) (z:Site) (b:Fin 9) :
    observed (push t η) (push t ξ) (pushMask t u) (tau t z) b=observed η ξ u z b := by
  unfold observed
  rw [masks_tau]
  refine Fin.addCases (m:=2) (n:=7) ?_ ?_ b
  · intro i
    fin_cases i
    · change labelsToObserved (push t η) (push t ξ) (pushMask t (masks η ξ u)) (tau t z) 0 =
        labelsToObserved η ξ (masks η ξ u) z 0
      rw [obs_marker,obs_marker,push_tau]
    · change labelsToObserved (push t η) (push t ξ) (pushMask t (masks η ξ u)) (tau t z) 1 =
        labelsToObserved η ξ (masks η ξ u) z 1
      rw [obs_seed,obs_seed,push_tau]
  · intro p
    rw [obs_mask,obs_mask]
    exact pushMask_tau t (masks η ξ u) (z,p)

end Burton
