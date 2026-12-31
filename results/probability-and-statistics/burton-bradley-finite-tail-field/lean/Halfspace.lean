import GoodGeometry
namespace Burton
open Set
open scoped BigOperators

def visible (a:Bool) (m:ℤ) : Set Site := left a m∪right a m
def side (r a:Bool) (m:ℤ) : Set Site := if r then right a m else left a m

theorem side_visible (r a:Bool) (m:ℤ) : side r a m⊆visible a m := by
  cases r <;> simp [side,visible]

theorem sides_disjoint (r a:Bool) (m:ℤ) : Disjoint (side r a m) (side (!r) a m) := by
  apply Set.disjoint_left.mpr
  intro z hz h'z
  cases r <;> simp [side,left,right] at hz h'z <;> omega

theorem complete_side' (η:Color) (C:OpenCluster η) (r a:Bool) (m:ℤ)
    (h:Near (C.val:Set Site)⊆visible a m) :
    Near (C.val:Set Site)⊆side r a m ∨ Near (C.val:Set Site)⊆side (!r) a m := by
  have hh:=complete_side η C a m (by
    intro p hp
    exact h (owns_near ((mem_portBlock _ _).1 hp)))
  cases r
  · exact hh
  · exact hh.symm

/-- The noninternal pivot is really omitted. To avoid choice depending
on labels, choose it via a fixed function of the finite cluster. -/
noncomputable def omittedPort (C:Finset Site) (a:Bool) (m:ℤ)
    (h:¬Near (C:Set Site)⊆visible a m) :
    {p:Port // p∈portBlock C ∧ p.1∉visible a m} := by
  classical
  have he:∃p:Port,p∈portBlock C ∧ p.1∉visible a m:=by
    obtain ⟨z,hz,hzV⟩:=Set.not_subset.mp h
    obtain ⟨p,hp,hpz⟩:=(neighborhood_ports C z).1 hz
    exact ⟨p,hp,by simpa [hpz] using hzV⟩
  exact ⟨he.choose,he.choose_spec⟩

noncomputable def hiddenPivot (η:Color) (ξ:Seed) (a:Bool) (m:ℤ) : Pivot (actualSystem η ξ) := by
  classical
  intro C
  exact if h:Near (C.val:Set Site)⊆visible a m then actualPivot η ξ C
    else ⟨(omittedPort C.val a m h).val,(omittedPort C.val a m h).property.1⟩

theorem hiddenPivot_internal {η:Color} {ξ:Seed} {a:Bool} {m:ℤ} {C:OpenCluster η}
    (h:Near (C.val:Set Site)⊆visible a m) :
    hiddenPivot η ξ a m C=actualPivot η ξ C := by simp [hiddenPivot,h]

theorem hiddenPivot_omitted {η:Color} {ξ:Seed} {a:Bool} {m:ℤ} {C:OpenCluster η}
    (h:¬Near (C.val:Set Site)⊆visible a m) :
    (hiddenPivot η ξ a m C).val.1∉visible a m := by
  simp only [hiddenPivot,h,dite_false]
  exact (omittedPort C.val a m h).property.2

noncomputable def sideMasks (η:Color) (ξ:Seed) (u:Port→Bit) (a:Bool) (m:ℤ) : Port→Bit :=
  mask (actualSystem η ξ) (hiddenPivot η ξ a m) u
noncomputable def sideObserved (η:Color) (ξ:Seed) (u:Port→Bit) (a:Bool) (m:ℤ) : Observed :=
  labelsToObserved η ξ (sideMasks η ξ u a m)

def InternalAt (η:Color) (r a:Bool) (m:ℤ) (p:Port) : Prop :=
  ∃C:OpenCluster η, Near (C.val:Set Site)⊆side r a m ∧ p=(anchor C.val,0)

theorem internalAt_transport {η η':Color} {r a:Bool} {m:ℤ}
    (hη:∀z∈side r a m,η z=η' z) {p:Port} :
    InternalAt η r a m p ↔ InternalAt η' r a m p := by
  constructor
  · rintro ⟨C,hC,hp⟩
    exact ⟨⟨C.val,cluster_local C.property (fun z hz=>hη z (hC hz))⟩,hC,hp⟩
  · rintro ⟨C,hC,hp⟩
    exact ⟨⟨C.val,cluster_local C.property (fun z hz=>(hη z (hC hz)).symm)⟩,hC,hp⟩

theorem sideMasks_copy (η:Color) (ξ:Seed) (u:Port→Bit) {r a:Bool} {m:ℤ} {p:Port}
    (hp:p.1∈side r a m) (hn:¬InternalAt η r a m p) :
    sideMasks η ξ u a m p=u p := by
  unfold sideMasks
  cases he:owner η p with
  | none=>exact mask_free _ _ _ he
  | some C=>
    apply mask_nonpivot _ _ _ he
    intro hpiv
    have hmem:p∈portBlock C.val:=(owner_iff _ _ _).1 he
    have hpN:p.1∈Near (C.val:Set Site):=owns_near ((mem_portBlock _ _).1 hmem)
    by_cases hRet:Near (C.val:Set Site)⊆visible a m
    · have hL:Near (C.val:Set Site)⊆side r a m:=
        (complete_side' η C r a m hRet).resolve_right (fun hR=>
          (Set.disjoint_left.mp (sides_disjoint r a m)) hp (hR hpN))
      apply hn
      refine ⟨C,hL,?_⟩
      rw [hpiv,hiddenPivot_internal hRet]
      rfl
    · have hh:=hiddenPivot_omitted (ξ:=ξ) hRet
      rw [←hpiv] at hh
      exact hh (side_visible r a m hp)

theorem hull_side {C:Set Site} {r a:Bool} {m:ℤ} (h:C⊆side r a m) :
    Hull C⊆side r a m := by
  cases r
  · exact hull_left h
  · exact hull_right h

theorem source_subset_side {C:Finset Site} {r a:Bool} {m:ℤ}
    (h:Near (C:Set Site)⊆side r a m) {p:Port} (hp:p∈sourcePorts C) :
    p.1∈side r a m := by
  have hi:p.1∈Interior (C:Set Site):=(mem_interiorFin _ _).1 (Finset.mem_product.mp hp).1
  exact hull_side (fun _ hz=>h (Or.inl hz)) (Or.inr hi.1)

theorem constTerm_local {η η':Color} {ξ ξ':Seed} {C:Finset Site} {r a:Bool} {m:ℤ}
    (h:Near (C:Set Site)⊆side r a m)
    (hη:∀z∈side r a m,η z=η' z) (hξ:∀z∈side r a m,ξ z=ξ' z) :
    constTerm η ξ C=constTerm η' ξ' C := by
  unfold constTerm
  apply Finset.sum_congr rfl
  intro z hz
  have hi:z∈Interior (C:Set Site):=(mem_interiorFin _ _).1 hz
  have hz':z∈side r a m:=hull_side (fun _ hz=>h (Or.inl hz)) (Or.inr hi.1)
  have hc:∀x∈C,ξ x=ξ' x:=fun x hx=>hξ x (h (Or.inl hx))
  rw [hη z hz',hξ z hz',coefficient_local hc,coefficient_local hc]

/-- Every visible side depends only on its own independent inputs
after pivot retargeting. The induction is on the original finite
cluster hull rank. -/
theorem sideMasks_local {η η':Color} {ξ ξ':Seed} {u u':Port→Bit} {r a:Bool} {m:ℤ}
    (hη:∀z∈side r a m,η z=η' z) (hξ:∀z∈side r a m,ξ z=ξ' z)
    (hu:∀p:Port,p.1∈side r a m→u p=u' p)
    {p:Port} (hp:p.1∈side r a m) :
    sideMasks η ξ u a m p=sideMasks η' ξ' u' a m p := by
  classical
  induction p using (measure (portRank (actualSystem η ξ))).wf.induction with
  | h p ih=>
    by_cases hI:InternalAt η r a m p
    · obtain ⟨C,hC,hpC⟩:=hI
      let D:OpenCluster η':=⟨C.val,cluster_local C.property (fun z hz=>hη z (hC hz))⟩
      have hD:Near (D.val:Set Site)⊆side r a m:=hC
      have hCV:=hC.trans (side_visible r a m)
      have hDV:=hD.trans (side_visible r a m)
      have he:p=(hiddenPivot η ξ a m C).val:=by
        rw [hiddenPivot_internal hCV]
        exact hpC
      have he':p=(hiddenPivot η' ξ' a m D).val:=by
        rw [hiddenPivot_internal hDV]
        exact hpC
      have howner:(actualSystem η ξ).owner p=some C := by rw [he]; exact owner_pivot _ _ _
      unfold sideMasks
      conv_lhs=>rw [he,mask_pivot]
      conv_rhs=>rw [he',mask_pivot]
      -- The actual cluster C is the same finite vertex set on each side.
      change constTerm η ξ C.val +
        (∑q∈sourcePorts C.val,maskCoeff ξ C.val q*sideMasks η ξ u a m q) -
        (∑q∈(portBlock C.val).erase (hiddenPivot η ξ a m C).val,u q) =
        constTerm η' ξ' C.val +
        (∑q∈sourcePorts C.val,maskCoeff ξ' C.val q*sideMasks η' ξ' u' a m q) -
        (∑q∈(portBlock C.val).erase (hiddenPivot η' ξ' a m D).val,u' q)
      rw [constTerm_local hC hη hξ,←he,←he']
      congr 1
      · apply congrArg (constTerm η' ξ' C.val + ·)
        apply Finset.sum_congr rfl
        intro q hq
        have hcoeff:maskCoeff ξ C.val q=maskCoeff ξ' C.val q:=
          coefficient_local (fun z hz=>hξ z (hC (Or.inl hz))) _ _
        have hlt : portRank (actualSystem η ξ) q<portRank (actualSystem η ξ) p := by
          rw [rank_of_owner _ howner]
          exact (actualSystem η ξ).lower C q hq
        rw [hcoeff,ih q hlt (source_subset_side hC hq)]
      · apply Finset.sum_congr rfl
        intro q hq
        exact hu q (hC (owns_near ((mem_portBlock _ _).1 (Finset.mem_of_mem_erase hq))))
    · have hI':¬InternalAt η' r a m p:=fun h'=>
        hI ((internalAt_transport hη).2 h')
      rw [sideMasks_copy η ξ u hp hI,sideMasks_copy η' ξ' u' hp hI',hu p hp]

theorem sideObserved_local {η η':Color} {ξ ξ':Seed} {u u':Port→Bit} {r a:Bool} {m:ℤ}
    (hη:∀z∈side r a m,η z=η' z) (hξ:∀z∈side r a m,ξ z=ξ' z)
    (hu:∀p:Port,p.1∈side r a m→u p=u' p)
    {z:Site} (hz:z∈side r a m) (b:Fin 9) :
    sideObserved η ξ u a m z b=sideObserved η' ξ' u' a m z b := by
  unfold sideObserved
  refine Fin.addCases (m:=2) (n:=7) ?_ ?_ b
  · intro j
    fin_cases j
    · change labelsToObserved η ξ (sideMasks η ξ u a m) z 0=
        labelsToObserved η' ξ' (sideMasks η' ξ' u' a m) z 0
      rw [obs_marker,obs_marker,hη z hz]
    · change labelsToObserved η ξ (sideMasks η ξ u a m) z 1=
        labelsToObserved η' ξ' (sideMasks η' ξ' u' a m) z 1
      rw [obs_seed,obs_seed,hξ z hz]
  · intro p
    simpa [labelsToObserved] using sideMasks_local hη hξ hu (p:=(z,p)) hz

/-- The original assignment after retargeting its primitive coordinates
is precisely the local side assignment. -/
theorem observed_retarget_side (η:Color) (ξ:Seed) (u:Port→Bit) (a:Bool) (m:ℤ) :
    sideObserved η ξ (retarget (actualSystem η ξ) (actualPivot η ξ) (hiddenPivot η ξ a m) u) a m =
      observed η ξ u := by
  unfold sideObserved observed sideMasks masks
  rw [mask_retarget]

end Burton
