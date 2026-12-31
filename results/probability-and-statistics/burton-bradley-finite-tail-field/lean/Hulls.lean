import Geometry

namespace Burton
open Set

theorem component_outside {C:Set Site} {x y:Site} (hy:y∈Component Cᶜ x) : y∉C := hy.last

theorem component_closed_step {C:Set Site} {x y z:Site}
    (hy:y∈Component Cᶜ x) (hz:z∉C) (h:Adj y z) : z∈Component Cᶜ x :=
  Reach.step hy h hz

/-- A path in the full lattice from outside a complementary component
to a point of C must first hit C, without entering that component. -/
theorem reach_C_from_outside {C:Set Site} {x y z:Site}
    (hy:y∉Component Cᶜ x) (hr:Reach univ y z) :
    (∃c∈C,Reach (Component Cᶜ x)ᶜ y c) ∨
      (z∉C ∧ z∉Component Cᶜ x ∧ Reach (Component Cᶜ x)ᶜ y z) := by
  induction hr with
  | refl _ =>
    by_cases ha:y∈C
    · exact Or.inl ⟨y,ha,Reach.refl hy⟩
    · exact Or.inr ⟨ha,hy,Reach.refl hy⟩
  | @step b c hr hab _ ih =>
    rcases ih with H|⟨hbC,hbK,hpath⟩
    · exact Or.inl H
    · have hcK:c∉Component Cᶜ x := by
        intro hc
        exact hbK (component_closed_step hc hbC (adj_symm hab))
      have hcpath := Reach.step hpath hab hcK
      by_cases hcC:c∈C
      · exact Or.inl ⟨c,hcC,hcpath⟩
      · exact Or.inr ⟨hcC,hcK,hcpath⟩

theorem outside_reaches_C {C:Set Site} (hC:C.Nonempty) {x y:Site}
    (hy:y∉Component Cᶜ x) :
    ∃ c∈C,Reach (Component Cᶜ x)ᶜ y c := by
  obtain ⟨c,hc⟩:=hC
  rcases reach_C_from_outside hy (lattice_connected y c) with H|H
  · exact H
  · exact (H.1 hc).elim

theorem maximal_x (C:Finset Site) (hC:C.Nonempty) :
    ∃a∈C,∀b∈C,b.1≤a.1 := by
  obtain ⟨a,ha,hmax⟩:=Finset.exists_max_image C Prod.fst hC
  exact ⟨a,ha,hmax⟩

theorem outer_ray {C:Finset Site} {a:Site} (ha:a∈C)
    (hmax:∀b∈C,b.1≤a.1) {x:Site}
    (hx:Hole (C:Set Site) x) :
    ∀n,ray false true a n ∉ Component (C:Set Site)ᶜ x := by
  intro n
  cases n with
  | zero=>simpa [ray_zero] using fun hy: a∈Component (C:Set Site)ᶜ x => hy.last ha
  | succ n =>
    intro hmem
    let y:=ray false true a (n+1)
    have hfin : (Component (C:Set Site)ᶜ y).Finite := by
      rw [←component_mem hmem]
      exact hx.2
    have hr : ∀k,ray false true y k∈(C:Set Site)ᶜ := by
      intro k hk
      have hh:=hmax _ hk
      simp [ray,y] at hh
      omega
    exact infinite_of_ray false true y hr hfin

/-- Every vertex outside a finite complementary component has an
infinite connected set outside that component. -/
theorem outside_component_infinite {C:Finset Site} (hC:C.Nonempty)
    (hc:Connected (C:Set Site)) {x y:Site} (hx:Hole (C:Set Site) x)
    (hy:y∉Component (C:Set Site)ᶜ x) :
    ¬(Component (Component (C:Set Site)ᶜ x)ᶜ y).Finite := by
  let K:=Component (C:Set Site)ᶜ x
  obtain ⟨b,hb,hpath⟩:=outside_reaches_C (show (C:Set Site).Nonempty from hC) hy
  obtain ⟨a,ha,hmax⟩:=maximal_x C hC
  have hcK : (C:Set Site)⊆Kᶜ := fun z hz hk=>hk.last hz
  have hya : Reach Kᶜ y a := hpath.trans ((hc b hb a ha).mono hcK)
  have hr : ∀n,ray false true a n∈Kᶜ := outer_ray ha hmax hx
  intro hf
  have hsub : range (ray false true a)⊆Component Kᶜ y := by
    rintro z ⟨n,rfl⟩
    exact hya.trans (ray_reach Kᶜ false true a hr n)
  exact (Set.infinite_range_of_injective (ray_inj false true a)) (hf.subset hsub)

theorem cluster_in_component {η:Color} {C D:Finset Site} (hC:Cluster η C)
    (hD:Cluster η D) (hne:C≠D) {x:Site} (hx:x∈D) (_hxc:x∉C) :
    (D:Set Site)⊆Component (C:Set Site)ᶜ x := by
  intro y hy
  have hdis : (D:Set Site)⊆(C:Set Site)ᶜ := fun z hz hzc=>hne (cluster_eq_of_meet hC hD hzc hz)
  exact (hD.2.1 x hx y hy).mono hdis

theorem hull_of_inside {η:Color} {C D:Finset Site}
    (hC:Cluster η C) (hD:Cluster η D) (hne:C≠D)
    {x:Site} (hx:Hole (C:Set Site) x) (hxD:x∈D) :
    Hull (D:Set Site)⊆Component (C:Set Site)ᶜ x := by
  let K:=Component (C:Set Site)ᶜ x
  have hDsub:(D:Set Site)⊆K:=cluster_in_component hC hD hne hxD hx.1
  intro y hy
  rcases hy with hy|hy
  · exact hDsub hy
  · by_contra hn
    have hsub:Kᶜ⊆(D:Set Site)ᶜ:=fun z hz hzd=>hz (hDsub hzd)
    have hs:Component Kᶜ y⊆Component (D:Set Site)ᶜ y :=
      fun z hz=>hz.mono hsub
    exact outside_component_infinite hC.1 hC.2.1 hx hn (hy.2.subset hs)

theorem near_of_inside {η:Color} {C D:Finset Site}
    (hC:Cluster η C) (hD:Cluster η D) (hne:C≠D)
    {x:Site} (hx:Hole (C:Set Site) x) (hxD:x∈D) :
    Near (D:Set Site)⊆Component (C:Set Site)ᶜ x := by
  let K:=Component (C:Set Site)ᶜ x
  have hDsub:(D:Set Site)⊆K:=cluster_in_component hC hD hne hxD hx.1
  intro y hy
  rcases hy with hy|⟨z,hz,hzy⟩
  · exact hDsub hy
  · apply component_closed_step (hDsub hz) _ (adj_symm hzy)
    intro hyC
    exact cluster_nonadj hC hD hne hyC hz hzy

theorem component_holes {C:Set Site} {x:Site} (hx:Hole C x) :
    Component Cᶜ x⊆Hull C := by
  intro y hy
  right
  refine ⟨hy.last,?_⟩
  rw [←component_mem hy]
  exact hx.2

noncomputable def rank (C:Finset Site) : ℕ := (hull_finite C).toFinset.card

theorem rank_inside {η:Color} {C D:Finset Site}
    (hC:Cluster η C) (hD:Cluster η D) (hne:C≠D)
    {x:Site} (hx:Hole (C:Set Site) x) (hxD:x∈D) :
    rank D<rank C := by
  classical
  unfold rank
  apply Finset.card_lt_card
  have hsub:Hull (D:Set Site)⊆Hull (C:Set Site):=
    (hull_of_inside hC hD hne hx hxD).trans (component_holes hx)
  have hs : (hull_finite D).toFinset⊆(hull_finite C).toFinset := by
    intro z hz
    simpa using hsub (by simpa using hz)
  refine Finset.ssubset_iff_subset_ne.mpr ⟨hs,?_⟩
  intro he
  obtain ⟨a,ha⟩:=hC.1
  have hmem:a∈(hull_finite C).toFinset:=by simpa using (show a∈Hull (C:Set Site) from Or.inl ha)
  rw [←he] at hmem
  exact (hull_of_inside hC hD hne hx hxD (by simpa using hmem)).last ha

/-- Source sites and their neighbors lie in the same complementary
component. In particular any cluster occupying a port at such a site
meets that component and has strictly smaller rank. -/
theorem interior_owner {η:Color} {C D:Finset Site}
    (hC:Cluster η C) (hD:Cluster η D) {x:Site} (hx:x∈Interior (C:Set Site))
    (hnear:x∈Near (D:Set Site)) :
    C≠D ∧ rank D<rank C ∧ Near (D:Set Site)⊆Component (C:Set Site)ᶜ x := by
  have hxc:=hx.1.1
  have hne:C≠D:=by
    intro he
    subst D
    rcases hnear with h|⟨z,hz,ha⟩
    · exact hxc h
    · exact hx.2 z hz ha
  obtain ⟨y,hyD,hyK⟩ : ∃y∈D,y∈Component (C:Set Site)ᶜ x := by
    rcases hnear with h|⟨y,hy,ha⟩
    · exact ⟨x,h,Reach.refl hxc⟩
    · have hyC:y∉C:=fun h=>hx.2 y h ha
      exact ⟨y,hy,Reach.step (Reach.refl hxc) ha hyC⟩
  have hyHole : Hole (C:Set Site) y := by
    refine ⟨hyK.last,?_⟩
    rw [←component_mem hyK]
    exact hx.1.2
  exact ⟨hne,rank_inside hC hD hne hyHole hyD,
    (by rw [component_mem hyK]; exact near_of_inside hC hD hne hyHole hyD)⟩

def coord (a:Bool) (x:Site) : ℤ := if a then x.2 else x.1
def left (a:Bool) (m:ℤ) : Set Site := {x|coord a x≤m}
def right (a:Bool) (m:ℤ) : Set Site := {x|m+2≤coord a x}

theorem coord_ray (a p:Bool) (x:Site) (n:ℕ) :
    coord a (ray a p x n)=coord a x+(if p then (n:ℤ) else -(n:ℤ)) := by
  cases a <;> cases p <;> rfl

theorem hull_left {C:Set Site} {a:Bool} {m:ℤ} (h:C⊆left a m) :
    Hull C⊆left a m := by
  intro x hx
  rcases hx with hx|hx
  · exact h hx
  · by_contra hn
    apply infinite_of_ray a true x _ hx.2
    intro n hc
    have hh:=h hc
    change coord a (ray a true x n)≤m at hh
    change ¬coord a x≤m at hn
    simp only [coord_ray, if_true, Bool.false_eq_true, if_false] at hh
    omega

theorem hull_right {C:Set Site} {a:Bool} {m:ℤ} (h:C⊆right a m) :
    Hull C⊆right a m := by
  intro x hx
  rcases hx with hx|hx
  · exact h hx
  · by_contra hn
    apply infinite_of_ray a false x _ hx.2
    intro n hc
    have hh:=h hc
    change m+2≤coord a (ray a false x n) at hh
    change ¬m+2≤coord a x at hn
    simp only [coord_ray, if_true, Bool.false_eq_true, if_false] at hh
    omega

theorem side_nonadj (a:Bool) (m:ℤ) {x y:Site}
    (hx:x∈left a m) (hy:y∈right a m) : ¬Adj x y := by
  intro ha
  have hh:=adj_coord ha
  cases a <;> simp [left,right,coord] at hx hy <;> omega

theorem near_connected {C:Set Site} (hc:Connected C) : Connected (Near C) := by
  intro x hx y hy
  have hC:C⊆Near C:=fun _ h=>Or.inl h
  obtain ⟨a,ha,hxa⟩ : ∃a∈C,Reach (Near C) x a := by
    rcases hx with hx|⟨a,ha,ha'⟩
    · exact ⟨x,hx,.refl (Or.inl hx)⟩
    · exact ⟨a,ha,.one (Or.inr ⟨a,ha,ha'⟩) (Or.inl ha) ha'⟩
  obtain ⟨b,hb,hyb⟩ : ∃b∈C,Reach (Near C) y b := by
    rcases hy with hy|⟨b,hb,hb'⟩
    · exact ⟨y,hy,.refl (Or.inl hy)⟩
    · exact ⟨b,hb,.one (Or.inr ⟨b,hb,hb'⟩) (Or.inl hb) hb'⟩
  exact hxa.trans (((hc a ha b hb).mono hC).trans hyb.symm)

theorem connected_side {A:Set Site} (hc:Connected A) {a:Bool} {m:ℤ}
    (h:A⊆left a m∪right a m) :
    A⊆left a m ∨ A⊆right a m := by
  classical
  by_cases hL:A⊆left a m
  · exact Or.inl hL
  · right
    obtain ⟨x,hx,hxL⟩:=Set.not_subset.mp hL
    have hxR: x∈right a m:=(h hx).resolve_left hxL
    intro y hy
    apply (hc x hx y hy).stay hxR
    intro u v hu hv huv
    rcases h hv with hvL|hvR
    · exact (side_nonadj a m hvL hu (adj_symm huv)).elim
    · exact hvR

end Burton
