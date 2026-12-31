import Translate
namespace Burton
open Set

def openSet (η:Color) : Set Site := {z|η z=true}
def FiniteOpenComponents (η:Color) : Prop :=
  ∀ x,η x=true→(Component (openSet η) x).Finite

/-- Classical RSW consequence: outside every prescribed finite region
there are arbitrarily large connected finite open circuits which
separate that region from infinity. We use only their vertex sets. -/
def EnclosingCircuits (η:Color) : Prop :=
  ∀ F:Finset Site,∀N:ℕ,∃ K:Finset Site,
    K.Nonempty ∧ Connected (K:Set Site) ∧ (∀z∈K,η z=true) ∧
    N≤K.card ∧ ∀ x∈F,Hole (K:Set Site) x

def RSWGood (η:Color) : Prop := FiniteOpenComponents η ∧ EnclosingCircuits η

noncomputable def clusterOf (η:Color) (hf:FiniteOpenComponents η) (x:Site)
    (hx:η x=true) : Finset Site := (hf x hx).toFinset

@[simp] theorem mem_clusterOf (η:Color) (hf:FiniteOpenComponents η) (x:Site)
    (hx:η x=true) (y:Site) :
    y∈clusterOf η hf x hx ↔ y∈Component (openSet η) x := by simp [clusterOf]

theorem clusterOf_valid (η:Color) (hf:FiniteOpenComponents η) (x:Site) (hx:η x=true) :
    Cluster η (clusterOf η hf x hx) := by
  refine ⟨⟨x,(mem_clusterOf η hf x hx x).2 (.refl hx)⟩,?_,?_,?_⟩
  · intro a ha b hb
    have ha':Reach (openSet η) x a:=(mem_clusterOf _ _ _ _ _).1 ha
    have hb':Reach (openSet η) x b:=(mem_clusterOf _ _ _ _ _).1 hb
    have hab:Reach (openSet η) a b:=ha'.symm.trans hb'
    have hstep : ∀{u v},u∈(clusterOf η hf x hx:Set Site)→v∈openSet η→Adj u v→
        v∈(clusterOf η hf x hx:Set Site):=by
      intro u v hu hv huv
      exact (mem_clusterOf _ _ _ _ _).2 (Reach.step ((mem_clusterOf _ _ _ _ _).1 hu) huv hv)
    exact hab.lift ha hstep
  · intro z hz
    exact ((mem_clusterOf _ _ _ _ _).1 hz).last
  · intro z hz y ha hy
    cases he:η y with
    | false=>rfl
    | true=>exact (hy ((mem_clusterOf _ _ _ _ _).2 (Reach.step ((mem_clusterOf _ _ _ _ _).1 hz) ha he))).elim

noncomputable def forbidden (η:Color) (hf:FiniteOpenComponents η) (F:Finset Site) : Finset Site :=
  F ∪ (F.filter fun x=>η x=true).attach.biUnion
    (fun z=>clusterOf η hf z.val (Finset.mem_filter.mp z.property).2)

theorem forbidden_contains_cluster {η:Color} (hf:FiniteOpenComponents η)
    (F:Finset Site) {x:Site} (hx:x∈F) (ho:η x=true) :
    clusterOf η hf x ho⊆forbidden η hf F := by
  intro y hy
  apply Finset.mem_union_right
  exact Finset.mem_biUnion.mpr ⟨⟨x,Finset.mem_filter.mpr ⟨hx,ho⟩⟩,Finset.mem_attach _ _,hy⟩

/-- This is the geometric consequence used in the recovery argument.
It is proved from the RSW vertex-set input, not assumed as a new
probabilistic reconstruction theorem. -/
def GoodColor (η:Color) : Prop :=
  ∀F:Finset Site,∀N:ℕ, ∃C:Finset Site,
    Cluster η C ∧ N≤C.card ∧
    (∀z∈F,z∈Interior (C:Set Site)) ∧
    (∀z∈F,z∉Near (C:Set Site))

theorem good_from_RSW {η:Color} (h:RSWGood η) : GoodColor η := by
  intro F N
  let G:=nearFin F
  let H:=forbidden η h.1 G
  obtain ⟨K,hK,hconn,ho,hN,hhole⟩:=h.2 H (max N 1)
  obtain ⟨a,ha⟩:=hK
  let C:=clusterOf η h.1 a (ho a ha)
  have hc:=clusterOf_valid η h.1 a (ho a ha)
  have haC:a∈C:=(mem_clusterOf _ _ _ _ _).2 (.refl (ho a ha))
  have hKC:K⊆C:=by
    intro x hx
    apply cluster_path hc haC
    exact (hconn a ha x hx).mono (by intro z hz; exact ho z hz)
  have hCG : ∀z∈G,z∉C:=by
    intro z hz hcZ
    have hzOpen:=hc.2.2.1 z hcZ
    have hzSelf:z∈clusterOf η h.1 z hzOpen:=(mem_clusterOf _ _ _ _ _).2 (.refl hzOpen)
    have hEq:C=clusterOf η h.1 z hzOpen:=cluster_eq_of_meet hc (clusterOf_valid η h.1 z hzOpen) hcZ hzSelf
    have haH:a∈H:=forbidden_contains_cluster h.1 G hz hzOpen (hEq ▸ haC)
    exact (hhole a haH).1 ha
  have hFG:F⊆G:=by intro z hz; exact (mem_nearFin _ _).2 (Or.inl hz)
  have hFH:F⊆H:=fun z hz=>Finset.mem_union_left _ (hFG hz)
  refine ⟨C,hc,(le_max_left _ _).trans (hN.trans (Finset.card_le_card hKC)),?_,?_⟩
  · intro z hz
    have hzC:=hCG z (hFG hz)
    have hzHoleK:=hhole z (hFH hz)
    have hsub:(C:Set Site)ᶜ⊆(K:Set Site)ᶜ:=fun x hx hk=>hx (hKC hk)
    have hfin:(Component (C:Set Site)ᶜ z).Finite:=
      hzHoleK.2.subset (fun _ hz=>hz.mono hsub)
    refine ⟨⟨hzC,hfin⟩,?_⟩
    intro y hy ha
    exact hCG y ((mem_nearFin _ _).2 (Or.inr ⟨z,hz,adj_symm ha⟩)) hy
  · intro z hz hNear
    rcases hNear with hzC|⟨y,hyC,ha⟩
    · exact hCG z (hFG hz) hzC
    · exact hCG y ((mem_nearFin _ _).2 (Or.inr ⟨z,hz,adj_symm ha⟩)) hyC

/-- Recovery clusters may be chosen of arbitrarily large residue-bank
size, with their whole certificates outside the deleted region. -/
theorem good_bank {η:Color} (h:GoodColor η) (F:Finset Site) (N:ℕ) :
    ∃C:Finset Site,Cluster η C ∧ N≤qSize C ∧
       (∀z∈F,z∈Interior (C:Set Site)) ∧ (∀z∈F,z∉Near (C:Set Site)) := by
  obtain ⟨C,hc,hn,hi,ho⟩:=h F (9*(N*N))
  exact ⟨C,hc,q_large hn,hi,ho⟩

/-- For any finite family of forbidden seed sites, obtain another
recovery cluster whose seed bank is disjoint from them. -/
theorem good_bank_avoid {η:Color} (h:GoodColor η) (F A:Finset Site) :
    ∃C:Finset Site,Cluster η C ∧ 0<qSize C ∧ WideEnough F (qSize C) ∧
      (∀z∈F,z∈Interior (C:Set Site)) ∧ (∀z∈F,z∉Near (C:Set Site)) ∧
      Disjoint C A := by
  obtain ⟨C,hc,hq,hi,ho⟩:=good_bank h (F∪A) (2*bound F+1)
  refine ⟨C,hc,by omega,wide_of_bound F (by omega),?_,?_,?_⟩
  · intro z hz
    exact hi z (Finset.mem_union_left _ hz)
  · intro z hz
    exact ho z (Finset.mem_union_left _ hz)
  · apply Finset.disjoint_left.mpr
    intro z hz hzA
    exact ho z (Finset.mem_union_right _ hzA) (Or.inl hz)

end Burton
