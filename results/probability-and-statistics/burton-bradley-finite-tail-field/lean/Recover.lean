import Halfspace
namespace Burton
open scoped BigOperators
open Set

def readMarkers (X:Observed) : Color := fun z=>decide (X z 0=1)
def readSeeds (X:Observed) : Seed := fun z=>X z 1
def readMasks (X:Observed) : Port→Bit := fun p=>X p.1 (Fin.natAdd 2 p.2)

theorem read_markers_actual (η:Color) (ξ:Seed) (u:Port→Bit) :
    readMarkers (observed η ξ u)=η := by
  funext z
  unfold readMarkers observed
  rw [obs_marker]
  cases η z <;> decide
theorem read_seeds_actual (η:Color) (ξ:Seed) (u:Port→Bit) :
    readSeeds (observed η ξ u)=ξ := by funext z; simp [readSeeds,observed]
theorem read_masks_actual (η:Color) (ξ:Seed) (u:Port→Bit) :
    readMasks (observed η ξ u)=masks η ξ u := by funext p; simp [readMasks,observed]

def RecoveryGeometry (F C:Finset Site) : Prop :=
  0<qSize C ∧ WideEnough F (qSize C) ∧
  (∀z∈F,z∈Interior (C:Set Site)) ∧ (∀z∈F,z∉Near (C:Set Site))

def UnitRow (ξ:Seed) (C F:Finset Site) (z:Site) (b:Fin 9) : Prop :=
  ∀w∈F,∀ j:Fin 9,coefficient ξ C w j=(if w=z ∧ j=b then 1 else 0)

noncomputable def residual (X:Observed) (F C:Finset Site) : Bit :=
  (∑p∈portBlock C,readMasks X p) -
  (∑w∈(interiorFin C \ F),∑j:Fin 9,coefficient (readSeeds X) C w j*X w j)

theorem residual_actual (η:Color) (ξ:Seed) (u:Port→Bit) (C:OpenCluster η) (F:Finset Site)
    (h:F⊆interiorFin C.val) :
    residual (observed η ξ u) F C.val =
      ∑w∈F,∑j:Fin 9,coefficient ξ C.val w j*observed η ξ u w j := by
  unfold residual
  rw [read_masks_actual,read_seeds_actual,bit_equation]
  rw [←Finset.sum_sdiff h]
  ring

theorem unit_sum (X:Observed) (ξ:Seed) (C F:Finset Site) (z:Site) (b:Fin 9)
    (hz:z∈F) (h:UnitRow ξ C F z b) :
    (∑w∈F,∑j:Fin 9,coefficient ξ C w j*X w j)=X z b := by
  rw [Finset.sum_eq_single z]
  · have hh:∀j:Fin 9,coefficient ξ C z j=(if j=b then 1 else 0):=by intro j; simpa using h z hz j
    simp [hh]
  · intro w hw hne
    have hh:∀j:Fin 9,coefficient ξ C w j=0:=by intro j; simpa [hne] using h w hw j
    simp [hh]
  · intro hn; exact (hn hz).elim

theorem residual_one (η:Color) (ξ:Seed) (u:Port→Bit) (C:OpenCluster η) (F:Finset Site)
    (z:Site) (b:Fin 9) (hz:z∈F) (hg:RecoveryGeometry F C.val)
    (h:UnitRow ξ C.val F z b) :
    residual (observed η ξ u) F C.val=observed η ξ u z b := by
  have hh:F⊆interiorFin C.val:=fun w hw=>(mem_interiorFin _ _).2 (hg.2.2.1 w hw)
  rw [residual_actual η ξ u C F hh,unit_sum _ ξ C.val F z b hz h]

def Candidate (X:Observed) (F C:Finset Site) (z:Site) (b:Fin 9) : Prop :=
  Cluster (readMarkers X) C ∧ RecoveryGeometry F C ∧
    UnitRow (readSeeds X) C F z b ∧ residual X F C=1

noncomputable def decode (X:Observed) (F:Finset Site) (z:Site) (b:Fin 9) : Bit := by
  classical
  exact if ∃C:Finset Site,Candidate X F C z b then 1 else 0

theorem bit_zero_or_one (x:Bit) : x=0∨x=1 := by revert x; decide

/-- If at least one exterior certified cluster has the unit row, this
explicit decoder reconstructs the missing bit; it never reads the
missing label/seed bits. -/
theorem decode_actual (η:Color) (ξ:Seed) (u:Port→Bit) (F:Finset Site)
    (z:Site) (b:Fin 9) (hz:z∈F)
    (h:∃ C:Finset Site,Cluster η C ∧ RecoveryGeometry F C ∧ UnitRow ξ C F z b) :
    decode (observed η ξ u) F z b=observed η ξ u z b := by
  classical
  unfold decode
  split_ifs with he
  · obtain ⟨C,hC,hg,hunit,hr⟩:=he
    rw [read_markers_actual] at hC
    rw [read_seeds_actual] at hunit
    rw [residual_one η ξ u ⟨C,hC⟩ F z b hz hg hunit] at hr
    exact hr.symm
  · rcases bit_zero_or_one (observed η ξ u z b) with hz0|hz1
    · exact hz0.symm
    · obtain ⟨C,hC,hg,hunit⟩:=h
      apply (he ⟨C,?_,hg,?_,?_⟩).elim
      · simpa [read_markers_actual] using hC
      · simpa [read_seeds_actual] using hunit
      · exact (residual_one η ξ u ⟨C,hC⟩ F z b hz hg hunit).trans hz1

noncomputable def candidateSites (F C:Finset Site) : Finset Site :=
  nearFin C ∪ (interiorFin C \ F)

theorem candidateSites_outside {F C:Finset Site} (hg:RecoveryGeometry F C) :
    ∀w∈candidateSites F C,w∉F := by
  intro w hw hF
  rcases Finset.mem_union.mp hw with hN|hI
  · exact hg.2.2.2 w hF ((mem_nearFin _ _).1 hN)
  · exact (Finset.mem_sdiff.mp hI).2 hF

theorem candidate_local {X Y:Observed} {F C:Finset Site} {z:Site} {b:Fin 9}
    (h:∀w∈candidateSites F C,X w=Y w) :
    Candidate X F C z b ↔ Candidate Y F C z b := by
  have hN:∀w∈Near (C:Set Site),X w=Y w:=fun w hw=>h w (Finset.mem_union_left _ ((mem_nearFin _ _).2 hw))
  have hs:∀w∈C,readSeeds X w=readSeeds Y w:=by
    intro w hw
    exact congrFun (hN w (Or.inl hw)) 1
  have hmarker:∀w∈Near (C:Set Site),readMarkers X w=readMarkers Y w:=by
    intro w hw
    simp [readMarkers,hN w hw]
  have hCert:Cluster (readMarkers X) C↔Cluster (readMarkers Y) C:=
    ⟨fun hC=>cluster_local hC hmarker,fun hC=>cluster_local hC (fun w hw=>(hmarker w hw).symm)⟩
  have hRow:UnitRow (readSeeds X) C F z b↔UnitRow (readSeeds Y) C F z b:=by
    unfold UnitRow
    simp_rw [coefficient_local hs]
  have hres:residual X F C=residual Y F C:=by
    unfold residual
    congr 1
    · apply Finset.sum_congr rfl
      intro p hp
      exact congrFun (hN p.1 (owns_near ((mem_portBlock _ _).1 hp))) _
    · apply Finset.sum_congr rfl
      intro w hw
      apply Finset.sum_congr rfl
      intro j _
      rw [coefficient_local hs,h w (Finset.mem_union_right _ hw)]
  unfold Candidate
  rw [hCert,hRow,hres]

theorem decode_exterior {X Y:Observed} {F:Finset Site} {z:Site} {b:Fin 9}
    (h:∀w∉F,X w=Y w) :
    decode X F z b=decode Y F z b := by
  classical
  have hc : (∃C:Finset Site,Candidate X F C z b)↔∃C:Finset Site,Candidate Y F C z b := by
    constructor
    · rintro ⟨C,hC⟩
      exact ⟨C,(candidate_local (fun w hw=>h w (candidateSites_outside hC.2.1 w hw))).1 hC⟩
    · rintro ⟨C,hC⟩
      exact ⟨C,(candidate_local (fun w hw=>h w (candidateSites_outside hC.2.1 w hw))).2 hC⟩
  simp [decode,hc]

/-- Every good color configuration admits arbitrarily many recovery
clusters with mutually disjoint seed banks. -/
theorem disjoint_recovery_clusters {η:Color} (h:GoodColor η) (F:Finset Site) :
    ∃C:ℕ→Finset Site,
      (∀n,Cluster η (C n) ∧ RecoveryGeometry F (C n)) ∧
      ∀i j,i≠j→Disjoint (C i) (C j) := by
  classical
  let step : Finset Site→Finset Site := fun A=>(good_bank_avoid h F A).choose
  have hs (A:Finset Site) := (good_bank_avoid h F A).choose_spec
  let used : ℕ→Finset Site := Nat.rec ∅ (fun n A=>A∪step A)
  let C : ℕ→Finset Site := fun n=>step (used n)
  have hc (n:ℕ) : Cluster η (C n) ∧ RecoveryGeometry F (C n) := by
    have he:=hs (used n)
    exact ⟨he.1,he.2.1,he.2.2.1,he.2.2.2.1,he.2.2.2.2.1⟩
  have hd (n:ℕ) : Disjoint (C n) (used n) := (hs (used n)).2.2.2.2.2
  have mono:Monotone used:=monotone_nat_of_le_succ (by
    intro n; change used n⊆used n∪step (used n); exact Finset.subset_union_left)
  have hsub {i j:ℕ} (hij:i<j) : C i⊆used j := by
    exact (show C i⊆used (i+1) from Finset.subset_union_right).trans (mono (Nat.succ_le_iff.mpr hij))
  refine ⟨C,hc,?_⟩
  intro i j hne
  rcases lt_or_gt_of_ne hne with hij|hji
  · exact ((hd j).mono_right (hsub hij)).symm
  · exact (hd i).mono_right (hsub hji)

/-- Concrete injective index of the actual seed furnishing a row entry. -/
noncomputable def bank (C F:Finset Site) (p:F×Fin 9) : Site :=
  seedSite C (seedIndex C p.1.val p.2)

theorem bank_mem {C F:Finset Site} (hg:RecoveryGeometry F C) (p:F×Fin 9) :
    bank C F p∈C := seedSite_mem (seedIndex_lt _ hg.1 _ _)

theorem bank_inj {C F:Finset Site} (hg:RecoveryGeometry F C) : Function.Injective (bank C F) :=
  bank_injective C F hg.1 hg.2.1

theorem disjoint_bank_family {η:Color} (F:Finset Site) (h:GoodColor η) :
    ∃C:ℕ→Finset Site,
      (∀n,Cluster η (C n) ∧ RecoveryGeometry F (C n)) ∧
      Function.Injective (fun p:ℕ×(F×Fin 9)=>bank (C p.1) F p.2) := by
  obtain ⟨C,hc,hd⟩:=disjoint_recovery_clusters h F
  refine ⟨C,hc,?_⟩
  rintro ⟨n,p⟩ ⟨m,q⟩ he
  have hnm:n=m:=by
    by_contra hn
    have h1:=bank_mem (hc n).2 p
    have h2:=bank_mem (hc m).2 q
    change bank (C n) F p=bank (C m) F q at he
    rw [he] at h1
    exact Finset.disjoint_left.mp (hd n m hn) h1 h2
  subst m
  exact Prod.ext rfl (bank_inj (hc n).2 he)

theorem unitRow_from_bank {ξ:Seed} {C F:Finset Site} (hg:RecoveryGeometry F C)
    (z:F) (b:Fin 9)
    (h:∀p:F×Fin 9,ξ (bank C F p)=(if p=(z,b) then 1 else 0)) :
    UnitRow ξ C F z.val b := by
  intro w hw j
  have he:=h (⟨w,hw⟩,j)
  change ξ (seedSite C (seedIndex C w j))=_ at he
  simpa [coefficient,Nat.ne_of_gt hg.1,Prod.mk.injEq,Subtype.ext_iff] using he

end Burton
