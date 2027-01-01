import Links
namespace Spiral
open Set TopologicalSpace Filter
open scoped Topology
noncomputable section

def Param : Set ℝ := Icc 0 (1-ell)
theorem param0 : (0:ℝ)∈Param := by norm_num [Param,ell]
theorem paramEnd : (1-ell)∈Param := by norm_num [Param,ell]

def Mset (s : Bool) : Set H := family (MArc s) 0 (1-ell)
def Aset (s : Bool) (m : ℕ) : Set H := family (AArc s m) 0 (1-ell)
def Bset (s : Bool) (m : ℕ) : Set H := family (BArc s m) 0 (1-ell)
theorem Mset_compact (s : Bool) : IsCompact (Mset s) := family_compact (M_cont _) _ _
theorem Mset_connected (s : Bool) : IsConnected (Mset s) := family_connected (M_cont _) (by norm_num [ell])
theorem Aset_compact (s : Bool) (m : ℕ) : IsCompact (Aset s m) := family_compact (A_cont _ _) _ _
theorem Bset_compact (s : Bool) (m : ℕ) : IsCompact (Bset s m) := family_compact (B_cont _ _) _ _
theorem Aset_connected (s : Bool) (m : ℕ) : IsConnected (Aset s m) := family_connected (A_cont _ _) (by norm_num [ell])
theorem Bset_connected (s : Bool) (m : ℕ) : IsConnected (Bset s m) := family_connected (B_cont _ _) (by norm_num [ell])
theorem Mset_C (s : Bool) : Mset s⊆Cset := by rintro _ ⟨a,ha,rfl⟩; exact M_in_C _ _
theorem Aset_C (s : Bool) (m : ℕ) : Aset s m⊆Cset := by rintro _ ⟨a,ha,rfl⟩; exact A_in_C _ _ _
theorem Bset_C (s : Bool) (m : ℕ) : Bset s m⊆Cset := by rintro _ ⟨a,ha,rfl⟩; exact B_in_C _ _ ha.1

def stage (s : Bool) (m : ℕ) : Set H :=
  (((Aset s m ∪ startLink s m)∪Bset s m)∪endLink s m)∪Aset s (m+1)

theorem stage_compact (s : Bool) (m : ℕ) : IsCompact (stage s m) :=
  ((((Aset_compact s m).union (link_compact ..)).union (Bset_compact s m)).union (link_compact ..)).union (Aset_compact s (m+1))

theorem stage_connected (s : Bool) (m : ℕ) : IsConnected (stage s m) := by
  have hA0 : AArc s m 0∈Aset s m := ⟨0,param0,rfl⟩
  have hB0 : BArc s m 0∈Bset s m := ⟨0,param0,rfl⟩
  have hB1 : BArc s m (1-ell)∈Bset s m := ⟨1-ell,paramEnd,rfl⟩
  have hA1 : AArc s (m+1) (1-ell)∈Aset s (m+1) := ⟨1-ell,paramEnd,rfl⟩
  have H1 : IsConnected (Aset s m∪startLink s m) :=
    IsConnected.union ⟨_,hA0,(startLink_ends s m).1⟩ (Aset_connected _ _) (link_connected ..)
  have H2 : IsConnected ((Aset s m∪startLink s m)∪Bset s m) :=
    IsConnected.union ⟨_,Or.inr (startLink_ends s m).2,hB0⟩ H1 (Bset_connected _ _)
  have H3 : IsConnected (((Aset s m∪startLink s m)∪Bset s m)∪endLink s m) :=
    IsConnected.union ⟨_,Or.inr hB1,(endLink_ends s m).1⟩ H2 (link_connected ..)
  exact IsConnected.union ⟨_,Or.inr (endLink_ends s m).2,hA1⟩ H3 (Aset_connected _ _)

theorem stage_inter (s : Bool) (m : ℕ) : (stage s m∩stage s (m+1)).Nonempty := by
  refine ⟨AArc s (m+1) 0,Or.inr ⟨_,param0,rfl⟩,?_⟩
  exact Or.inl (Or.inl (Or.inl (Or.inl ⟨_,param0,rfl⟩)))

theorem stage_C (s : Bool) (m : ℕ) : stage s m⊆Cset :=
  union_subset (union_subset (union_subset (union_subset (Aset_C s m) (startLink_C s m)) (Bset_C s m)) (endLink_C s m)) (Aset_C s (m+1))

def Good (s : Bool) (m : ℕ) (A : H) : Prop :=
  ∃ a∈Param, angleImage A=circularArc a ∧ ∀ p∈A, 1≤rad s p ∧ rad s p≤1+radiusOffset (m+1)

theorem A_good {s : Bool} {m : ℕ} {a : ℝ} (ha : a∈Param) : Good s m (AArc s m a) := by
  refine ⟨a,ha,A_angle _ _ _,?_⟩
  intro p hp
  rw [A_rad hp]
  constructor <;> linarith [offset_pos (m+1)]
theorem B_good {s : Bool} {m : ℕ} {a : ℝ} (ha : a∈Param) : Good s m (BArc s m a) :=
  ⟨a,ha,B_angle _ _ _,fun p hp => B_rad ha.1 hp⟩

theorem good_next {s : Bool} {m : ℕ} {A : H} (h : Good s (m+1) A) : Good s m A := by
  obtain ⟨a,ha,hang,H⟩ := h
  refine ⟨a,ha,hang,?_⟩
  intro p hp
  obtain ⟨h1,h2⟩ := H p hp
  exact ⟨h1,h2.trans (by linarith [offset_mono (show (m+1:ℝ)≤(m+1:ℕ)+1 by push_cast; linarith)])⟩

theorem stage_good {s : Bool} {m : ℕ} {A : H} (h : A∈stage s m) : Good s m A := by
  rcases h with ((((h|h)|h)|h)|h)
  · obtain ⟨a,ha,rfl⟩ := h
    exact A_good ha
  · have H := startLink_structure h
    refine ⟨0,param0,angle_eq_of_between H.1 H.2 (A_angle _ _ _) (B_angle _ _ _),?_⟩
    intro p hp
    rcases H.1 hp with h|h
    · rw [A_rad h]
      constructor <;> linarith [offset_pos (m+1)]
    · exact B_rad le_rfl h
  · obtain ⟨a,ha,rfl⟩ := h
    exact B_good ha
  · have H := endLink_structure h
    refine ⟨1-ell,paramEnd,angle_eq_of_between H.1 H.2 (B_angle _ _ _) (A_angle _ _ _),?_⟩
    intro p hp
    rcases H.1 hp with h|h
    · exact B_rad (by norm_num [ell]) h
    · rw [A_rad h]
      constructor
      · linarith [offset_pos ((m+1:ℕ)+1)]
      · have h' := offset_mono (show (m+1:ℝ)≤(m+1:ℕ)+1 by push_cast; linarith)
        linarith
  · obtain ⟨a,ha,rfl⟩ := h
    exact good_next (A_good ha)

theorem stage_near_M {s : Bool} {m : ℕ} {A : H} (h : A∈stage s m) :
    ∃ B∈Mset s, dist A B≤radiusOffset (m+1) := by
  obtain ⟨a,ha,hang,hrad⟩ := stage_good h
  refine ⟨MArc s a,⟨a,ha,rfl⟩,sameAngle_near_M (offset_pos _).le hang ?_⟩
  intro p hp
  obtain ⟨h1,h2⟩ := hrad p hp
  exact abs_le.mpr ⟨by linarith [offset_pos (m+1)],by linarith⟩

theorem offset_small {ε : ℝ} (hε : 0<ε) :
    ∃ N : ℕ, ∀ m≥N, radiusOffset (m+1)<ε := by
  obtain ⟨N,hN⟩ := exists_nat_gt (c/ε)
  refine ⟨N,?_⟩
  intro m hm
  have hm0 : 0≤(m:ℝ) := by positivity
  have hm1 : (1:ℝ)≤(m:ℝ)+1 := by linarith
  rw [offset_of_ge hm1]
  apply (div_lt_iff₀ (by positivity : 0<(m:ℝ)+1)).mpr
  have hN' := (div_lt_iff₀ hε).mp hN
  have hmn : (N:ℝ)≤m := by exact_mod_cast hm
  nlinarith

def raw (s : Bool) : Set H := ⋃ m : ℕ,stage s m
def Kside (s : Bool) : Set H := raw s∪Mset s
theorem raw_connected (s : Bool) : IsConnected (raw s) :=
  IsConnected.iUnion_of_chain (stage_connected s) (stage_inter s)
theorem Mset_subset_closure (s : Bool) : Mset s⊆closure (raw s) := by
  rintro A ⟨a,ha,rfl⟩
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := offset_small hε
  let B := AArc s N a
  have hB : B∈stage s N := Or.inl (Or.inl (Or.inl (Or.inl ⟨a,ha,rfl⟩)))
  refine ⟨B,Set.mem_iUnion.mpr ⟨N,hB⟩,?_⟩
  rw [dist_comm]
  have H := sameAngle_near_M (s:=s) (A:=B) (e:=radiusOffset (N+1)) (offset_pos _).le (A_angle s N a)
    (fun p hp => by rw [A_rad hp]; simp [abs_of_nonneg (offset_pos _).le])
  exact H.trans_lt (hN N le_rfl)

theorem Kside_connected (s : Bool) : IsConnected (Kside s) :=
  (raw_connected s).subset_closure subset_union_left (union_subset subset_closure (Mset_subset_closure s))

theorem Kside_closed (s : Bool) : IsClosed (Kside s) := by
  apply isOpen_compl_iff.mp
  apply Metric.isOpen_iff.mpr
  intro A hA
  have hM : A∉Mset s := fun h => hA (Or.inr h)
  obtain ⟨ε,hε,hεM⟩ := Metric.isOpen_iff.mp (Mset_compact s).isClosed.isOpen_compl A hM
  obtain ⟨N,hN⟩ := offset_small (show 0<ε/2 by linarith)
  let T : Set H := ⋃ m∈(Finset.range N : Set ℕ),stage s m
  have hTc : IsCompact T := (Finset.range N).finite_toSet.isCompact_biUnion (fun m _ => stage_compact s m)
  have hT : A∉T := by
    intro h
    obtain ⟨m,h⟩ := mem_iUnion.mp h
    obtain ⟨hm,h⟩ := mem_iUnion.mp h
    exact hA (Or.inl (mem_iUnion.mpr ⟨m,h⟩))
  obtain ⟨d,hd,hdT⟩ := Metric.isOpen_iff.mp hTc.isClosed.isOpen_compl A hT
  refine ⟨min (ε/2) d,lt_min (by linarith) hd,?_⟩
  intro B hB
  have hBA : dist B A<min (ε/2) d := Metric.mem_ball.mp hB
  have hBd := hBA.trans_le (min_le_right _ _)
  have hBe := hBA.trans_le (min_le_left _ _)
  intro h
  rcases h with h|h
  · obtain ⟨m,hm⟩ := mem_iUnion.mp h
    by_cases hmN : m<N
    · exact (hdT (Metric.mem_ball.mpr hBd)) (mem_iUnion.mpr ⟨m,mem_iUnion.mpr ⟨Finset.mem_range.mpr hmN,hm⟩⟩)
    · obtain ⟨C,hC,hBC⟩ := stage_near_M hm
      have hCA : dist C A<ε := by
        have H := dist_triangle C B A
        rw [dist_comm C B] at H
        linarith [hN m (by omega)]
      exact (hεM (Metric.mem_ball.mpr hCA)) hC
  · exact (hεM (Metric.mem_ball.mpr (by linarith))) h

theorem Kside_C (s : Bool) : Kside s⊆Cset := by
  rintro A (h|h)
  · obtain ⟨m,hm⟩ := mem_iUnion.mp h; exact stage_C _ _ hm
  · exact Mset_C s h

theorem Kside_angle_rad {s : Bool} {A : H} (h : A∈Kside s) :
    (∃ a∈Param, angleImage A=circularArc a) ∧
    ∀ p∈A, 1≤rad s p ∧ rad s p≤1+c := by
  rcases h with h|⟨a,ha,rfl⟩
  · obtain ⟨m,hm⟩ := mem_iUnion.mp h
    obtain ⟨a,ha,hang,HR⟩ := stage_good hm
    exact ⟨⟨a,ha,hang⟩,fun p hp => ⟨(HR p hp).1,(HR p hp).2.trans (by linarith [offset_le (m+1)])⟩⟩
  · exact ⟨⟨a,ha,M_angle _ _⟩,fun p hp => by rw [M_rad hp]; exact ⟨le_rfl,by linarith [c_pos]⟩⟩

theorem Kside_compact (s : Bool) : IsCompact (Kside s) := by
  letI : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
  let box : Set P := Icc 0 4 ×ˢ (univ:Set Circle)
  have hbox : IsCompact box := isCompact_Icc.prod isCompact_univ
  apply (NonemptyCompacts.isCompact_subsets_of_isCompact hbox).of_isClosed_subset (Kside_closed s)
  intro A hA p hp
  have H := (Kside_angle_rad hA).2 p hp
  change p.1∈Icc (0:ℝ) 4 ∧ p.2∈(univ:Set Circle)
  refine ⟨⟨?_,?_⟩,mem_univ _⟩
  · cases s <;> simp [rad] at H <;> linarith [H.1,H.2,c_lt]
  · cases s <;> simp [rad] at H <;> linarith [H.1,H.2,c_lt]

/-- Equality with the circle subfamily follows from the angular image and
the fixed radial coordinate, even for arbitrary compact sets. -/
theorem Kside_ring_exact {s : Bool} {A : H} (h : A∈Kside s) (hr : ∀ p∈A, rad s p=1) :
    A∈Mset s := by
  obtain ⟨a,ha,hang⟩ := (Kside_angle_rad h).1
  refine ⟨a,ha,?_⟩
  apply NonemptyCompacts.ext
  ext p
  change p∈MArc s a ↔ p∈A
  constructor
  · intro hp
    have H : p.2∈angleImage (MArc s a) := (angleImage_mem _ _).mpr ⟨p,hp,rfl⟩
    rw [M_angle,←hang] at H
    obtain ⟨q,hq,he⟩ := (angleImage_mem _ _).mp H
    have hq' : q=p := by
      rw [←embed_rad s q,←embed_rad s p,hr q hq,M_rad hp,he]
    simpa [hq'] using hq
  · intro hp
    have H : p.2∈angleImage A := (angleImage_mem _ _).mpr ⟨p,hp,rfl⟩
    rw [hang,← M_angle s a] at H
    obtain ⟨q,hq,he⟩ := (angleImage_mem _ _).mp H
    have hq' : q=p := by
      rw [←embed_rad s q,←embed_rad s p,M_rad hq,hr p hp,he]
    simpa [hq'] using hq

def K : Set H := Kside false ∪ K0 ∪ Kside true
theorem K_compact : IsCompact K := ((Kside_compact false).union K0_compact).union (Kside_compact true)
theorem A0_Kside (s : Bool) : AArc s 0 0∈Kside s := by
  apply Or.inl
  apply mem_iUnion.mpr
  refine ⟨(0:ℕ),?_⟩
  exact Or.inl (Or.inl (Or.inl (Or.inl ⟨0,param0,rfl⟩)))
theorem K_connected : IsConnected K := by
  have H1 : IsConnected (Kside false∪K0) :=
    IsConnected.union ⟨AArc false 0 0,A0_Kside false,Or.inl (bridgeLink_contains false).1⟩ (Kside_connected false) K0_connected
  exact IsConnected.union ⟨AArc true 0 0,Or.inr (Or.inr (bridgeLink_contains true).1),A0_Kside true⟩ H1 (Kside_connected true)
theorem K_C : K⊆Cset := union_subset (union_subset (Kside_C _) K0_C) (Kside_C _)

theorem Mset_subset_K (s : Bool) : Mset s⊆K := by
  intro A h
  cases s
  · exact Or.inl (Or.inl (Or.inr h))
  · exact Or.inr (Or.inr h)

theorem K_split (s : Bool) {A : H} (h : A∈K) : A∈Kside s ∨ A∈K0 ∨ A∈Kside (!s) := by
  cases s <;> simpa [K,or_assoc,or_comm,or_left_comm] using h

theorem K_ring_exact {s : Bool} {A : H} (h : A∈K) (hr : ∀ p∈A, rad s p=1) : A∈Mset s := by
  rcases K_split s h with h|h|h
  · exact Kside_ring_exact h hr
  · obtain ⟨p,hp⟩ := A.nonempty
    linarith [(K0_rad h s p hp).1,hr p hp,c_pos]
  · obtain ⟨p,hp⟩ := A.nonempty
    have H := (Kside_angle_rad h).2 p hp
    rw [rad_other,hr p hp] at H
    linarith [H.2,c_lt]

#print axioms K_compact
#print axioms K_connected
#print axioms K_ring_exact
end
end Spiral
