import AssembleCont
import Reduce
import Count
namespace RationalSeq
open Set Filter Topology
noncomputable section
lemma p3_codes {Y : Type*} [TopologicalSpace Y] [PerfectlyNormalSpace Y]
    (H : Covering Y) (e : ℕ≃Marker.Row) (S : Set Y) (hS : P3 S) :
    ∃ (x : Y→Arr) (z : ℕ→Y→C), Continuous x ∧ (∀ j, Continuous (z j)) ∧
      (∀ y, EmptyRows (x y) ↔ y∉S) ∧
      (∀ y, (∃ j, ¬FiniteBits (z j y)) ↔ y∉S) ∧
      (∀ y j k, ¬FiniteBits (z j y) → ¬FiniteBits (z k y) → j=k) := by
  obtain ⟨F,hF,rfl⟩ := hS
  let G (i : ℕ) := ⋂ j, (F i j)ᶜ
  have hG (i : ℕ) : IsGδ (G i) := IsGδ.iInter_of_isOpen fun j=>(hF i j).isOpen_compl
  have eq (y : Y) : (∃ i,y∈G i) ↔ y∉⋂ i,⋃ j,F i j := by simp [G]
  obtain ⟨x,hx,h⟩ := emptyRows_reduction H G hG e
  obtain ⟨z,hz,hz',hu⟩ := controls_reduce H G hG e
  exact ⟨x,z,hx,hz,fun y=>(h y).trans (eq y),fun y=>(hz' y).trans (eq y),hu⟩

/-- Entire lower bound for the actual hyperspace, on a source with a countable
    clopen exhaustion of every open set. -/
theorem reduction {Y : Type*} [TopologicalSpace Y] [PerfectlyNormalSpace Y]
    (H : Covering Y) (e : ℕ≃Marker.Row) {n : ℕ} (hn:0<n) (S : Set Y) (hS : D2 n S) :
    ∃ f : Y→K C, Continuous f ∧ f ⁻¹' A n FBits = S := by
  classical
  obtain ⟨U,hm,hU,rfl⟩ := hS
  choose x z hx hz he ha hu using fun i=>p3_codes H e (U i) (hU i)
  let group (b : ℕ) := (pairE b).1
  let slot (b : ℕ) := (pairE b).2
  let xs (b : ℕ) (y : Y) : Arr := if group b<n then x (2*group b) y else allGood
  let zs (b : ℕ) (y : Y) : C :=
    if group b=0 ∨ 2*n≤group b then zero
    else if group b<n then z (2*group b-1) (slot b) y
    else z (2*n-1) (slot b) y
  have hxs (b : ℕ) : Continuous (xs b) := by
    unfold xs
    split_ifs
    · exact hx _
    · exact continuous_const
  have hzs (b : ℕ) : Continuous (zs b) := by
    unfold zs
    split_ifs
    · exact continuous_const
    · exact hz _ _
    · exact hz _ _
  refine ⟨fun y=>assemble (x 0 y) (fun b=>xs b y) (fun b=>zs b y),
    assemble_cont (x 0) xs zs (hx 0) hxs hzs,?_⟩
  ext y
  let B := active (fun b=>zs b y)
  let D : Set (Option ℕ) := insert none (Option.some '' B)
  let g : Option ℕ→ℕ := fun o=>o.elim 0 group
  have bpos (b : ℕ) (hb : b∈B) : 0<group b ∧ group b<2*n := by
    change ¬FiniteBits (zs b y) at hb
    by_contra h
    have H0 : group b=0 ∨ 2*n≤group b := by omega
    exact hb (by simp [zs,H0,finite_zero])
  have bsmall (b : ℕ) (hp:0<group b) (h:group b<n) :
      b∈B ↔ ¬FiniteBits (z (2*group b-1) (slot b) y) := by
    change ¬FiniteBits (zs b y) ↔ _
    simp [zs,h,show group b≠0 by omega,show ¬2*n≤group b by omega]
  have blarge (b : ℕ) (h:n≤group b) (ht:group b<2*n) :
      b∈B ↔ ¬FiniteBits (z (2*n-1) (slot b) y) := by
    change ¬FiniteBits (zs b y) ↔ _
    simp [zs,show group b≠0 by omega,show ¬2*n≤group b by omega,show ¬group b<n by omega]
  have mk_group (j k : ℕ) : group (pairE.symm (j,k))=j := by simp [group]
  have mk_slot (j k : ℕ) : slot (pairE.symm (j,k))=k := by simp [slot]
  have small_active (j : ℕ) (hj:0<j) (hjn:j<n) :
      (∃ b∈B,group b=j) ↔ y∉U (2*j-1) := by
    constructor
    · rintro ⟨b,hb,eg⟩
      have hh := (bsmall b (by omega) (by omega)).mp hb
      rw [eg] at hh
      exact (ha _ y).mp ⟨_,hh⟩
    · intro hy
      obtain ⟨k,hk⟩ := (ha (2*j-1) y).mpr hy
      refine ⟨pairE.symm (j,k),?_,mk_group j k⟩
      apply (bsmall _ (by rwa [mk_group]) (by rwa [mk_group])).mpr
      rwa [mk_group,mk_slot]
  have extra_active (j : ℕ) (hj:n≤j) (hjn:j<2*n) :
      (∃ b∈B,group b=j) ↔ y∉U (2*n-1) := by
    constructor
    · rintro ⟨b,hb,eg⟩
      exact (ha _ y).mp ⟨_,(blarge b (by omega) (by omega)).mp hb⟩
    · intro hy
      obtain ⟨k,hk⟩ := (ha (2*n-1) y).mpr hy
      refine ⟨pairE.symm (j,k),?_,mk_group j k⟩
      apply (blarge _ (by rwa [mk_group]) (by rwa [mk_group])).mpr
      rwa [mk_slot]
  have binj : InjOn group B := by
    intro b hb c hc eq
    have H1 := bpos b hb
    have H2 := bpos c hc
    have hs : slot b=slot c := by
      by_cases h:group b<n
      · have hb' := (bsmall b H1.1 h).mp hb
        have hc' := (bsmall c H2.1 (by omega)).mp hc
        rw [←eq] at hc'
        exact hu _ y _ _ hb' hc'
      · exact hu _ y _ _ ((blarge b (by omega) H1.2).mp hb) ((blarge c (by omega) H2.2).mp hc)
    exact pairE.injective (Prod.ext eq hs)
  have ginj : InjOn g D := by
    rintro a ha c hc he'
    rcases (show a=none ∨ a∈Option.some '' B by exact ha) with rfl|⟨b,hb,rfl⟩
    · rcases (show c=none ∨ c∈Option.some '' B by exact hc) with rfl|⟨b,hb,rfl⟩
      · rfl
      · exact False.elim ((Nat.ne_of_gt (bpos b hb).1) he'.symm)
    · rcases (show c=none ∨ c∈Option.some '' B by exact hc) with rfl|⟨c,hcB,rfl⟩
      · exact False.elim ((Nat.ne_of_gt (bpos b hb).1) he')
      · exact congrArg Option.some (binj hb hcB he')
  have gbound : ∀ a∈D,g a<2*n := by
    intro a ha'
    rcases (show a=none ∨ a∈Option.some '' B by exact ha') with rfl|⟨b,hb,rfl⟩
    · change 0<2*n
      omega
    · exact (bpos b hb).2
  have h0 : 0∈g '' D := ⟨none,by simp [D],rfl⟩
  have hextra : ∀ j,n≤j→j<2*n→(j∈g '' D ↔ y∉U (2*n-1)) := by
    intro j hj hjn
    rw [←extra_active j hj hjn]
    constructor
    · rintro ⟨a,ha',rfl⟩
      rcases (show a=none ∨ a∈Option.some '' B by exact ha') with rfl|⟨b,hb,rfl⟩
      · change n≤0 at hj
        omega
      · exact ⟨b,hb,rfl⟩
    · rintro ⟨b,hb,rfl⟩
      exact ⟨some b,Or.inr ⟨b,hb,rfl⟩,rfl⟩
  have cnt := countGate hn (fun i=>y∈U i) g ginj gbound hextra h0
  have someinj : Function.Injective (Option.some : ℕ→Option ℕ) := fun _ _ h=>Option.some.inj h
  have finB : B.Finite :=
    (Set.finite_image_iff someinj.injOn).mp (cnt.1.subset (by intro a ha'; exact Or.inr ha'))
  have Dcard : D.ncard=B.ncard+1 := by
    change (insert none (Option.some '' B)).ncard=B.ncard+1
    rw [Set.ncard_insert_of_notMem (by rintro ⟨b,hb,h⟩; cases h) (finB.image _),
      Set.ncard_image_of_injective _ someinj]
  rw [Dcard] at cnt
  have good :
      (∀ b∈B, EmptyRows (xs b y)) ↔ ∀ j,0<j→j<n→y∉U (2*j-1)→y∉U (2*j) := by
    constructor
    · intro h j hj hjn hU
      obtain ⟨b,hb,eg⟩ := (small_active j hj hjn).mpr hU
      have E := h b hb
      simp only [xs,eg,if_pos hjn] at E
      exact (he _ y).mp E
    · intro h b hb
      have hp := bpos b hb
      change EmptyRows (if group b<n then x (2*group b) y else allGood)
      by_cases hv:group b<n
      · rw [if_pos hv]
        exact (he _ y).mpr (h _ hp.1 hv ((small_active _ hp.1 hv).mp ⟨b,hb,rfl⟩))
      · rw [if_neg hv]
        exact allGood_emptyRows
  change assemble (x 0 y) (fun b=>xs b y) (fun b=>zs b y) ∈ A n FBits ↔ y∈⋃ j<n,U (2*j+1) \ U (2*j)
  rw [assemble_mem_iff]
  change (B.Finite ∧ B.ncard+1≤n ∧ EmptyRows (x 0 y) ∧ ∀ b∈B,EmptyRows (xs b y)) ↔ _
  rw [cnt.2,he,good]
  simp only [mem_iUnion,mem_diff,exists_prop]
  exact ⟨fun a=>(alternatingGate hn (fun i=>y∈U i) (fun _ _ h hu=>hm h hu)).mp a.2,
    fun a=>⟨finB,(alternatingGate hn (fun i=>y∈U i) (fun _ _ h hu=>hm h hu)).mpr a⟩⟩
end
end RationalSeq
