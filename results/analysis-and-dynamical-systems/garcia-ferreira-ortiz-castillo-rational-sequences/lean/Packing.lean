import Core
namespace RationalSeq
open Set Filter Topology
noncomputable section
def zero : C := fun _=>false
def unit (b : ℕ) : C := fun k=>decide (k=b)
def delay (b : ℕ) (u : C) : C := fun k=>if k<b then false else u (k-b)
def pack (a b c : C) : C := fun k =>
  if k%3=0 then a (k/3) else if k%3=1 then b (k/3) else c (k/3)
lemma pack_a (a b c : C) (k : ℕ) : pack a b c (3*k)=a k := by
  have E1: (3*k)%3=0 := by omega
  have E2: (3*k)/3=k := by omega
  simp [pack,E1,E2]
lemma pack_b (a b c : C) (k : ℕ) : pack a b c (3*k+1)=b k := by
  have E1: (3*k+1)%3=1 := by omega
  have E2: (3*k+1)/3=k := by omega
  simp [pack,E1,E2]
lemma pack_c (a b c : C) (k : ℕ) : pack a b c (3*k+2)=c k := by
  have E1: (3*k+2)%3=2 := by omega
  have E2: (3*k+2)/3=k := by omega
  simp [pack,E1,E2]
lemma pack_inj {a b c d e f : C} (h : pack a b c=pack d e f) :
    a=d ∧ b=e ∧ c=f := by
  refine ⟨funext fun k=>?_,funext fun k=>?_,funext fun k=>?_⟩
  · simpa only [pack_a] using congrFun h (3*k)
  · simpa only [pack_b] using congrFun h (3*k+1)
  · simpa only [pack_c] using congrFun h (3*k+2)
lemma pack_cont : Continuous (fun p : C×C×C => pack p.1 p.2.1 p.2.2) := by
  apply continuous_pi
  intro k
  unfold pack
  split_ifs
  · exact (continuous_apply _).comp continuous_fst
  · exact (continuous_apply _).comp (continuous_fst.comp continuous_snd)
  · exact (continuous_apply _).comp (continuous_snd.comp continuous_snd)
lemma delay_cont (b : ℕ) : Continuous (delay b) := by
  apply continuous_pi
  intro k
  unfold delay
  split_ifs
  · exact continuous_const
  · exact continuous_apply _
lemma delay_apply (b k : ℕ) (u : C) : delay b u (b+k)=u k := by simp [delay,show ¬b+k<b by omega]
lemma delay_inj (b : ℕ) : Function.Injective (delay b) := by
  intro u v h
  funext k
  simpa only [delay_apply] using congrFun h (b+k)
lemma unit_inj : Function.Injective unit := by
  intro b c h
  have H := congrFun h b
  simpa [unit] using H
lemma unit_ne_zero (b : ℕ) : unit b≠zero := by
  intro h
  have H := congrFun h b
  simp [unit,zero] at H
lemma finite_zero : FiniteBits zero := by simp [FiniteBits,zero]
lemma finite_unit (b : ℕ) : FiniteBits (unit b) := by
  simpa [FiniteBits,unit] using (Set.finite_singleton b)
lemma delay_fin (b : ℕ) (u : C) : FiniteBits (delay b u) ↔ FiniteBits u := by
  have E : {k | delay b u k=true} = (b+·) '' {k | u k=true} := by
    ext k
    constructor
    · intro h
      change delay b u k=true at h
      by_cases hk:k<b
      · simp [delay,hk] at h
      · refine ⟨k-b,?_,by dsimp; omega⟩
        simpa [delay,hk] using h
    · rintro ⟨j,hj,rfl⟩
      change delay b u (b+j)=true
      rw [delay_apply]
      exact hj
  unfold FiniteBits
  rw [E]
  exact Set.finite_image_iff (by intro a ha c hc h; dsimp at h; omega)
lemma pack_fin (a b c : C) : FiniteBits (pack a b c) ↔ FiniteBits a ∧ FiniteBits b ∧ FiniteBits c := by
  constructor
  · intro h
    have H0 : {k|a k=true} = (fun k : ℕ=>3*k) ⁻¹' {k | pack a b c k=true} := by ext k; simp [pack_a]
    have H1 : {k|b k=true} = (fun k : ℕ=>3*k+1) ⁻¹' {k | pack a b c k=true} := by ext k; simp [pack_b]
    have H2 : {k|c k=true} = (fun k : ℕ=>3*k+2) ⁻¹' {k | pack a b c k=true} := by ext k; simp [pack_c]
    unfold FiniteBits at h ⊢
    rw [H0,H1,H2]
    exact ⟨h.preimage (by intro i hi j hj h; dsimp at h; omega),
      h.preimage (by intro i hi j hj h; dsimp at h; omega),
      h.preimage (by intro i hi j hj h; dsimp at h; omega)⟩
  · rintro ⟨ha,hb,hc⟩
    apply (((ha.image fun k=>3*k).union (hb.image fun k=>3*k+1)).union
      (hc.image fun k=>3*k+2)).subset
    intro k hk
    have H : k=3*(k/3) + k%3 := by omega
    by_cases h0:k%3=0
    · refine Or.inl (Or.inl ⟨k/3,?_,by dsimp; omega⟩)
      simpa [pack,h0] using hk
    · by_cases h1:k%3=1
      · refine Or.inl (Or.inr ⟨k/3,?_,by dsimp; omega⟩)
        simpa [pack,h0,h1] using hk
      · refine Or.inr ⟨k/3,?_,by dsimp; omega⟩
        simpa [pack,h0,h1] using hk
def rootMap (u : C) : C := pack u zero zero
def branchMap (a : C) (b : ℕ) (u : C) : C := pack a (unit b) (delay b u)
lemma root_cont : Continuous rootMap :=
  pack_cont.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))
lemma branch_cont (a : C) (b : ℕ) : Continuous (branchMap a b) :=
  pack_cont.comp (continuous_const.prodMk (continuous_const.prodMk (delay_cont b)))
lemma root_inj : Function.Injective rootMap :=
  fun _ _ h=>(pack_inj h).1
lemma branch_inj (a : C) (b : ℕ) : Function.Injective (branchMap a b) :=
  fun _ _ h=>delay_inj b (pack_inj h).2.2
lemma root_branch_ne (a u v : C) (b : ℕ) : rootMap u≠branchMap a b v := by
  intro e
  exact unit_ne_zero b (pack_inj e).2.1.symm
lemma branch_ne {a c u v : C} {b k : ℕ} (h : b≠k) : branchMap a b u≠branchMap c k v := by
  intro e
  exact h (unit_inj (pack_inj e).2.1)
lemma root_fin (u : C) : FiniteBits (rootMap u) ↔ FiniteBits u := by
  simp [rootMap,pack_fin,finite_zero]
lemma branch_fin (a u : C) (b : ℕ) (ha : FiniteBits a) :
    FiniteBits (branchMap a b u) ↔ FiniteBits u := by
  simp [branchMap,pack_fin,finite_unit,ha,delay_fin]
lemma pack_cyl {a b c a' b' c' : C} {d : ℕ}
    (ha : a ∈ PiNat.cylinder a' d) (hb : b∈PiNat.cylinder b' d) (hc:c∈PiNat.cylinder c' d) :
    pack a b c ∈ PiNat.cylinder (pack a' b' c') d := by
  intro k hk
  unfold pack
  have h : k/3<d := by omega
  split_ifs
  · exact ha _ h
  · exact hb _ h
  · exact hc _ h
lemma branch_cyl {a u v : C} {b d : ℕ} (hb:d≤b) (ha:a∈PiNat.cylinder v d) :
    branchMap a b u ∈ PiNat.cylinder (rootMap v) d := by
  apply pack_cyl ha
  · intro i hi
    simp [unit,zero,show i≠b by omega]
  · intro i hi
    simp [delay,zero,show i<b by omega]

lemma deriv_image {Y : Type*} [TopologicalSpace Y] {f : C→Y} (hf : IsClosedEmbedding f) (S : Set C) :
    derivedSet (f '' S) = f '' derivedSet S := by
  apply le_antisymm
  · intro y hy
    have H := derivedSet_subset_closure _ hy
    rw [hf.closure_image_eq] at H
    obtain ⟨x,_,rfl⟩ := H
    refine ⟨x,?_ ,rfl⟩
    rw [mem_derivedSet,accPt_principal_iff_clusterPt,←mem_closure_iff_clusterPt]
    rw [mem_derivedSet,accPt_principal_iff_clusterPt,←mem_closure_iff_clusterPt,
      ←image_singleton,←Set.image_sdiff hf.injective,hf.closure_image_eq] at hy
    obtain ⟨v,hv,he⟩ := hy
    exact (hf.injective he) ▸ hv
  · exact hf.continuous.image_derivedSet hf.injective
lemma root_deriv (S : Set C) : derivedSet (rootMap '' S) = rootMap '' derivedSet S :=
  deriv_image (root_cont.isClosedEmbedding root_inj) _
lemma branch_deriv (a : C) (b : ℕ) (S : Set C) :
    derivedSet (branchMap a b '' S)=branchMap a b '' derivedSet S :=
  deriv_image ((branch_cont a b).isClosedEmbedding (branch_inj a b)) _
end
end RationalSeq
