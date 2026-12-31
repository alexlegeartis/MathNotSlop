import NormCore

noncomputable section
namespace MaximalNorm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Op (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] E

def FinRank (P : Op E) : Prop := FiniteDimensional ℝ P.toLinearMap.range
def Idempotent (P : Op E) : Prop := ∀ x, P (P x) = P x
def Commutes (G : Set (Op E)) (P : Op E) : Prop :=
  ∀ g ∈ G, ∀ x, P (g x) = g (P x)
def Invariant (G : Set (Op E)) (V : Submodule ℝ E) : Prop :=
  ∀ g ∈ G, ∀ x ∈ V, g x ∈ V

lemma finRank_zero : FinRank (0 : Op E) := by
  change FiniteDimensional ℝ (LinearMap.range (0 : E →ₗ[ℝ] E))
  rw [LinearMap.range_zero]
  infer_instance

lemma finRank_add (P Q : Op E) (hP : FinRank P) (hQ : FinRank Q) : FinRank (P+Q) := by
  letI : FiniteDimensional ℝ P.toLinearMap.range := hP
  letI : FiniteDimensional ℝ Q.toLinearMap.range := hQ
  change FiniteDimensional ℝ (P.toLinearMap + Q.toLinearMap).range
  exact FiniteDimensional.of_injective
    (Submodule.inclusion (LinearMap.range_add_le P.toLinearMap Q.toLinearMap))
    (Submodule.inclusion_injective _)

structure Accumulator (G : Set (Op E)) where
  P : Op E
  fin : FinRank P
  idem : Idempotent P
  comm : Commutes G P

structure Extension {G : Set (Op E)} (a : Accumulator G) where
  Q : Op E
  fin : FinRank Q
  idem : Idempotent Q
  nz : Q ≠ 0
  comm : Commutes G Q
  pq : ∀ x, a.P (Q x) = 0
  qp : ∀ x, Q (a.P x) = 0

def Accumulator.empty (G : Set (Op E)) : Accumulator G :=
  ⟨0,finRank_zero,by simp [Idempotent],by simp [Commutes]⟩

def Accumulator.extend {G : Set (Op E)} (a : Accumulator G) (q : Extension a) :
    Accumulator G where
  P := a.P + q.Q
  fin := finRank_add _ _ a.fin q.fin
  idem := by
    intro x
    simp only [ContinuousLinearMap.add_apply,map_add,q.pq,q.qp,add_zero,zero_add]
    rw [a.idem x, q.idem x]
  comm := by
    intro g hg x
    simp only [ContinuousLinearMap.add_apply,a.comm g hg,q.comm g hg,map_add]

/-- From FR Proposition 3.2 applied to a compact isometry action on a nonzero invariant
closed subspace: a nonzero finite-dimensional invariant subspace exists inside it. -/
def FiniteInvariantLaw (G : Set (Op E)) : Prop :=
  ∀ U : Submodule ℝ E, IsClosed (U : Set E) → U ≠ ⊥ → Invariant G U →
    ∃ V : Submodule ℝ E, V ≤ U ∧ V ≠ ⊥ ∧ FiniteDimensional ℝ V ∧ Invariant G V

/-- Bounded projection onto an invariant finite-dimensional subspace, averaged over
the compact group using normalized Haar measure (standard projection averaging). -/
def HaarProjectionLaw (G : Set (Op E)) : Prop :=
  ∀ V : Submodule ℝ E, FiniteDimensional ℝ V → Invariant G V →
    ∃ R : Op E, Commutes G R ∧ R.toLinearMap.range = V ∧ ∀ x ∈ V, R x = x

lemma ker_invariant {G : Set (Op E)} (a : Accumulator G) :
    Invariant G a.P.toLinearMap.ker := by
  intro g hg x hx
  have hx' : a.P x = 0 := hx
  change a.P (g x) = 0
  rw [a.comm g hg,hx',map_zero]

lemma ker_nonzero {G : Set (Op E)} (a : Accumulator G)
    (hinf : ¬FiniteDimensional ℝ E) : a.P.toLinearMap.ker ≠ ⊥ := by
  intro h
  letI : FiniteDimensional ℝ a.P.toLinearMap.range := a.fin
  apply hinf
  apply FiniteDimensional.of_injective a.P.toLinearMap.rangeRestrict
  intro x y heq
  have heq' : a.P x = a.P y := congrArg Subtype.val heq
  have hxy : x-y ∈ a.P.toLinearMap.ker := by
    change a.P (x-y) = 0
    simp [heq']
  rw [h] at hxy
  exact sub_eq_zero.mp (by simpa using hxy)

lemma extension_exists {G : Set (Op E)} (a : Accumulator G)
    (hinf : ¬FiniteDimensional ℝ E)
    (hv : FiniteInvariantLaw G) (hp : HaarProjectionLaw G) :
    Nonempty (Extension a) := by
  have hclosed : IsClosed (a.P.toLinearMap.ker : Set E) :=
    isClosed_eq a.P.continuous continuous_const
  obtain ⟨V,hVle,hVnz,hVfin,hVinv⟩ := hv _ hclosed (ker_nonzero a hinf) (ker_invariant a)
  obtain ⟨R,hRcomm,hRrange,hRfix⟩ := hp V hVfin hVinv
  let Q : Op E := R.comp (ContinuousLinearMap.id ℝ E - a.P)
  have hQ (x : E) : Q x = R (x-a.P x) := rfl
  have hRV (x : E) : R x ∈ V := by
    rw [← hRrange]
    exact ⟨x,rfl⟩
  have hQV (x : E) : Q x ∈ V := by rw [hQ]; exact hRV _
  have hpq (x : E) : a.P (Q x) = 0 := hVle (hQV x)
  have hqp (x : E) : Q (a.P x) = 0 := by rw [hQ,a.idem x,sub_self,map_zero]
  have hQfix (x : E) (hx : x ∈ V) : Q x = x := by
    have hh : a.P x = 0 := hVle hx
    rw [hQ,hh,sub_zero,hRfix x hx]
  have hQrange : Q.toLinearMap.range = V := by
    apply le_antisymm
    · rintro x ⟨y,rfl⟩
      exact hQV y
    · intro x hx
      exact ⟨x,hQfix x hx⟩
  have hQnz : Q ≠ 0 := by
    intro h
    apply hVnz
    rw [← hQrange,h]
    exact LinearMap.range_zero
  have hQcomm : Commutes G Q := by
    intro g hg x
    rw [hQ,hQ,a.comm g hg,← map_sub, hRcomm g hg]
  exact ⟨⟨Q, (by unfold FinRank; rw [hQrange]; exact hVfin), fun x => hQfix _ (hQV x), hQnz, hQcomm,hpq,hqp⟩⟩

def advance {G : Set (Op E)} (H : ∀ a : Accumulator G, Nonempty (Extension a))
    (a : Accumulator G) : Extension a := Classical.choice (H a)

def accumulators {G : Set (Op E)} (H : ∀ a : Accumulator G, Nonempty (Extension a)) :
    ℕ → Accumulator G
  | 0 => Accumulator.empty G
  | n+1 => (accumulators H n).extend (advance H (accumulators H n))

def successive {G : Set (Op E)} (H : ∀ a : Accumulator G, Nonempty (Extension a))
    (n : ℕ) : Extension (accumulators H n) := advance H (accumulators H n)

lemma accumulator_next {G : Set (Op E)} (H : ∀ a : Accumulator G, Nonempty (Extension a))
    (n : ℕ) : (accumulators H (n+1)).P = (accumulators H n).P + (successive H n).Q := rfl

lemma accumulator_fixes {G : Set (Op E)} (H : ∀ a : Accumulator G, Nonempty (Extension a))
    (i j : ℕ) (hij : i < j) (x : E) :
    (accumulators H j).P ((successive H i).Q x) = (successive H i).Q x := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [accumulator_next, ContinuousLinearMap.add_apply]
    by_cases h : i = j
    · subst j
      rw [(successive H i).pq,(successive H i).idem,zero_add]
    · have hlt : i < j := by omega
      have hh := ih hlt
      rw [hh]
      have hzero : (successive H j).Q ((successive H i).Q x) = 0 := by
        rw [← hh]
        exact (successive H j).qp _
      rw [hzero, add_zero]

lemma successive_zero_of_lt {G : Set (Op E)} (H : ∀ a : Accumulator G, Nonempty (Extension a))
    (i j : ℕ) (hij : i < j) (x : E) :
    (successive H j).Q ((successive H i).Q x) = 0 := by
  have hh := accumulator_fixes H i j hij x
  rw [← hh]
  exact (successive H j).qp _

lemma reflection_separated {G : Set (Op E)} (H : ∀ a : Accumulator G, Nonempty (Extension a))
    (i j : ℕ) (hij : i < j) :
    2 ≤ ‖reflection (successive H i).Q - reflection (successive H j).Q‖ := by
  have he : ∃ x : E, (successive H i).Q x ≠ 0 := by
    by_contra! h
    apply (successive H i).nz
    ext x
    exact h x
  obtain ⟨x,hx⟩ := he
  let y := (successive H i).Q x
  have hy : 0 < ‖y‖ := norm_pos_iff.mpr hx
  have hi : (successive H i).Q y = y := (successive H i).idem x
  have hj : (successive H j).Q y = 0 := successive_zero_of_lt H i j hij x
  have hh := (reflection (successive H i).Q - reflection (successive H j).Q).le_opNorm y
  have heq : (reflection (successive H i).Q - reflection (successive H j).Q) y =
      (-2 : ℝ) • y := by
    simp only [ContinuousLinearMap.sub_apply,refl_apply,hi,hj,smul_zero,sub_zero]
    module
  rw [heq,norm_smul,Real.norm_eq_abs,abs_neg] at hh
  norm_num at hh
  exact le_of_mul_le_mul_right hh hy

lemma separated_not_compact {M : Type*} [MetricSpace M] {S : Set M}
    (hc : IsCompact S) (f : ℕ → M) (hS : ∀ n, f n ∈ S)
    (hsep : ∀ i j, i < j → (2:ℝ) ≤ dist (f i) (f j)) : False := by
  obtain ⟨a,ha,φ,hφ,hlim⟩ := hc.isSeqCompact (fun n => hS n)
  have hh := (Metric.tendsto_atTop.mp hlim) 1 zero_lt_one
  obtain ⟨N,hN⟩ := hh
  have h1 := hN N le_rfl
  have h2 := hN (N+1) (by omega)
  have h3 := hsep (φ N) (φ (N+1)) (hφ (by omega))
  change dist (f (φ N)) a < 1 at h1
  change dist (f (φ (N+1))) a < 1 at h2
  have ht := dist_triangle (f (φ N)) a (f (φ (N+1)))
  rw [dist_comm a] at ht
  linarith

theorem compact_not_maximal (p : EqNorm E) (hc : IsCompact (Isometries p))
    (hinf : ¬FiniteDimensional ℝ E) (hv : FiniteInvariantLaw (Isometries p))
    (hp : HaarProjectionLaw (Isometries p)) :
    ∃ r : EqNorm E, Isometries p ⊂ Isometries r := by
  let H := fun a : Accumulator (Isometries p) => extension_exists a hinf hv hp
  have houtside : ∃ i : ℕ, reflection (successive H i).Q ∉ Isometries p := by
    by_contra! h
    apply separated_not_compact hc (fun i => reflection (successive H i).Q) h
    intro i j hij
    rw [dist_eq_norm]
    exact reflection_separated H i j hij
  obtain ⟨i,hi⟩ := houtside
  let r := reflection (successive H i).Q
  let s := symmetrized p r
  refine ⟨s, Set.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩⟩
  · exact symmetrized_contains p r
      (fun g hg x => refl_commute _ g ((successive H i).comm g hg) x)
  · intro h
    apply hi
    have hr : r ∈ Isometries s := involution_mem_symmetrized p r (refl_involutive _ (successive H i).idem)
    exact Eq.mpr (congrArg (fun S : Set (Op E) => r ∈ S) h) hr

end MaximalNorm

