import Spectral
open scoped BigOperators
open Set
namespace Borsuk8

theorem sq_coord_le (A B : Mat) (i j : I) : Complex.normSq (A i j-B i j) ≤ sq A B := by
  unfold sq
  have h1 := Finset.single_le_sum (f := fun k => Complex.normSq (A i k-B i k))
    (fun k _ => Complex.normSq_nonneg _) (Finset.mem_univ j)
  have h2 := Finset.single_le_sum (f := fun k => ∑ l, Complex.normSq (A k l-B k l))
    (fun k _ => Finset.sum_nonneg (fun l _ => Complex.normSq_nonneg _)) (Finset.mem_univ i)
  exact h1.trans h2

theorem sq_cont_left (B : Mat) : Continuous (fun A => sq A B) :=
  sq_cont.comp (continuous_id.prodMk continuous_const)
theorem sq_cont_right (A : Mat) : Continuous (fun B => sq A B) :=
  sq_cont.comp (continuous_const.prodMk continuous_id)
theorem sqN_cont : Continuous sqN := sq_cont_left 0

theorem closure_bound {S : Set Mat} {d : ℝ} (h : sqBound S d) : sqBound (closure S) d := by
  have h1 : ∀ A ∈ S, ∀ B ∈ closure S, sq A B ≤ d := by
    intro A hA B hB
    exact (closure_minimal (s := S) (t := {B | sq A B ≤ d})
      (fun C hC => h A hA C hC) (isClosed_le (sq_cont_right A) continuous_const)) hB
  intro A hA B hB
  exact (closure_minimal (s := S) (t := {A | sq A B ≤ d})
    (fun C hC => h1 C hC B hB) (isClosed_le (sq_cont_left B) continuous_const)) hA

theorem compact_of_closed_bound {S : Set Mat} (hclosed : IsClosed S)
    {d : ℝ} (hd : sqBound S d) : IsCompact S := by
  rcases S.eq_empty_or_nonempty with h | ⟨A,hA⟩
  · rw [h]; exact isCompact_empty
  · have hdn : 0 ≤ d := (sq_nonneg A A).trans (hd A hA A hA)
    apply (isCompact_univ_pi (fun i : I => isCompact_univ_pi (fun j : I =>
      isCompact_closedBall (A i j) (Real.sqrt d)))).of_isClosed_subset hclosed
    intro B hB i _ j _
    have h1 := (sq_coord_le B A i j).trans (hd B hB A hA)
    rw [Complex.normSq_eq_norm_sq] at h1
    have hh : ‖B i j-A i j‖ ≤ Real.sqrt d := by
      nlinarith [Real.sq_sqrt hdn, Real.sqrt_nonneg d, norm_nonneg (B i j-A i j)]
    simpa [Metric.mem_closedBall, dist_eq_norm] using hh

theorem invariant_closure {S : Set Mat} (h : Invariant S) : Invariant (closure S) := by
  intro A hA U hU
  have cont : Continuous (uact U) := by unfold uact; fun_prop
  have hs : S ⊆ (uact U) ⁻¹' (closure S) := fun B hB => subset_closure (h B hB U hU)
  exact (closure_minimal hs (isClosed_closure.preimage cont)) hA

theorem compact_strict {S : Set Mat} (hS : IsCompact S) {d : ℝ}
    (h : ∀ A ∈ S, ∀ B ∈ S, sq A B < d) : ∃ r < d, sqBound S r := by
  rcases S.eq_empty_or_nonempty with hE | hN
  · exact ⟨d-1, by linarith, fun A hA => by simp [hE] at hA⟩
  · obtain ⟨p,hp,hm⟩ := (hS.prod hS).exists_isMaxOn (hN.prod hN) sq_cont.continuousOn
    exact ⟨sq p.1 p.2, h p.1 hp.1 p.2 hp.2,
      fun A hA B hB => hm (show (A,B) ∈ S ×ˢ S from ⟨hA,hB⟩)⟩

theorem Sorted_closed : IsClosed {a : Spec | Sorted a} := by
  have h0 : IsClosed {a : Spec | a 1 ≤ a 0} := isClosed_le (by fun_prop) (by fun_prop)
  have h1 : IsClosed {a : Spec | a 2 ≤ a 1} := isClosed_le (by fun_prop) (by fun_prop)
  have h2 : IsClosed {a : Spec | a 0+a 1+a 2=0} := isClosed_eq (by fun_prop) continuous_const
  exact h0.inter (h1.inter h2)

noncomputable def Lparams (S : Set Mat) (D : Set Vec) (k : I) : Set (Spec × Mat) :=
  {p | Sorted p.1 ∧ Frame p.2 ∧ sp p.1 p.2 ∈ S ∧ p.2 k ∈ D}

noncomputable def Lift (S : Set Mat) (D : Set Vec) (k : I) : Set Mat :=
  (fun p : Spec × Mat => sp p.1 p.2) '' Lparams S D k

theorem Lparams_compact {S : Set Mat} {C : Set Vec} (hS : IsCompact S) (hC : IsClosed C) (k : I) :
    IsCompact (Lparams S C k) := by
  have hf : Continuous (fun p : Spec × Mat => p.2 k) := by fun_prop
  have hc : IsClosed (Lparams S C k) := by
    exact (Sorted_closed.preimage continuous_fst).inter
      ((frame_closed.preimage continuous_snd).inter
        ((hS.isClosed.preimage sp_cont).inter (hC.preimage hf)))
  obtain ⟨R,hR⟩ := (hS.image sqN_cont).bddAbove
  let L : ℝ := |R|+1
  apply ((isCompact_univ_pi (fun i : I => isCompact_Icc (a := -L) (b := L))).prod frame_compact).of_isClosed_subset hc
  intro p hp
  rcases hp with ⟨ha,hU,hA,hD⟩
  refine ⟨?_,hU⟩
  intro i _
  have hq : energy p.1 ≤ R := by
    rw [← sp_norm _ hU]
    exact hR ⟨sp p.1 p.2,hA,rfl⟩
  have hi := Finset.single_le_sum (f := fun j => (p.1 j)^2)
    (fun j _ => _root_.sq_nonneg _) (Finset.mem_univ i)
  change (p.1 i)^2 ≤ energy p.1 at hi
  have hi' := hi.trans hq
  have hr := le_abs_self R
  have hL : 0 ≤ L := by unfold L; positivity
  have hL' : 1 + R ≤ L := by unfold L; linarith
  constructor <;> nlinarith [abs_nonneg R]

theorem Lift_compact {S : Set Mat} {C : Set Vec} (hS : IsCompact S) (hC : IsClosed C) (k : I) :
    IsCompact (Lift S C k) := (Lparams_compact hS hC k).image sp_cont

theorem Lift_subset {S : Set Mat} {C : Set Vec} (k : I) : Lift S C k ⊆ S := by
  rintro A ⟨p,hp,rfl⟩
  exact hp.2.2.1

def Cap (c : Vec) (T : ℝ) : Set Vec := {u | unit u ∧ T ≤ ov u c}

theorem Cap_closed (c : Vec) (T : ℝ) : IsClosed (Cap c T) :=
  unit_closed.inter (isClosed_le continuous_const (ov_cont.comp (continuous_id.prodMk continuous_const)))

def NineCaps (T : ℝ) : Prop :=
  ∃ c : Fin 9 → Vec, (∀ i, unit (c i)) ∧ ∀ u, unit u → ∃ i, u ∈ Cap (c i) T

-- R23 Proposition 5 and Lemma 4 respectively; CapOverlap is proved independently in CapOverlap.lean.
def PriorCaps : Prop := NineCaps (21/40)
def CapOverlap : Prop := ∀ u v c, unit u → unit v → unit c →
    (21/40 : ℝ) ≤ ov u c → (21/40 : ℝ) ≤ ov v c → (1/400 : ℝ) ≤ ov u v

def PriorLower : Prop := ¬ SmallCover X 8 2

theorem cap_lift_covers (spectral : SpectralTheorem) {S : Set Mat} (hV : S ⊆ V)
    {T : ℝ} {c : Fin 9 → Vec} (hc : ∀ u, unit u → ∃ i, u ∈ Cap (c i) T) (k : I) :
    S ⊆ ⋃ i, Lift S (Cap (c i) T) k := by
  intro A hA
  obtain ⟨a,ha,U,hU,rfl⟩ := spectral A (hV hA)
  obtain ⟨i,hi⟩ := hc (U k) (frame_unit hU k)
  exact mem_iUnion.mpr ⟨i,⟨(a,U),⟨ha,hU,hA,hi⟩,rfl⟩⟩

theorem cover_subset {S T : Set Mat} {n : ℕ} {d : ℝ}
    (h : S ⊆ T) (hc : SmallCover T n d) : SmallCover S n d := by
  obtain ⟨C,hC,hb⟩ := hc
  exact ⟨C,h.trans hC,hb⟩

theorem cover_partition {S : Set Mat} {n : ℕ} {d : ℝ} (h : SmallCover S n d) :
    ∃ C : Fin n → Set Mat, (⋃ i,C i) = S ∧
      (∀ i j, i ≠ j → Disjoint (C i) (C j)) ∧ ∀ i, ∃ r < d, sqBound (C i) r := by
  classical
  obtain ⟨C,hC,hb⟩ := h
  let F : S → Fin n := fun x => Classical.choose (mem_iUnion.mp (hC x.2))
  have hF (x : S) : x.1 ∈ C (F x) := Classical.choose_spec (mem_iUnion.mp (hC x.2))
  let D : Fin n → Set Mat := fun i => {x | ∃ h : x ∈ S, F ⟨x,h⟩ = i}
  refine ⟨D,?_,?_,?_⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨i,hx⟩ := mem_iUnion.mp hx
      exact hx.choose
    · intro hx
      exact mem_iUnion.mpr ⟨F ⟨x,hx⟩,⟨hx,rfl⟩⟩
  · intro i j hij
    apply Set.disjoint_left.mpr
    rintro x ⟨hx,hi⟩ ⟨hy,hj⟩
    exact hij (hi.symm.trans hj)
  · intro i
    obtain ⟨r,hr,hri⟩ := hb i
    refine ⟨r,hr,?_⟩
    intro A hA B hB
    obtain ⟨ha,hia⟩ := hA
    obtain ⟨hb,hib⟩ := hB
    exact hri A (hia ▸ hF ⟨A,ha⟩) B (hib ▸ hF ⟨B,hb⟩)

end Borsuk8
