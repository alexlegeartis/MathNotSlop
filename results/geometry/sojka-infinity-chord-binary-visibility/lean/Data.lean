import Extremes
open Set Metric
open scoped RealInnerProductSpace
namespace SOJ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {P Q : Type*} [Finite P] [Finite Q]

structure Body (K : Set E) : Prop where
  compact : IsCompact K
  convex : Convex ℝ K
  full : (interior K).Nonempty

structure Data (E P Q : Type*) where
  p : P → E
  q : Q → E
  U : P → Set E
  I : Q → Set E

def Realizes (D : Data E P Q) (K : Set E) : Prop :=
  Body K ∧ (∀ i, D.p i ∈ interior K ∧ K ∪ reflect (D.p i) K = D.U i) ∧
  (∀ j, D.q j ∈ interior K ∧ K ∩ reflect (D.q j) K = D.I j)

def Consistent (D : Data E P Q) : Prop := ∃ K, Realizes D K

def measured (p : P → E) (q : Q → E) (K : Set E) : Data E P Q :=
  ⟨p,q,fun i=>K∪reflect (p i) K,fun j=>K∩reflect (q j) K⟩

theorem measured_consistent (p : P → E) (q : Q → E) {K : Set E}
    (hK : Body K) (hp : ∀ i, p i ∈ interior K) (hq : ∀ j, q j ∈ interior K) :
    Consistent (measured p q K) :=
  ⟨K,hK,fun i=>⟨hp i,rfl⟩,fun j=>⟨hq j,rfl⟩⟩

theorem reflect_mem (p x : E) (K : Set E) :
    (p+p-x) ∈ reflect p K ↔ x ∈ K := by
  change p+p-(p+p-x) ∈ K ↔ x ∈ K
  rw [sub_sub_cancel]

theorem reflect_symm_union (p : E) (K : Set E) : reflect p (K ∪ reflect p K) = K ∪ reflect p K := by
  ext x
  change ((p+p-x) ∈ K ∨ (p+p-x) ∈ reflect p K) ↔ x ∈ K ∨ x ∈ reflect p K
  rw [reflect_mem]
  exact or_comm

theorem reflect_symm_inter (p : E) (K : Set E) : reflect p (K ∩ reflect p K) = K ∩ reflect p K := by
  ext x
  change ((p+p-x) ∈ K ∧ (p+p-x) ∈ reflect p K) ↔ x ∈ K ∧ x ∈ reflect p K
  rw [reflect_mem]
  exact and_comm

theorem reflect_compact (p : E) {K : Set E} (hK : IsCompact K) : IsCompact (reflect p K) := by
  have he : reflect p K = (fun x=>p+p-x) '' K := by
    ext x; constructor
    · intro hx
      exact ⟨p+p-x,hx,sub_sub_cancel _ _⟩
    · rintro ⟨y,hy,rfl⟩
      exact (reflect_mem p y K).2 hy
  rw [he]
  exact hK.image (continuous_const.sub continuous_id)

theorem compact_plus {D : Data E P Q} (h : Consistent D) (i : P) : IsCompact (D.U i) := by
  obtain ⟨K,hK,hp,hq⟩ := h
  rw [← (hp i).2]
  exact hK.compact.union (reflect_compact _ hK.compact)

theorem compact_minus {D : Data E P Q} (h : Consistent D) (j : Q) : IsCompact (D.I j) := by
  obtain ⟨K,hK,hp,hq⟩ := h
  rw [← (hq j).2]
  exact hK.compact.inter_right (reflect_closed _ hK.compact.isClosed)

theorem minus_convex {D : Data E P Q} (h : Consistent D) (j : Q) : Convex ℝ (D.I j) := by
  obtain ⟨K,hK,hp,hq⟩ := h
  rw [← (hq j).2]
  exact hK.convex.inter (reflect_convex _ hK.convex)

theorem plus_symm {D : Data E P Q} (h : Consistent D) (i : P) :
    reflect (D.p i) (D.U i) = D.U i := by
  obtain ⟨K,hK,hp,hq⟩ := h
  rw [← (hp i).2,reflect_symm_union]

theorem minus_symm {D : Data E P Q} (h : Consistent D) (j : Q) :
    reflect (D.q j) (D.I j) = D.I j := by
  obtain ⟨K,hK,hp,hq⟩ := h
  rw [← (hq j).2,reflect_symm_inter]

theorem plus_nonempty {D : Data E P Q} (h : Consistent D) (i : P) : (D.U i).Nonempty := by
  obtain ⟨K,hK,hp,hq⟩ := h
  rw [← (hp i).2]
  exact ⟨D.p i,Or.inl (interior_subset (hp i).1)⟩

theorem minus_interior {D : Data E P Q} (h : Consistent D) (j : Q) :
    D.q j ∈ interior (D.I j) := by
  obtain ⟨K,hK,hp,hq⟩ := h
  rw [← (hq j).2]
  have hi := (hq j).1
  have hpre : (fun x:E=>D.q j+D.q j-x) ⁻¹' interior K ⊆ reflect (D.q j) K :=
    fun x hx=>show D.q j+D.q j-x ∈ K from interior_subset hx
  have ho : IsOpen ((fun x:E=>D.q j+D.q j-x) ⁻¹' interior K) :=
    isOpen_interior.preimage (continuous_const.sub continuous_id)
  have hqi : D.q j ∈ (fun x:E=>D.q j+D.q j-x) ⁻¹' interior K := by simpa using hi
  rw [interior_inter]
  exact ⟨hi, interior_maximal hpre ho hqi⟩

theorem shift_zero_interior {p : E} {K : Set E} (h : p ∈ interior K) : (0:E) ∈ interior (shift p K) := by
  have ho : IsOpen ((fun x:E=> x+p) ⁻¹' interior K) := isOpen_interior.preimage (continuous_id.add continuous_const)
  have hs : (fun x:E=> x+p) ⁻¹' interior K ⊆ shift p K := fun x hx=>show x+p ∈ K from interior_subset hx
  exact interior_maximal hs ho (by simpa using h)

theorem shift_inter_reflect (p : E) (K : Set E) :
    shift p (K ∩ reflect p K) = shift p K ∩ reflect 0 (shift p K) := by
  ext x
  change (x+p ∈ K ∧ p+p-(x+p) ∈ K) ↔ (x+p ∈ K ∧ (0+0-x)+p ∈ K)
  rw [show p+p-(x+p)=(0+0-x)+p by abel]

def dual (D : Data E P Q) (j : Q) : Set E := polar (shift (D.q j) (D.I j))

theorem dual_compact {D : Data E P Q} (h : Consistent D) (j : Q) : IsCompact (dual D j) :=
  polar_compact_of_interior (shift_zero_interior (minus_interior h j))

theorem dual_extreme_nonempty {D : Data E P Q} (h : Consistent D) (j : Q) :
    ((dual D j).extremePoints ℝ).Nonempty := by
  have hc := dual_compact h j
  obtain ⟨v,hv,_⟩ := exists_extreme_max hc ⟨0,polar_zero _⟩ (0 : E →L[ℝ] ℝ)
  exact ⟨v,hv⟩

/-- Countable dense samples in the relative topology, written as subsets
and closure inclusions in the ambient finite-dimensional space. -/
structure Samples (D : Data E P Q) where
  plus : P → ℕ → E
  minusDual : Q → ℕ → E
  plus_sub : ∀ i, range (plus i) ⊆ D.U i
  plus_dense : ∀ i, D.U i ⊆ closure (range (plus i))
  dual_sub : ∀ j, range (minusDual j) ⊆ (dual D j).extremePoints ℝ
  dual_dense : ∀ j, (dual D j).extremePoints ℝ ⊆ closure (range (minusDual j))

theorem dense_seq_set {K : Set E} (hne : K.Nonempty) :
    ∃ a : ℕ→E, range a ⊆ K ∧ K ⊆ closure (range a) := by
  letI : Nonempty K := ⟨⟨hne.choose,hne.choose_spec⟩⟩
  obtain ⟨r,hr⟩ := TopologicalSpace.exists_dense_seq K
  refine ⟨fun n => (r n).val,?_ ,?_⟩
  · rintro x ⟨n,rfl⟩
    exact (r n).property
  · intro x hx
    have hh := continuous_subtype_val.range_subset_closure_image_dense hr
    rw [← range_comp] at hh
    apply hh
    exact ⟨⟨x,hx⟩,rfl⟩

theorem samples_exist {D : Data E P Q} (h : Consistent D) : Nonempty (Samples D) := by
  classical
  choose a has had using fun i : P => dense_seq_set (plus_nonempty h i)
  choose b hbs hbd using fun j : Q => dense_seq_set (dual_extreme_nonempty h j)
  exact ⟨⟨a,b,has,had,hbs,hbd⟩⟩

end SOJ
