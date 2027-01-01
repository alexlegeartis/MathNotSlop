import Strong
import Endpoint
import Borel
import Mathlib.Topology.Compactness.Lindelof

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace Steinwart
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Family
variable (D : Family E)

def restrict (S : Set ℝ) (hs : S ⊆ D.J) : Family E where
  B := D.B
  G := D.G
  J := S
  Z := D.Z
  convexB := D.convexB
  pos := fun r hr x hx => D.pos r (hs hr) x hx
  neg := fun r hr x hx => D.neg r (hs hr) x hx
  normOne := fun r hr => D.normOne r (hs hr)

/-- The literal original level set I = interior Γ(B) gives local compact brackets
    and two fixed anchor densities outside each bracket. -/
theorem brackets (hI : D.J = interior (D.G '' D.B)) (r : ℝ) (hr : r ∈ D.J) :
    ∃ a b : ℝ, a < r ∧ r < b ∧ Icc a b ⊆ D.J ∧
      ∃ m ∈ D.B, ∃ p ∈ D.B, D.G m < a ∧ b < D.G p := by
  have hopen : IsOpen D.J := hI ▸ isOpen_interior
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hopen r hr
  let a := r-ε/2
  let b := r+ε/2
  have ha : a < r := by dsimp [a]; linarith
  have hb : r < b := by dsimp [b]; linarith
  have hsub : Icc a b ⊆ D.J := by
    intro x hx
    apply hball
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    constructor <;> dsimp [a,b] at hx <;> linarith [hx.1,hx.2]
  have hleft : r-3*ε/4 ∈ D.J := by
    apply hball
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith
  have hright : r+3*ε/4 ∈ D.J := by
    apply hball
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith
  rw [hI] at hleft hright
  obtain ⟨m,hm,hmG⟩ := interior_subset hleft
  obtain ⟨p,hp,hpG⟩ := interior_subset hright
  refine ⟨a,b,ha,hb,hsub,m,hm,p,hp,?_ ,?_⟩
  · dsimp [a]; linarith
  · dsimp [b]; linarith

theorem anchor_local (hI : D.J = interior (D.G '' D.B))
    (C : ℝ) (hC : 0 ≤ C) (hcone : ConeBound D.B C)
    (hdense : Dense (Submodule.span ℝ D.B : Set E))
    (r : ℝ) (hr : r ∈ D.J) :
    ∃ a b : ℝ, a < r ∧ r < b ∧ Icc a b ⊆ D.J ∧
      ∃ m ∈ D.B, ∃ p ∈ D.B, D.G m < a ∧ b < D.G p ∧
      ∀ x : E, ContinuousOn (fun s => D.K m s x) (Icc a b) := by
  obtain ⟨a,b,ha,hb,hsub,m,hm,p,hp,hma,hbp⟩ := D.brackets hI r hr
  let D' := D.restrict (Icc a b) hsub
  have hab : a ≤ b := (ha.trans hb).le
  have hleft : ∀ s ∈ D'.J, D'.G m < s := fun s hs => hma.trans_le hs.1
  have hright : ∀ s ∈ D'.J, s < D'.G p := fun s hs => hs.2.trans_lt hbp
  refine ⟨a,b,ha,hb,hsub,m,hm,p,hp,hma,hbp,fun x => ?_⟩
  exact D'.weak_cont m p hm hp hleft hright a b ⟨le_rfl,hab⟩ ⟨hab,le_rfl⟩
    (fun s hs => hs) C hC hcone hdense x

/-- Weak-star continuity on the entire original interior follows from literal G5;
    the existential witness is allowed to vary with the sequence. -/
def AllG5 : Prop :=
  ∀ r ∈ D.J, ∀ u : ℕ → ℝ, (∀ n, u n ∈ D.J) →
    Tendsto u atTop (𝓝 r) → D.G5Sequence r u

theorem local_G5_norm (m : E) (hm : m ∈ D.B) (hlo : ∀ r ∈ D.J, D.G m < r)
    (hspan : D.LevelSpan) (hdense : Dense (Submodule.span ℝ D.B : Set E))
    (hquot : UnitKernelDistance E)
    (hc : ∀ x : E, ContinuousOn (fun r => D.K m r x) D.J) :
    D.AllG5 ↔ ContinuousOn (fun r => ‖D.K m r‖) D.J := by
  constructor
  · intro hG r hr
    apply tendsto_of_seq_tendsto
    intro u hu
    have hu' := tendsto_nhdsWithin_iff.mp hu
    classical
    let v : ℕ → ℝ := fun n => if u n ∈ D.J then u n else r
    have hv : ∀ n, v n ∈ D.J := by intro n; dsimp [v]; split <;> assumption
    have heq : u =ᶠ[atTop] v := by
      filter_upwards [hu'.2] with n hn
      simp [v,hn]
    have hvt : Tendsto v atTop (𝓝 r) := hu'.1.congr' heq
    have hvt' : Tendsto v atTop (𝓝[D.J] r) := hu.congr' heq
    have hcont (x : E) : Tendsto (fun n => D.K m (v n) x) atTop (𝓝 (D.K m r x)) :=
      (hc x r hr).tendsto.comp hvt'
    have hnorm := (D.G5_sequence_iff m hm hlo hspan hdense hquot r hr v hv hcont).1 (hG r hr v hv hvt)
    apply hnorm.congr'
    filter_upwards [heq] with n hn
    change u n = v n at hn
    change ‖D.K m (v n)‖ = ‖D.K m (u n)‖
    rw [hn]
  · intro hG r hr u hu hlim
    have hu' : Tendsto u atTop (𝓝[D.J] r) :=
      tendsto_nhdsWithin_iff.mpr ⟨hlim, Eventually.of_forall hu⟩
    exact (D.G5_sequence_iff m hm hlo hspan hdense hquot r hr u hu
      (fun x => (hc x r hr).tendsto.comp hu')).2 ((hG r hr).tendsto.comp hu')

theorem local_norm_weak_iff (m : E) (hm : m ∈ D.B) (hlo : ∀ r ∈ D.J, D.G m < r)
    (hc : ∀ x : E, ContinuousOn (fun r => D.K m r x) D.J) :
    ContinuousOn (fun r => ‖D.K m r‖) D.J ↔
      ∀ x : E, ContinuousOn (fun r => D.Z r x) D.J := by
  constructor
  · intro h x
    exact ((hc x).div h (fun r hr => (D.norm_K_pos m hm hlo r hr).ne')).congr
      (fun r hr => D.normalize m hm hlo r hr x)
  · intro h
    exact ((h m).neg.inv₀ (fun r hr => (D.left_denom m hm hlo r hr).ne')).congr
      (fun r hr => D.norm_K m hm hlo r hr)

end Family

section LpGlobal
variable {α : Type*} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν]
variable (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- Finite conjugate exponent on all levels of the source's domain, not only
    a single compact subinterval. -/
theorem all_lp_strong (D : Family (Lp ℝ p ν)) (P : Duality ν p q)
    (hq : q ≠ ∞) (hB : D.B = Densities ν p) (hI : D.J = interior (D.G '' D.B))
    (C : ℝ) (hC : 0 ≤ C) (hcone : ConeBound D.B C)
    (hdense : Dense (Submodule.span ℝ D.B : Set (Lp ℝ p ν))) :
    ContinuousOn D.Z D.J := by
  intro r hr
  obtain ⟨a,b,ha,hb,hsub,m,hm,p',hp,hma,hbp⟩ := D.brackets hI r hr
  let D' := D.restrict (Icc a b) hsub
  have hab : a ≤ b := (ha.trans hb).le
  have hlo : ∀ s ∈ D'.J, D'.G m < s := fun s hs => hma.trans_le hs.1
  have hhi : ∀ s ∈ D'.J, s < D'.G p' := fun s hs => hs.2.trans_lt hbp
  have hc := D'.strong_Z_on ν p q P m p' hB hm hp hlo hhi hq a b ⟨le_rfl,hab⟩ ⟨hab,le_rfl⟩
    (fun s hs => hs) C hC hcone hdense
  have hnhds : Icc a b ∈ 𝓝 r := Icc_mem_nhds ha hb
  exact ((hc r ⟨ha.le,hb.le⟩).continuousAt hnhds).continuousWithinAt

omit [Fact (1 ≤ p)] [Fact (1 ≤ q)] in
theorem all_endpoint_countable (D : Family (Lp ℝ 1 ν)) (P : Duality ν 1 ∞)
    (hB : D.B = Densities ν 1) (hI : D.J = interior (D.G '' D.B))
    (C : ℝ) (hC : 0 ≤ C) (hcone : ConeBound D.B C)
    (hdense : Dense (Submodule.span ℝ D.B : Set (Lp ℝ 1 ν))) :
    Set.Countable {r ∈ D.J | ∃ x : Lp ℝ 1 ν, ¬ ContinuousWithinAt (fun s => D.Z s x) D.J r} := by
  choose a b h₁ h₂ h₃ m hm p' hp hlo hhi using D.brackets hI
  -- A countable subcover of the original open level interval.
  let U : D.J → Set ℝ := fun r => Ioo (a r r.property) (b r r.property)
  have hc : D.J ⊆ ⋃ j : D.J, U j := by
    intro r hr
    exact mem_iUnion.2 ⟨⟨r,hr⟩,⟨h₁ r hr,h₂ r hr⟩⟩
  obtain ⟨S,hS,hcov⟩ := (HereditarilyLindelofSpace.isLindelof D.J).elim_countable_subcover U
    (fun _ => isOpen_Ioo) hc
  let Ebad : D.J → Set ℝ := fun j =>
    {r ∈ Icc (a j j.property) (b j j.property) |
      ∃ x : Lp ℝ 1 ν, ¬ ContinuousWithinAt (fun s => D.Z s x) (Icc (a j j.property) (b j j.property)) r}
  have heb (j : D.J) : (Ebad j).Countable := by
    let D' := D.restrict (Icc (a j j.property) (b j j.property)) (h₃ j j.property)
    have hab : a j j.property ≤ b j j.property := ((h₁ j j.property).trans (h₂ j j.property)).le
    have hleft : ∀ s ∈ D'.J, D'.G (m j j.property) < s := fun s hs => (hlo j j.property).trans_le hs.1
    have hright : ∀ s ∈ D'.J, s < D'.G (p' j j.property) := fun s hs => hs.2.trans_lt (hhi j j.property)
    exact D'.exceptional_weak_countable ν P (m j j.property) (p' j j.property) hB (hm j j.property) (hp j j.property)
      hleft hright (D'.weak_cont (m j j.property) (p' j j.property) (hm j j.property) (hp j j.property)
        hleft hright _ _ ⟨le_rfl,hab⟩ ⟨hab,le_rfl⟩ (fun s hs => hs) C hC hcone hdense)
  refine (hS.biUnion (fun j _ => heb j)).mono ?_
  rintro r ⟨hr,x,hx⟩
  obtain ⟨j,hj⟩ := mem_iUnion.1 (hcov hr)
  obtain ⟨hjS,hjr⟩ := mem_iUnion.1 hj
  refine mem_iUnion.2 ⟨j,mem_iUnion.2 ⟨hjS,⟨⟨hjr.1.le,hjr.2.le⟩,x,?_⟩⟩⟩
  intro h
  exact hx ((h.continuousAt (Icc_mem_nhds hjr.1 hjr.2)).continuousWithinAt)

end LpGlobal
end
end Steinwart
