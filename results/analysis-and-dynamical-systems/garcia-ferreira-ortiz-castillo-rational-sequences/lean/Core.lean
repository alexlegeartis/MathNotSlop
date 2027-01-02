import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Topology.MetricSpace.Closeds
import Mathlib.Topology.Sets.VietorisTopology
import Mathlib.Topology.DerivedSet
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic
namespace RationalSeq
open Set Filter Topology
abbrev C := ℕ → Bool
abbrev Arr := ℕ → C
noncomputable instance : MetricSpace C :=
  PiNat.metricSpaceOfDiscreteUniformity (fun _ => rfl)
abbrev K := TopologicalSpace.NonemptyCompacts
def FiniteBits (z : C) : Prop := {j : ℕ | z j = true}.Finite
def EmptyRows (x : Arr) : Prop := {j : ℕ | ∀ k, x j k = false}.Finite
def FBits : Set C := {z | FiniteBits z}
def P3 {Y : Type*} [TopologicalSpace Y] (S : Set Y) : Prop :=
  ∃ F : ℕ → ℕ → Set Y, (∀ i j, IsClosed (F i j)) ∧ S=⋂ i, ⋃ j, F i j
def D2 {Y : Type*} [TopologicalSpace Y] (n : ℕ) (S : Set Y) : Prop :=
  ∃ U : ℕ → Set Y, Monotone U ∧ (∀ i, P3 (U i)) ∧ S = ⋃ j < n, U (2*j+1) \ U (2*j)
def A {Y : Type*} [TopologicalSpace Y] (n : ℕ) (F : Set Y) : Set (K Y) :=
  {S | (S : Set Y) ⊆ F ∧ (S : Set Y).Infinite ∧
     (derivedSet (S : Set Y)).Finite ∧ (derivedSet (S : Set Y)).ncard ≤ n}
def meet (S : Set C) (d : ℕ) (u : C) : Prop :=
  (S ∩ PiNat.cylinder u d).Nonempty
lemma meet_closure (S : Set C) (d : ℕ) (u : C) :
    meet (closure S) d u ↔ meet S d u := by
  constructor
  · rintro ⟨x,hx,hc⟩
    obtain ⟨y,hy⟩ := mem_closure_iff.mp hx (PiNat.cylinder u d)
      (PiNat.isOpen_cylinder (fun _=>Bool) u d) hc
    exact ⟨y,hy.2,hy.1⟩
  · rintro ⟨x,hx,hc⟩
    exact ⟨x,subset_closure hx,hc⟩
lemma dist_cyl {x y : C} {d : ℕ} (h : x ∈ PiNat.cylinder y d) :
    dist x y ≤ (1/2:ℝ)^d := (PiNat.mem_cylinder_iff_dist_le).mp h
lemma prefix_dist (S T : K C) (d : ℕ)
    (h : ∀ u, meet S d u ↔ meet T d u) : dist S T ≤ (1/2:ℝ)^d := by
  rw [Metric.NonemptyCompacts.dist_eq]
  apply Metric.hausdorffDist_le_of_mem_dist (by positivity)
  · intro x hx
    obtain ⟨y,hy,hxy⟩ := (h x).mp ⟨x,hx,PiNat.self_mem_cylinder x d⟩
    exact ⟨y,hy,by rw [dist_comm]; exact dist_cyl hxy⟩
  · intro y hy
    obtain ⟨x,hx,hxy⟩ := (h y).mpr ⟨y,hy,PiNat.self_mem_cylinder y d⟩
    exact ⟨x,hx,by rw [dist_comm]; exact dist_cyl hxy⟩
/-- Uniform agreement on the finite cylinders is sufficient for continuity
    into the genuine Vietoris hyperspace (via its Hausdorff metric). -/
lemma prefix_cont {Y : Type*} [TopologicalSpace Y] (f : Y → K C)
    (h : ∀ y d, ∀ᶠ z in 𝓝 y, ∀ u, meet (f z) d u ↔ meet (f y) d u) :
    Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro y
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨d,hd⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1/2:ℝ)<1)
  filter_upwards [h y d] with z hz
  exact (prefix_dist (f z) (f y) d hz).trans_lt hd

def truncate (d : ℕ) (u : C) : C := fun k => if k<d then u k else false
lemma truncate_finite (d : ℕ) (u : C) : FiniteBits (truncate d u) := by
  apply (Set.finite_lt_nat d).subset
  intro k hk
  by_contra hn
  change truncate d u k=true at hk
  simp [truncate,show ¬k<d from hn] at hk
lemma truncate_cylinder {d k : ℕ} {u v : C} (h : u ∈ PiNat.cylinder v d) :
    truncate k u ∈ PiNat.cylinder (truncate k v) d := by
  intro i hi
  simp [truncate,h i hi]
lemma truncate_stable (d k : ℕ) (h : d≤k) (u : C) :
    truncate k u ∈ PiNat.cylinder u d := by
  intro i hi
  simp [truncate,hi.trans_le h]
lemma input_near (x : Arr) (z : C) (N : ℕ) :
    ∀ᶠ q : Arr × C in 𝓝 (x,z),
      (∀ j<N, ∀ k<N, q.1 j k=x j k) ∧ (∀ t<N,q.2 t=z t) := by
  have H (j k : ℕ) : ∀ᶠ q : Arr×C in 𝓝 (x,z), q.1 j k=x j k := by
    have hc : Continuous (fun q : Arr×C=>q.1 j k) :=
      (continuous_apply k).comp ((continuous_apply j).comp continuous_fst)
    have ho : IsOpen {q : Arr×C | q.1 j k=x j k} :=
      (isOpen_discrete ({x j k} : Set Bool)).preimage hc
    exact ho.mem_nhds rfl
  have J (t : ℕ) : ∀ᶠ q : Arr×C in 𝓝 (x,z), q.2 t=z t := by
    have hc : Continuous (fun q : Arr×C=>q.2 t) := (continuous_apply t).comp continuous_snd
    have ho : IsOpen {q : Arr×C | q.2 t=z t} :=
      (isOpen_discrete ({z t} : Set Bool)).preimage hc
    exact ho.mem_nhds rfl
  have H' : ∀ᶠ q : Arr×C in 𝓝 (x,z), ∀ j ∈ Finset.range N, ∀ k ∈ Finset.range N, q.1 j k=x j k := by
    rw [Finset.eventually_all]
    intro j _
    rw [Finset.eventually_all]
    exact fun k _ => H j k
  have J' : ∀ᶠ q : Arr×C in 𝓝 (x,z), ∀ t ∈ Finset.range N,q.2 t=z t := by
    rw [Finset.eventually_all]
    exact fun t _ => J t
  filter_upwards [H',J'] with q h j
  simpa only [Finset.mem_range] using And.intro h j
end RationalSeq
