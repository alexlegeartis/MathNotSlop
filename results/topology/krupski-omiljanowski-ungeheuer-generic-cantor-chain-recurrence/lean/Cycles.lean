import Core
open scoped Topology
open Set Metric Filter Function Relation
namespace KOU
noncomputable section
universe u v
variable {X : Type u} [MetricSpace X]

def cyc (n : ℕ) (hn : 0<n) (j : ℕ) : Fin n := ⟨j%n,Nat.mod_lt _ hn⟩
def next {n : ℕ} (hn : 0<n) (i : Fin n) : Fin n := cyc n hn (i.val+1)

theorem cyc_succ {n : ℕ} (hn : 0<n) (j : ℕ) :
    next hn (cyc n hn j)=cyc n hn (j+1) := by
  apply Fin.ext
  change (j%n+1)%n=(j+1)%n
  rw [Nat.add_mod j 1 n]
  rw [Nat.add_mod (j%n) 1 n,Nat.mod_mod]

theorem cyc_end {n : ℕ} (hn : 0<n) : cyc n hn n=cyc n hn 0 := by
  apply Fin.ext
  simp [cyc]

theorem cyc_small {n : ℕ} (hn : 0<n) {j : ℕ} (hj : j<n) :
    (cyc n hn j).val=j := Nat.mod_eq_of_lt hj

theorem next_cases {n : ℕ} (hn : 0<n) (i : Fin n) :
    ((next hn i).val = i.val+1 ∧ i.val+1<n) ∨
      ((next hn i).val=0 ∧ i.val+1=n) := by
  by_cases h : i.val+1<n
  · exact Or.inl ⟨cyc_small hn h,h⟩
  · have e : i.val+1=n := by omega
    exact Or.inr ⟨by simp [next,cyc,e],e⟩

/-- Transferring ordinary finite positive chains into cyclic indexing. -/
theorem exists_cycle {f : X→X} {x : X} (hx : x∈CR f) {ε : ℝ} (hε : 0<ε) :
    ∃ n : ℕ, ∃ hn : 0<n, ∃ p : Fin n→X, p (cyc n hn 0)=x ∧
      ∀ i, dist (f (p i)) (p (next hn i))<ε := by
  obtain ⟨n,hn,p,h0,he,hp⟩ := (CR_iff_path f x).mp hx ε hε
  refine ⟨n,hn,fun i => p i.val,by simpa [cyc] using h0,?_⟩
  intro i
  rcases next_cases hn i with h|h
  · simpa [h.1] using hp i.val i.isLt
  · have H := hp i.val i.isLt
    rw [h.2,he,← h0] at H
    simpa [h.1] using H

/-- Finitely many strict positive bounds have a common strict positive lower bound. -/
theorem finite_positive_lower {I : Type v} [Finite I] (r : I → ℝ) (hr : ∀ i, 0<r i) :
    ∃ δ>0, ∀ i, δ<r i := by
  classical
  letI := Fintype.ofFinite I
  have H (s : Finset I) : ∃ δ>0, ∀ i∈s, δ<r i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,by norm_num,by simp⟩
    | @insert a s ha ih =>
      obtain ⟨d,hd,hds⟩ := ih
      refine ⟨min d (r a/2),lt_min hd (by linarith [hr a]),?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl|hi'
      · exact (min_le_right _ _).trans_lt (by linarith [hr i])
      · exact (min_le_left _ _).trans_lt (hds i hi')
  obtain ⟨d,hd,h⟩ := H Finset.univ
  exact ⟨d,hd,fun i => h i (by simp)⟩

/-- A common radius smaller than half every separation between a finite family. -/
theorem finite_separation {I : Type v} [Finite I] (z : I→X) (hz : Function.Injective z) :
    ∃ d>0, ∀ a b, a≠b → d<dist (z a) (z b) := by
  let J := {a : I×I // a.1≠a.2}
  have H (i : J) : 0<dist (z i.val.1) (z i.val.2) :=
    dist_pos.mpr (fun h => i.property (hz h))
  obtain ⟨d,hd,h⟩ := finite_positive_lower (fun i : J => dist (z i.val.1) (z i.val.2)) H
  exact ⟨d,hd,fun a b hab => h ⟨(a,b),hab⟩⟩

/-- Any finite family of closed balls with sufficiently separated centers is disjoint. -/
theorem separated_balls {I : Type v} (z : I→X) {ρ : ℝ}
    (h : ∀ a b, a≠b → 2*ρ<dist (z a) (z b)) :
    Pairwise (fun a b => Disjoint (closedBall (z a) ρ) (closedBall (z b) ρ)) := by
  intro a b hab
  refine Set.disjoint_left.mpr ?_
  intro x ha hb
  have h1 := dist_triangle_left (z a) (z b) x
  have h2 := h a b hab
  change dist x (z a)≤ρ at ha
  change dist x (z b)≤ρ at hb
  linarith

/-- Cycle-iterate invariant set, true for all n and compactness not needed. -/
theorem iterate_maps_cycle {n : ℕ} (hn : 0<n) (K : Fin n→Set X) (H : X→X)
    (h : ∀ i, MapsTo H (K i) (K (next hn i))) :
    MapsTo (H^[n]) (K (cyc n hn 0)) (K (cyc n hn 0)) := by
  have hiter (j : ℕ) : MapsTo (H^[j]) (K (cyc n hn 0)) (K (cyc n hn j)) := by
    induction j with
    | zero => intro x hx; exact hx
    | succ j ih =>
      intro x hx
      rw [Function.iterate_succ_apply',← cyc_succ hn j]
      exact h (cyc n hn j) (ih hx)
  simpa [cyc_end hn] using hiter n

/-- Chain recurrent point in a nonempty compact forward-invariant subset of an iterate. -/
theorem CR_in_cycle [CompactSpace X] {H : C(X,X)} (hNE : NonemptyCRPrior.{u})
    {n : ℕ} (hn : 0<n) (K : Fin n → Set X)
    (hC : IsCompact (K (cyc n hn 0))) (hN : (K (cyc n hn 0)).Nonempty)
    (hstep : ∀ i, MapsTo H (K i) (K (next hn i))) :
    ∃ q∈K (cyc n hn 0), q∈CR H := by
  let S := K (cyc n hn 0)
  letI : CompactSpace S := isCompact_iff_compactSpace.mp hC
  letI : Nonempty S := hN.to_subtype
  have hmaps : MapsTo (H^[n]) S S := iterate_maps_cycle hn K H hstep
  let Hn : C(S,S) :=
    ⟨fun x => ⟨H^[n] (x:X),hmaps x.property⟩,
      (H.continuous.iterate n |>.comp continuous_subtype_val).subtype_mk _⟩
  obtain ⟨x,hx⟩ := hNE S Hn
  have hg : (x:X)∈CR (H^[n]) :=
    CR_embed (e:=Subtype.val) (g:=Hn) uniformContinuous_subtype_val (fun _ => rfl) hx
  exact ⟨x,x.property,CR_iterate hn hg⟩
end
end KOU
