import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Perfect
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.LocallyFinite
import Mathlib.Tactic
open scoped Topology
open Set Metric Filter Function Relation
namespace KOU
noncomputable section
universe u v
variable {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]

def step (f : X → X) (ε : ℝ) (x y : X) : Prop := dist (f x) y < ε

def CR (f : X → X) : Set X :=
  {x | ∀ ε > 0, TransGen (step f ε) x x}

/-- Positive length is built into TransGen; this is precisely the source's indexed chains. -/
theorem transGen_path {R : X → X → Prop} {x y : X} (h : TransGen R x y) :
    ∃ n : ℕ, 0<n ∧ ∃ p : ℕ → X, p 0=x ∧ p n=y ∧ ∀ j<n, R (p j) (p (j+1)) := by
  induction h with
  | @single b h =>
    refine ⟨1,by omega,fun i => if i=0 then x else b,by simp,by simp,?_⟩
    intro j hj
    have e : j=0 := by omega
    subst j
    simpa using h
  | @tail b c hab hbc ih =>
    obtain ⟨n,hn,p,h0,hn',hp⟩ := ih
    refine ⟨n+1,by omega,fun i => if i≤n then p i else c,by simpa using h0,by simp,?_⟩
    intro j hj
    by_cases hjn : j<n
    · simpa [show j≤n by omega,show j+1≤n by omega] using hp j hjn
    · have e : j=n := by omega
      subst j
      simpa [hn'] using hbc

theorem path_transGen {R : X → X → Prop} {n : ℕ} (hn : 0<n) (p : ℕ → X)
    (hp : ∀ j<n, R (p j) (p (j+1))) : TransGen R (p 0) (p n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n=0
    · subst n
      exact TransGen.single (hp 0 (by omega))
    · exact (ih (by omega) (fun j hj => hp j (by omega))).tail (hp n (by omega))

theorem CR_iff_path (f : X → X) (x : X) :
    x∈CR f ↔ ∀ ε>0, ∃ n : ℕ, 0<n ∧ ∃ p : ℕ→X, p 0=x ∧ p n=x ∧ ∀ j<n, dist (f (p j)) (p (j+1))<ε := by
  constructor
  · intro hx ε hε
    exact transGen_path (hx ε hε)
  · intro hx ε hε
    obtain ⟨n,hn,p,h0,he,hp⟩ := hx ε hε
    simpa [h0,he] using path_transGen (R:=step f ε) hn p hp

theorem CR_embed {f : X → X} {g : Y → Y} {e : Y → X}
    (hu : UniformContinuous e) (hcomm : ∀ y, e (g y)=f (e y))
    {y : Y} (hy : y ∈ CR g) : e y ∈ CR f := by
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuous_iff.mp hu ε hε
  exact TransGen.lift e (fun a b hab => by
    change dist (f (e a)) (e b)<ε
    rw [← hcomm]
    exact hd hab) _ _ (hy δ hδ)

theorem orbit_chain {f : X→X} {ε : ℝ} (hε : 0<ε) {n : ℕ} (hn : 0<n) {x y : X}
    (h : dist (f^[n] x) y < ε) : TransGen (step f ε) x y := by
  induction n generalizing x with
  | zero => omega
  | succ n ih =>
    by_cases hz : n=0
    · subst n
      exact TransGen.single (by simpa [step] using h)
    · apply TransGen.head (b:=f x)
      · simpa [step] using hε
      · apply ih (by omega)
        simpa [Function.iterate_succ_apply] using h

theorem CR_iterate {f : X → X} {n : ℕ} (hn : 0<n) : CR (f^[n]) ⊆ CR f := by
  intro x hx ε hε
  exact TransGen.closed (fun _ _ h => orbit_chain hε hn h) _ _ (hx ε hε)

/-- The compact ANR definition (within the fixed universe of metrizable spaces). -/
def ANR (T : Type u) [MetricSpace T] : Prop :=
  ∀ (Z : Type u) [MetricSpace Z] (e : T → Z), Topology.IsClosedEmbedding e →
    ∃ U : Set Z, IsOpen U ∧ ∃ inc : ∀ t, e t∈U,
      ∃ R : C(U,T), ∀ t, R ⟨e t,inc t⟩=t

/-- Exact close-extension consequence of KOU Lem.6.4, using pointwise strict norms
    (which equal strict uniform bounds on the compact closed domain). -/
def CloseExtension (T : Type u) [MetricSpace T] [CompactSpace T] : Prop :=
  ∀ ε>0, ∃ η>0, ∀ (A : Set T), IsClosed A → ∀ (f : C(T,T)) (g : C(A,T)),
    (∀ a : A, dist (g a) (f a)<η) →
    ∃ F : C(T,T), (∀ a : A, F a=g a) ∧ dist F f<ε

def NonemptyCRPrior : Prop :=
  ∀ (T : Type u) [MetricSpace T] [CompactSpace T] [Nonempty T] (f : C(T,T)), (CR f).Nonempty

def ClosedCRPrior : Prop :=
  ∀ (T : Type u) [MetricSpace T] [CompactSpace T] (f : C(T,T)), IsClosed (CR f)

/-- KOU Fact 2.2, p3. -/
def USCPrior : Prop :=
  ∀ (T : Type u) [MetricSpace T] [CompactSpace T] (f : C(T,T)) (U : Set T),
    IsOpen U → CR f ⊆ U → ∃ η>0, ∀ h : C(T,T), dist h f<η → CR h ⊆ U

/-- KOU Lemma 2.4, p4, in explicit subtype/retraction form. -/
def RetractCRPrior : Prop :=
  ∀ (T : Type u) [MetricSpace T] [CompactSpace T] (S : Set T), IsClosed S →
    ∀ (r : C(T,S)), (∀ y : S, r y=y) → ∀ (g : C(S,S)),
      CR (fun x : T => (g (r x):T)) = Subtype.val '' CR g

def ANRExtensionPrior : Prop :=
  ∀ (T : Type u) [MetricSpace T] [CompactSpace T], ANR T → CloseExtension T

theorem preperfect_of_dist {S : Set X}
    (h : ∀ x∈S, ∀ ε>0, ∃ y∈S, y≠x ∧ dist y x<ε) : Preperfect S := by
  rw [preperfect_iff_nhds]
  intro x hx U hU
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨y,hy,hneq,hd⟩ := h x hx ε hε
  exact ⟨y,⟨hball hd,hy⟩,hneq⟩

theorem open_infinite [PerfectSpace X] {U : Set X} (hU : IsOpen U) (hne : U.Nonempty) : U.Infinite := by
  intro hf
  obtain ⟨x,hx⟩ := hne
  have hV : IsOpen (U \ (U \ {x})) := hU.sdiff (hf.subset sdiff_subset).isClosed
  have hxV : x ∈ U \ (U \ ({x}:Set X)) := by simp [hx]
  obtain ⟨y,hy,hyx⟩ := (preperfect_iff_nhds.mp (PerfectSpace.univ_preperfect (α:=X))) x (mem_univ _) _
    (hV.mem_nhds hxV)
  exact hyx (by simpa [hy.1.1] using hy.1.2)

theorem finite_select_injective {I : Type v} [Finite I] [Nonempty X]
    (U : I → Set X) (hU : ∀ i, (U i).Infinite) :
    ∃ z : I→X, Function.Injective z ∧ ∀ i, z i∈U i := by
  classical
  letI := Fintype.ofFinite I
  have aux (s : Finset I) : ∃ z : I→X, Set.InjOn z (↑s:Set I) ∧ ∀ i∈s, z i∈U i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => Classical.choice ‹Nonempty X›,by simp,by simp⟩
    | @insert a s ha ih =>
      obtain ⟨z,hz,hmem⟩ := ih
      obtain ⟨v,hv,hv'⟩ := (hU a).exists_notMem_finset (s.image z)
      refine ⟨Function.update z a v,?_,?_⟩
      · intro i hi j hj hij
        have hia : i=a ∨ i∈s := by simpa using hi
        have hja : j=a ∨ j∈s := by simpa using hj
        by_cases hie : i=a
        · by_cases hje : j=a
          · exact hie.trans hje.symm
          · have hj' : j∈s := hja.resolve_left hje
            have heq : v=z j := by simpa [hie,hje] using hij
            exact False.elim (hv' (Finset.mem_image.mpr ⟨j,hj',heq.symm⟩))
        · have hi' : i∈s := hia.resolve_left hie
          by_cases hje : j=a
          · have heq : z i=v := by simpa [hie,hje] using hij
            exact False.elim (hv' (Finset.mem_image.mpr ⟨i,hi',heq⟩))
          · have hj' : j∈s := hja.resolve_left hje
            have heq : z i=z j := by simpa [hie,hje] using hij
            exact hz hi' hj' heq
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl|hi'
        · simpa using hv
        · have hiNe : i≠a := fun h => ha (h ▸ hi')
          simpa [hiNe] using hmem i hi'
  obtain ⟨z,hz,hmem⟩ := aux Finset.univ
  exact ⟨z,fun a b h => hz (by simp) (by simp) h,fun i => hmem i (by simp)⟩
end
end KOU
