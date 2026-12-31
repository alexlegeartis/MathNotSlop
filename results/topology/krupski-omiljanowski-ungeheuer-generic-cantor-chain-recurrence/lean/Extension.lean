import Cycles
open scoped Topology
open Set Metric Filter Function Relation
namespace KOU
noncomputable section
universe u v
variable {X : Type u} [MetricSpace X]

/-- Paste a finite disjoint closed partition into a continuous constant assignment. -/
theorem finite_closed_extension [CompactSpace X] {I : Type v} [Finite I]
    (he : CloseExtension X) {τ η : ℝ} (hτ : 0<τ)
    (hη : ∀ (A : Set X), IsClosed A → ∀ (f : C(X,X)) (g : C(A,X)),
      (∀ a : A, dist (g a) (f a)<η) → ∃ F : C(X,X), (∀ a : A, F a=g a) ∧ dist F f<τ)
    (f : C(X,X)) (K : I→Set X) (v : I→X)
    (hK : ∀ i, IsClosed (K i)) (hd : Pairwise (fun i j => Disjoint (K i) (K j)))
    (hclose : ∀ i y, y∈K i → dist (v i) (f y)<η) :
    ∃ G : C(X,X), dist G f<τ ∧ ∀ i y, y∈K i → G y=v i := by
  classical
  let A := ⋃ i, K i
  have hA : IsClosed A := isClosed_iUnion_of_finite hK
  let assign (y : X) : X := if hy : y∈A then v (Classical.choose (mem_iUnion.mp hy)) else f y
  have hassign (i : I) (y : X) (hy : y∈K i) : assign y=v i := by
    have hyA : y∈A := mem_iUnion.mpr ⟨i,hy⟩
    have hu := Classical.choose_spec (mem_iUnion.mp hyA)
    have hidx : Classical.choose (mem_iUnion.mp hyA)=i := by
      by_contra hne
      exact Set.disjoint_left.mp (hd hne) hu hy
    simp [assign,hyA,hidx]
  have hc : ContinuousOn assign A := (locallyFinite_of_finite K).continuousOn_iUnion hK
    (fun i => continuousOn_const.congr (fun y hy => hassign i y hy))
  let g : C(A,X) := ⟨fun y => assign y, continuousOn_iff_continuous_restrict.mp hc⟩
  have hg (y : A) : dist (g y) (f y)<η := by
    obtain ⟨i,hi⟩ := mem_iUnion.mp y.property
    change dist (assign y) (f y)<η
    rw [hassign i y hi]
    exact hclose i y hi
  obtain ⟨G,hG,hGd⟩ := hη A hA f g hg
  refine ⟨G,hGd,?_⟩
  intro i y hy
  have hmem : y∈A := mem_iUnion.mpr ⟨i,hy⟩
  exact (hG ⟨y,hmem⟩).trans (hassign i y hy)

def Index {I : Type v} (n : I → ℕ) := Σ i : I, Bool × Fin (n i)
instance {I : Type v} [Finite I] (n : I→ℕ) : Finite (Index n) := by unfold Index; infer_instance

def indexNext {I : Type v} {n : I→ℕ} (hn : ∀ i, 0<n i) (a : Index n) : Index n :=
  ⟨a.1,a.2.1,next (hn a.1) a.2.2⟩

def firstIndex {I : Type v} {n : I→ℕ} (hn : ∀ i, 0<n i) (i : I) (s : Bool) : Index n :=
  ⟨i,s,cyc (n i) (hn i) 0⟩

theorem first_ne {I : Type v} {n : I→ℕ} (hn : ∀ i, 0<n i) (i : I) :
    firstIndex hn i false ≠ firstIndex hn i true := by
  intro h
  have := congrArg (fun a : Index n => a.2.1) h
  exact Bool.false_ne_true this

structure TrapData {I : Type v} (p : I→X) (g : C(X,X)) (τ lam : ℝ) [CompactSpace X] where
  n : I→ℕ
  hn : ∀ i, 0<n i
  z : Index n → X
  ρ : ℝ
  ρpos : 0<ρ
  distinct : Function.Injective z
  disjoint : Pairwise (fun a b => Disjoint (closedBall (z a) ρ) (closedBall (z b) ρ))
  G : C(X,X)
  close : dist G g < τ
  constant : ∀ a y, y∈closedBall (z a) ρ → G y=z (indexNext hn a)
  near : ∀ i s, dist (z (firstIndex hn i s)) (p i)+ρ<lam

/-- The primary close-extension lemma gives two strict cycles near each of finitely
    many chain-recurrent points. Every center is chosen distinct, even for loops
    which revisit points or go through endpoints. -/
theorem generate_traps [CompactSpace X] [PerfectSpace X] [Nonempty X]
    {I : Type v} [Finite I] (p : I→X) (g : C(X,X)) (hp : ∀ i, p i∈CR g)
    (he : CloseExtension X) {τ lam : ℝ} (hτ : 0<τ) (hlam : 0<lam) :
    Nonempty (TrapData p g τ lam) := by
  classical
  obtain ⟨η,hη,hExt⟩ := he τ hτ
  obtain ⟨d,hd,hud⟩ := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous g.continuous) (η/4) (by linarith)
  let σ : ℝ := min (lam/4) (min (η/4) (d/2))
  have hσ : 0<σ := by unfold σ; positivity
  have hσlam : σ≤lam/4 := min_le_left _ _
  have hση : σ≤η/4 := (min_le_right _ _).trans (min_le_left _ _)
  have hσd : σ≤d/2 := (min_le_right _ _).trans (min_le_right _ _)
  have hcy (i : I) := exists_cycle (hp i) hσ
  choose n hn path hfirst hstep using hcy
  let center (a : Index n) : X := path a.1 a.2.2
  obtain ⟨z,hz,hzmem⟩ := finite_select_injective (fun a : Index n => ball (center a) σ)
    (fun a => open_infinite isOpen_ball ⟨center a,mem_ball_self hσ⟩)
  have hzdist (a : Index n) : dist (z a) (center a)<σ := hzmem a
  obtain ⟨sep,hsep,hseparate⟩ := finite_separation z hz
  let ρ : ℝ := min (lam/4) (min (d/2) (sep/3))
  have hρ : 0<ρ := by unfold ρ; positivity
  have hρlam : ρ≤lam/4 := min_le_left _ _
  have hρd : ρ≤d/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hρsep : ρ≤sep/3 := (min_le_right _ _).trans (min_le_right _ _)
  have hdis : Pairwise (fun a b : Index n => Disjoint (closedBall (z a) ρ) (closedBall (z b) ρ)) :=
    separated_balls z (fun a b hab => by linarith [hseparate a b hab])
  have htarget (a : Index n) (y : X) (hy : y∈closedBall (z a) ρ) :
      dist (z (indexNext hn a)) (g y)<η := by
    have hy' : dist (g y) (g (z a))<η/4 := hud (by
      change dist y (z a)≤ρ at hy
      linarith)
    have hz' : dist (g (z a)) (g (center a))<η/4 := hud (by linarith [hzdist a])
    have hc' : dist (g (center a)) (center (indexNext hn a))<σ := hstep a.1 a.2.2
    have hn' := hzdist (indexNext hn a)
    have h1 := dist_triangle (g y) (g (z a)) (z (indexNext hn a))
    have h2 := dist_triangle (g (z a)) (g (center a)) (z (indexNext hn a))
    have h3 := dist_triangle (g (center a)) (center (indexNext hn a)) (z (indexNext hn a))
    rw [dist_comm (center (indexNext hn a)) (z (indexNext hn a))] at h3
    rw [dist_comm (z (indexNext hn a)) (g y)]
    linarith
  obtain ⟨G,hG,hconst⟩ := finite_closed_extension he hτ hExt g
    (fun a : Index n => closedBall (z a) ρ) (fun a => z (indexNext hn a))
    (fun _ => isClosed_closedBall) hdis htarget
  refine ⟨⟨n,hn,z,ρ,hρ,hz,hdis,G,hG,hconst,?_⟩⟩
  intro i s
  have H := hzdist (firstIndex hn i s)
  change dist (z (firstIndex hn i s)) (path i (cyc (n i) (hn i) 0))<σ at H
  rw [hfirst i] at H
  linarith
end
end KOU
