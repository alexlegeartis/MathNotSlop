import Sat
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.Analysis.SpecificLimits.Basic
noncomputable section
open scoped BigOperators InnerProductSpace
open Set Filter Topology
namespace MP
variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {e : I → H} (he : Orthonormal ℝ e)
include he
lemma finite_center {C : Set (H × ℝ)} {D : ℝ} (hne : C.Nonempty)
    (hconv : Convex ℝ C) (diam : ∀ a∈C,∀ b∈C,N e (a-b) ≤ D)
    {s : ℝ} (hs : s=1 ∨ s= -1) (S : Finset C)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c ∈ C, ∃ d > 0, ∀ a∈C, ∀ (k : ℕ) (u : Fin k ↪ I),
      D-d < s*L e u (a-c) → ∀ b∈S,D-ε < s*L e u (a-(b:H × ℝ)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨c,hc⟩ := hne
    refine ⟨c,hc,ε,hε,?_⟩
    simp
  | @insert b S hb ih =>
    obtain ⟨c,hc,d,hd,hIH⟩ := ih
    refine ⟨mid (b:H × ℝ) c,mid_mem hconv b.property hc,min (ε/2) (d/2),
      lt_min (by positivity) (by positivity),?_⟩
    intro a ha k u h b' hb'
    have h1 := (L_sign he u (a-c) hs).trans (diam a ha c hc)
    have h2 := (L_sign he u (a-(b:H × ℝ)) hs).trans (diam a ha b b.property)
    rw [L_mid] at h
    have h3 : min (ε/2) (d/2) ≤ ε/2 := min_le_left _ _
    have h4 : min (ε/2) (d/2) ≤ d/2 := min_le_right _ _
    rcases Finset.mem_insert.mp hb' with rfl|hb'
    · linarith
    · exact hIH a ha k u (by linarith) b' hb'
lemma finite_witness {C : Set (H × ℝ)} {D : ℝ} (hD : 0<D) (hne : C.Nonempty)
    (hconv : Convex ℝ C) (diam : ∀ a∈C,∀ b∈C,N e (a-b) ≤ D)
    (bad : BadRadius e C D)
    {s : ℝ} (hs : s=1 ∨ s= -1) (S : Finset C)
    {ε : ℝ} (hε : 0<ε) :
    ∃ a∈C, ∃ (k : ℕ) (u : Fin k ↪ I), ∀ b∈S,D-ε < s*L e u (a-(b:H × ℝ)) := by
  obtain ⟨c,hc,d,hd,H⟩ := finite_center he hne hconv diam hs S hε
  obtain ⟨a,ha,k,u,hu⟩ := saturates_all he hD hne hconv diam bad hs hc d hd
  exact ⟨a,ha,k,u,H a ha k u hu⟩
omit he in
abbrev J (C : Set (H × ℝ)) := Finset C × ℕ
structure Witness (C : Set (H × ℝ)) (I : Type*) where
  a : C
  k : ℕ
  u : Fin k ↪ I
lemma negative_net {C : Set (H × ℝ)} {D : ℝ} (hD : 0<D) (hne : C.Nonempty)
    (hconv : Convex ℝ C) (diam : ∀ a∈C,∀ b∈C,N e (a-b) ≤ D)
    (bad : BadRadius e C D) :
    ∃ w : J C → Witness C I, ∀ b∈C, ∀ ε>0,
      ∀ᶠ j in (atTop : Filter (J C)), D-ε < -L e (w j).u ((w j).a-b) := by
  classical
  have H (j : J C) : ∃ v : Witness C I, ∀ b∈j.1,
      D-1/((j.2:ℝ)+1) < -L e v.u (v.a-(b:H × ℝ)) := by
    obtain ⟨a,ha,k,u,h⟩ :=
      finite_witness he hD hne hconv diam bad (s:= -1) (Or.inr rfl) j.1
        (ε:=1/((j.2:ℝ)+1)) (by positivity)
    exact ⟨⟨⟨a,ha⟩,k,u⟩,by simpa using h⟩
  choose w hw using H
  refine ⟨w,?_⟩
  intro b hb ε hε
  obtain ⟨n,hn⟩ := exists_nat_gt (1/ε)
  filter_upwards [eventually_ge_atTop (({⟨b,hb⟩},n) : J C)] with j hj
  have hS : (⟨b,hb⟩ : C) ∈ j.1 := hj.1 (by simp)
  have hh := hw j ⟨b,hb⟩ hS
  have hn' : (n:ℝ) ≤ j.2 := by exact_mod_cast hj.2
  have hδ : 1/((j.2:ℝ)+1) < ε := by
    apply (div_lt_iff₀ (by positivity)).2
    have h := (div_lt_iff₀ hε).1 hn
    nlinarith
  linarith
end MP
