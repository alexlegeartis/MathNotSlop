import Mathlib.Dynamics.TopologicalEntropy.NetEntropy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
open Set Filter Function ExpGrowth
open scoped Topology ENNReal
namespace DST
noncomputable section

variable {Z : Type*} [MetricSpace Z]

/-- Exactly the strict separation convention of DST §2: a distinct
pair has some iterate of index < n with distance > ε. -/
def Separated (S : Z→Z) (n : ℕ) (ε : ℝ) (A : Set Z) : Prop :=
  A.Pairwise fun x y => ∃ j<n, ε<dist (S^[j] x) (S^[j] y)

/-- Extended natural supremum agrees with the maximum whenever K
is compact and the map is uniformly continuous (proved below). -/
def sepMax (S : Z→Z) (K : Set Z) (n : ℕ) (ε : ℝ) : ℕ∞ :=
  ⨆ (A : Finset Z) (_ : (↑A : Set Z)⊆K ∧ Separated S n ε A), (A.card : ℕ∞)

lemma card_le_sepMax (S : Z→Z) {K : Set Z} {n : ℕ} {ε : ℝ}
    {A : Finset Z} (hA : (↑A : Set Z)⊆K) (hsep : Separated S n ε A) :
    (A.card : ℕ∞)≤sepMax S K n ε :=
  le_iSup₂ (f:=fun (B : Finset Z) (_ : (↑B:Set Z)⊆K ∧ Separated S n ε B)=>(B.card:ℕ∞)) A ⟨hA,hsep⟩
lemma sepMax_le_of_bound (S : Z→Z) {K : Set Z} {n : ℕ} {ε : ℝ} {M : ℕ∞}
    (H : ∀ A : Finset Z,(↑A : Set Z)⊆K→Separated S n ε A→(A.card : ℕ∞)≤M) :
    sepMax S K n ε≤M := iSup₂_le fun A h=>H A h.1 h.2
lemma sepMax_antitone (S : Z→Z) (K : Set Z) (n : ℕ) :
    Antitone (sepMax S K n) := by
  intro ε η he
  apply sepMax_le_of_bound
  intro A hA hSep
  apply card_le_sepMax S hA
  intro x hx y hy hxy
  obtain ⟨j,hj,h⟩ := hSep hx hy hxy
  exact ⟨j,hj,he.trans_lt h⟩
lemma one_le_sepMax (S : Z→Z) (K : Set Z) (hK : K.Nonempty) (n : ℕ) (ε : ℝ) :
    1≤sepMax S K n ε := by
  classical
  obtain ⟨x,hx⟩ := hK
  have H := card_le_sepMax (S:=S) (n:=n) (ε:=ε) (A:={x})
    (by simpa using singleton_subset_iff.mpr hx) (by simp [Separated])
  simpa using H

/-- Upper growth of separated-set counts is the limsup log(sep)/n.
Monotonicity in ε justifies the limit from positive ε to 0 as a supremum. -/
def growth (S : Z→Z) (K : Set Z) (ε : ℝ) : EReal :=
  expGrowthSup fun n=> (sepMax S K n ε).toENNReal
def entropyOn (S : Z→Z) (K : Set Z) : EReal :=
  ⨆ (ε : ℝ) (_ : 0<ε), growth S K ε
def entropy (S : Z→Z) : EReal :=
  ⨆ (K : Set Z) (_ : IsCompact K) (_ : K.Nonempty), entropyOn S K

lemma growth_antitone (S : Z→Z) (K : Set Z) :
    Antitone (growth S K) := by
  intro ε η he
  apply expGrowthSup_monotone
  intro n
  exact ENat.toENNReal_mono (sepMax_antitone S K n he)

lemma growth_nonneg (S : Z→Z) {K : Set Z} (hK : K.Nonempty) (ε : ℝ) :
    0≤growth S K ε := by
  have H : expGrowthSup (fun _=> (1:ℝ≥0∞))≤growth S K ε :=
    expGrowthSup_monotone fun n=>by simpa using ENat.toENNReal_mono (one_le_sepMax S K hK n ε)
  rw [expGrowthSup_const (by norm_num : (1:ℝ≥0∞)≠0) (by simp : (1:ℝ≥0∞)≠⊤)] at H
  exact H
lemma entropyOn_nonneg (S : Z→Z) {K : Set Z} (hK : K.Nonempty) :
    0≤entropyOn S K := (growth_nonneg S hK 1).trans (le_iSup₂ (f:=fun r (_:0<r)=>growth S K r) 1 zero_lt_one)
lemma entropy_nonneg [Nonempty Z] (S : Z→Z) : 0≤entropy S := by
  let z := Classical.choice (inferInstance : Nonempty Z)
  apply (entropyOn_nonneg S (K:={z}) (singleton_nonempty z)).trans
  exact le_iSup_of_le {z} (le_iSup₂ (f:=fun (_:IsCompact ({z}:Set Z)) (_:({z}:Set Z).Nonempty)=>entropyOn S {z}) isCompact_singleton (singleton_nonempty z))

/-- The zero branch for an arbitrary compact test set in an equicontinuous system. -/
lemma uniform_count_bound (S : Z→Z)
    (hS : ∀ ε>0, ∃ δ>0, ∀ a b,dist a b<δ → ∀ j : ℕ,dist (S^[j] a) (S^[j] b)<ε)
    (K : Set Z) (hK : IsCompact K) (ε : ℝ) (hε : 0<ε) :
    ∃ B : ℕ, 0<B ∧ ∀ n, sepMax S K n ε≤(B:ℕ∞) := by
  classical
  obtain ⟨δ,hδ,H⟩ := hS ε hε
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover (fun x : Z=>Metric.ball x (δ/3))
    (fun _=>Metric.isOpen_ball) (by
      intro x hx
      exact mem_iUnion.mpr ⟨x,Metric.mem_ball_self (by linarith)⟩)
  refine ⟨s.card+1,by omega,fun n=>?_⟩
  apply sepMax_le_of_bound S
  intro A hA hsep
  have HC (x : Z) (hx : x∈A) : ∃ c∈s,dist x c<δ/3 := by
    obtain ⟨c,hc,hb⟩ := mem_iUnion₂.mp (hs (hA hx))
    exact ⟨c,hc,Metric.mem_ball.mp hb⟩
  let c (x : Z) : Z := if hx : x∈A then Classical.choose (HC x hx) else x
  have hc (x : Z) (hx : x∈A) : c x∈s ∧ dist x (c x)<δ/3 := by
    simpa [c,hx] using Classical.choose_spec (HC x hx)
  have hcInj : Set.InjOn c (↑A : Set Z) := by
    intro x hx y hy hxy
    by_contra hn
    obtain ⟨j,hj,hsep'⟩ := hsep hx hy hn
    have Hx := (hc x hx).2
    have Hy := (hc y hy).2
    rw [← hxy] at Hy
    have hd := dist_triangle x (c x) y
    rw [dist_comm (c x) y] at hd
    exact (not_lt_of_ge hsep'.le) (H x y (by linarith) j)
  exact_mod_cast (Finset.card_le_card_of_injOn c (fun x hx=>(hc x hx).1) hcInj).trans (Nat.le_succ _)

lemma entropy_zero_of_eqc [Nonempty Z] (S : Z→Z)
    (hS : ∀ ε>0, ∃ δ>0, ∀ a b,dist a b<δ → ∀ j : ℕ,dist (S^[j] a) (S^[j] b)<ε) :
    entropy S=0 := by
  apply le_antisymm _ (entropy_nonneg S)
  apply iSup_le
  intro K
  apply iSup₂_le
  intro hK hKn
  apply iSup₂_le
  intro ε hε
  obtain ⟨B,hB,HB⟩ := uniform_count_bound S hS K hK ε hε
  have HH : growth S K ε≤expGrowthSup (fun _=>(B:ℝ≥0∞)) :=
    expGrowthSup_monotone fun n=>by simpa using ENat.toENNReal_mono (HB n)
  rw [expGrowthSup_const (by exact_mod_cast hB.ne') (by simp)] at HH
  exact HH

#print axioms entropy_zero_of_eqc
#print axioms sepMax
end
end DST
