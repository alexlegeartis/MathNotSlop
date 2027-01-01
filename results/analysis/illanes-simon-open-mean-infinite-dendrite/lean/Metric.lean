import Prefix
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Lipschitz
open Set Filter
open scoped Topology
namespace ISMean
noncomputable section

def treeSetoid : Setoid Raw where
  r x y := rawDist x y=0
  iseqv := ⟨rawDist_self,fun h => (rawDist_comm _ _).trans h,
    fun {x y z} hxy hyz => by
      have H := rawDist_triangle x y z
      have H₀ := rawDist_nonneg x z
      linarith⟩

/-- The actual quotient identifies precisely the equal-height points
with all active prefix digits equal. -/
def D := Quotient treeSetoid
def q (a : Addr) (s : Ht) : D := Quotient.mk treeSetoid (a,s)
def qr (x : Raw) : D := Quotient.mk treeSetoid x
lemma qr_surj : Function.Surjective qr := Quotient.mk_surjective
lemma q_surj (x : D) : ∃ a s, q a s=x := by obtain ⟨⟨a,s⟩,h⟩ := qr_surj x; exact ⟨a,s,h⟩
lemma qr_eq {x y : Raw} : qr x=qr y ↔ rawDist x y=0 := by
  change Quotient.mk treeSetoid x = Quotient.mk treeSetoid y ↔ treeSetoid.r x y
  exact ⟨Quotient.exact,Quotient.sound⟩
lemma q_eq_iff {a b : Addr} {s t : Ht} :
    q a s=q b t ↔ s=t ∧ ∀ n, h n<(s:ℝ) → a n=b n := by
  change qr (a,s)=qr (b,t) ↔ _
  rw [qr_eq,rawDist_eq_zero]
  constructor
  · rintro ⟨hh,hp⟩
    exact ⟨Subtype.ext hh,(shared_iff s.2.2).mp hp⟩
  · rintro ⟨rfl,hp⟩
    exact ⟨rfl,(shared_iff s.2.2).mpr hp⟩

lemma rawDist_congr {a b c d : Raw} (hab : rawDist a b=0) (hcd : rawDist c d=0) :
    rawDist a c=rawDist b d := by
  have H₁ := rawDist_triangle a b c
  have H₂ := rawDist_triangle b d c
  have H₃ := rawDist_triangle b a d
  have H₄ := rawDist_triangle a c d
  rw [rawDist_comm b a,hab] at H₃
  rw [rawDist_comm d c,hcd] at H₂
  linarith

def distance (x y : D) : ℝ :=
  Quotient.liftOn₂ x y rawDist (fun a c b d hab hcd => rawDist_congr hab hcd)
@[simp] lemma distance_qr (x y : Raw) : distance (qr x) (qr y)=rawDist x y := rfl
instance metricD : MetricSpace D where
  dist := distance
  dist_self := by intro x; obtain ⟨a,rfl⟩ := qr_surj x; exact rawDist_self _
  dist_comm := by
    intro x y
    obtain ⟨a,rfl⟩ := qr_surj x
    obtain ⟨b,rfl⟩ := qr_surj y
    exact rawDist_comm _ _
  dist_triangle := by
    intro x y z
    obtain ⟨a,rfl⟩ := qr_surj x
    obtain ⟨b,rfl⟩ := qr_surj y
    obtain ⟨c,rfl⟩ := qr_surj z
    exact rawDist_triangle _ _ _
  eq_of_dist_eq_zero := by
    intro x y hz
    obtain ⟨a,rfl⟩ := qr_surj x
    obtain ⟨b,rfl⟩ := qr_surj y
    exact qr_eq.mpr hz
@[simp] lemma dist_qr (x y : Raw) : dist (qr x) (qr y)=rawDist x y := rfl
@[simp] lemma dist_q (a b : Addr) (s t : Ht) :
    dist (q a s) (q b t)=rawDist (a,s) (b,t) := rfl

def height (x : D) : ℝ := Quotient.lift ht (fun a b h => (rawDist_eq_zero.mp h).1) x
@[simp] lemma height_qr (x : Raw) : height (qr x)=ht x := rfl
@[simp] lemma height_q (a : Addr) (s : Ht) : height (q a s)=(s:ℝ) := rfl
lemma height_nonneg (x : D) : 0≤height x := by obtain ⟨a,s,rfl⟩ := q_surj x; exact s.2.1
lemma height_le_one (x : D) : height x≤1 := by obtain ⟨a,s,rfl⟩ := q_surj x; exact s.2.2
lemma height_dist (x y : D) : |height x-height y|≤dist x y := by
  obtain ⟨a,rfl⟩ := qr_surj x
  obtain ⟨b,rfl⟩ := qr_surj y
  exact rawDist_height _ _
lemma height_lipschitz : LipschitzWith 1 height := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa [Real.dist_eq] using height_dist x y
lemma height_cont : Continuous height := height_lipschitz.continuous

/-- The common ancestor height descends and is exactly determined by
the descended distance. -/
def meetD (x y : D) : ℝ := (height x+height y-dist x y)/2
@[simp] lemma meetD_qr (x y : Raw) : meetD (qr x) (qr y)=meet x y := by
  simp only [meetD,height_qr,dist_qr,rawDist]
  ring
@[simp] lemma meetD_q (a b : Addr) (s t : Ht) : meetD (q a s) (q b t)=meet (a,s) (b,t) :=
  meetD_qr _ _
lemma meetD_left (x y : D) : meetD x y≤height x := by
  obtain ⟨a,rfl⟩ := qr_surj x; obtain ⟨b,rfl⟩ := qr_surj y; simpa using meet_left a b
lemma meetD_right (x y : D) : meetD x y≤height y := by
  obtain ⟨a,rfl⟩ := qr_surj x; obtain ⟨b,rfl⟩ := qr_surj y; simpa using meet_right a b
lemma meetD_nonneg (x y : D) : 0≤meetD x y := by
  obtain ⟨a,rfl⟩ := qr_surj x; obtain ⟨b,rfl⟩ := qr_surj y; simpa using meet_nonneg a b
lemma meetD_symm (x y : D) : meetD x y=meetD y x := by unfold meetD; rw [dist_comm x y,add_comm]
lemma meetD_trans (x y z : D) : min (meetD x y) (meetD y z)≤meetD x z := by
  obtain ⟨a,rfl⟩ := qr_surj x; obtain ⟨b,rfl⟩ := qr_surj y; obtain ⟨c,rfl⟩ := qr_surj z
  simpa using meet_trans a b c
lemma dist_meetD (x y : D) : dist x y=height x+height y-2*meetD x y := by unfold meetD; ring

lemma radial_dist (a : Addr) (s t : Ht) :
    dist (q a s) (q a t)=|(s:ℝ)-(t:ℝ)| := rawDist_same _ _ _
lemma radial_isometry (a : Addr) : Isometry (q a) :=
  Isometry.of_dist_eq (fun s t => by
    change dist (q a s) (q a t)=dist (s:ℝ) (t:ℝ)
    rw [Real.dist_eq]
    exact radial_dist a s t)
lemma radial_cont (a : Addr) : Continuous (q a) := (radial_isometry a).continuous
def root : D := q (fun _=>0) 0
lemma root_eq (a : Addr) : q a 0=root := by
  apply q_eq_iff.mpr
  refine ⟨rfl,fun n hn=>False.elim ?_⟩
  exact (not_lt_of_ge (h_nonneg n)) hn

lemma prefix_dist {a b : Addr} {N : ℕ} (H : ∀ i<N,a i=b i) (s : Ht) :
    dist (q a s) (q b s)≤2*(1-h N) := by
  have Hs := shared_prefix H
  rw [dist_q,rawDist,meet]
  change (s:ℝ)+(s:ℝ)-2*min (min (s:ℝ) (s:ℝ)) (shared a b)≤2*(1-h N)
  rw [min_self]
  rcases le_total (s:ℝ) (shared a b) with hs|hs
  · rw [min_eq_left hs]
    linarith [h_lt_one N]
  · rw [min_eq_right hs]
    linarith [s.2.2]
lemma close_digit {a b : Addr} {s t : Ht} {i : ℕ}
    (H : dist (q a s) (q b t)<(s:ℝ)-h i) : a i=b i := by
  by_contra hn
  have Hb : shared a b≤h i := csInf_le (bad_bdd _ _) (Or.inr ⟨i,hn,rfl⟩)
  have Hm := (meet_shared (a,s) (b,t)).trans Hb
  have Ht := meet_right (a,s) (b,t)
  rw [dist_q,rawDist] at H
  change (s:ℝ)+(t:ℝ)-2*meet (a,s) (b,t)<(s:ℝ)-h i at H
  change meet (a,s) (b,t)≤(t:ℝ) at Ht
  linarith

#print axioms q_eq_iff
#print axioms metricD
#print axioms radial_isometry
#print axioms close_digit
end
end ISMean
