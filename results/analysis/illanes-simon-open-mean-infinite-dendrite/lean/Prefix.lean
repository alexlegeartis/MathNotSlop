import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Topology.UnitInterval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
open Set Filter
open scoped Topology
namespace ISMean
noncomputable section

abbrev Addr := ℕ → Fin 3
abbrev Ht := unitInterval
abbrev Raw := Addr × Ht

def h (n : ℕ) : ℝ := 1-(1/2:ℝ)^n
lemma h_zero : h 0=0 := by norm_num [h]
lemma h_nonneg (n : ℕ) : 0≤h n := by
  unfold h
  have H := pow_le_one₀ (show 0≤(1/2:ℝ) by norm_num) (show (1/2:ℝ)≤1 by norm_num) (n:=n)
  linarith
lemma h_lt_one (n : ℕ) : h n<1 := by
  unfold h
  exact sub_lt_self _ (pow_pos (by norm_num) _)
lemma h_succ (n : ℕ) : h n<h (n+1) := by
  unfold h
  rw [pow_succ]
  have H : 0<(1/2:ℝ)^n := by positivity
  linarith
lemma h_strict : StrictMono h := strictMono_nat_of_lt_succ h_succ
lemma h_mono : Monotone h := h_strict.monotone
lemma h_lim : Tendsto h atTop (𝓝 1) := by
  have H := tendsto_pow_atTop_nhds_zero_of_lt_one (show 0≤(1/2:ℝ) by norm_num)
    (show (1/2:ℝ)<1 by norm_num)
  change Tendsto (fun n : ℕ => (1:ℝ)-(1/2:ℝ)^n) atTop (𝓝 1)
  simpa only [sub_zero] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1)).sub H

/-- Longest shared prefix height: the first differing digit's vertex
height, or 1 for equal infinite addresses. The infimum formulation
avoids arbitrary decisions or truncations at the boundary. -/
def badHeights (a b : Addr) : Set ℝ := insert 1 (h '' {n | a n≠b n})
def shared (a b : Addr) : ℝ := sInf (badHeights a b)
lemma bad_nonempty (a b : Addr) : (badHeights a b).Nonempty := ⟨1,by simp [badHeights]⟩
lemma bad_bdd (a b : Addr) : BddBelow (badHeights a b) := by
  refine ⟨0,?_⟩
  rintro r (rfl|⟨n,hn,rfl⟩)
  · norm_num
  · exact h_nonneg n
lemma shared_nonneg (a b : Addr) : 0≤shared a b := by
  apply le_csInf (bad_nonempty a b)
  rintro r (rfl|⟨n,hn,rfl⟩)
  · norm_num
  · exact h_nonneg n
lemma shared_le_one (a b : Addr) : shared a b≤1 :=
  csInf_le (bad_bdd a b) (by simp [badHeights])
lemma shared_iff {a b : Addr} {r : ℝ} (hr : r≤1) :
    r≤shared a b ↔ ∀ n : ℕ, h n<r → a n=b n := by
  constructor
  · intro H n hn
    by_contra he
    have Hb : h n∈badHeights a b := Or.inr ⟨n,he,rfl⟩
    exact (not_le_of_gt hn) (H.trans (csInf_le (bad_bdd a b) Hb))
  · intro H
    apply le_csInf (bad_nonempty a b)
    rintro u (hu|⟨n,hn,rfl⟩)
    · simpa only [hu] using hr
    · by_contra hh
      exact hn (H n (lt_of_not_ge hh))
lemma shared_self (a : Addr) : shared a a=1 :=
  le_antisymm (shared_le_one _ _) ((shared_iff le_rfl).mpr (fun _ _=>rfl))
lemma shared_symm (a b : Addr) : shared a b=shared b a := by
  have he : {n : ℕ | a n≠b n}={n : ℕ | b n≠a n} := by
    ext n
    exact ne_comm
  unfold shared badHeights
  rw [he]
lemma shared_trans (a b c : Addr) : min (shared a b) (shared b c)≤shared a c := by
  apply (shared_iff ((min_le_left _ _).trans (shared_le_one _ _))).mpr
  intro n hn
  have h₁ : h n<shared a b := hn.trans_le (min_le_left _ _)
  have h₂ : h n<shared b c := hn.trans_le (min_le_right _ _)
  exact ((shared_iff (shared_le_one a b)).mp le_rfl n h₁).trans
    ((shared_iff (shared_le_one b c)).mp le_rfl n h₂)
lemma shared_prefix {a b : Addr} {N : ℕ} (H : ∀ i<N,a i=b i) :
    h N≤shared a b := by
  apply (shared_iff (h_lt_one N).le).mpr
  intro i hi
  exact H i (h_strict.lt_iff_lt.mp hi)
lemma shared_eq_one {a b : Addr} : shared a b=1 ↔ a=b := by
  constructor
  · intro H
    funext i
    exact (shared_iff (shared_le_one a b)).mp le_rfl i (H.symm ▸ h_lt_one i)
  · rintro rfl; exact shared_self _

def ht (x : Raw) : ℝ := x.2.val
lemma ht_nonneg (x : Raw) : 0≤ht x := x.2.2.1
lemma ht_le_one (x : Raw) : ht x≤1 := x.2.2.2

def meet (x y : Raw) : ℝ := min (min (ht x) (ht y)) (shared x.1 y.1)
lemma meet_left (x y : Raw) : meet x y≤ht x := (min_le_left _ _).trans (min_le_left _ _)
lemma meet_right (x y : Raw) : meet x y≤ht y := (min_le_left _ _).trans (min_le_right _ _)
lemma meet_shared (x y : Raw) : meet x y≤shared x.1 y.1 := min_le_right _ _
lemma meet_nonneg (x y : Raw) : 0≤meet x y :=
  le_min (le_min (ht_nonneg _) (ht_nonneg _)) (shared_nonneg _ _)
lemma meet_self (x : Raw) : meet x x=ht x := by simp [meet,shared_self,min_eq_left (ht_le_one x)]
lemma meet_symm (x y : Raw) : meet x y=meet y x := by rw [meet,meet,shared_symm x.1 y.1,min_comm (ht x) (ht y)]
lemma meet_trans (x y z : Raw) : min (meet x y) (meet y z)≤meet x z := by
  apply le_min
  · exact le_min ((min_le_left _ _).trans (meet_left _ _)) ((min_le_right _ _).trans (meet_right _ _))
  · exact (le_min ((min_le_left _ _).trans (meet_shared _ _)) ((min_le_right _ _).trans (meet_shared _ _))).trans
      (shared_trans _ _ _)

def rawDist (x y : Raw) : ℝ := ht x+ht y-2*meet x y
lemma rawDist_self (x : Raw) : rawDist x x=0 := by rw [rawDist,meet_self]; ring
lemma rawDist_comm (x y : Raw) : rawDist x y=rawDist y x := by rw [rawDist,rawDist,meet_symm x y]; ring
lemma rawDist_nonneg (x y : Raw) : 0≤rawDist x y := by
  unfold rawDist
  linarith [meet_left x y,meet_right x y]
lemma rawDist_triangle (x y z : Raw) : rawDist x z≤rawDist x y+rawDist y z := by
  have H := meet_trans x y z
  have A := meet_right x y
  have B := meet_left y z
  unfold rawDist
  rcases le_total (meet x y) (meet y z) with hab|hab
  · rw [min_eq_left hab] at H
    linarith
  · rw [min_eq_right hab] at H
    linarith
lemma rawDist_height (x y : Raw) : |ht x-ht y|≤rawDist x y := by
  rw [abs_le]
  unfold rawDist
  constructor <;> linarith [meet_left x y,meet_right x y]
lemma rawDist_eq_zero {x y : Raw} :
    rawDist x y=0 ↔ ht x=ht y ∧ ht x≤shared x.1 y.1 := by
  constructor
  · intro H
    have A := meet_left x y
    have B := meet_right x y
    have C := meet_shared x y
    unfold rawDist at H
    exact ⟨by linarith,by linarith⟩
  · rintro ⟨hh,hs⟩
    unfold rawDist meet
    rw [← hh,min_self,min_eq_left hs]
    ring
lemma rawDist_same (a : Addr) (s t : Ht) :
    rawDist (a,s) (a,t)=|(s:ℝ)-(t:ℝ)| := by
  unfold rawDist meet ht
  rw [shared_self,min_eq_left ((min_le_left _ _).trans s.2.2)]
  rcases le_total s.val t.val with h|h
  · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]
    ring

#print axioms shared_iff
#print axioms rawDist_triangle
end
end ISMean
