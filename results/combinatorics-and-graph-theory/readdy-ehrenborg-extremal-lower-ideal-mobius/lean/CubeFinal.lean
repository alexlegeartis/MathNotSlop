import CubeWeights
import IdealEquality
import Peak

noncomputable section
open Finset
open scoped BigOperators
namespace Readdy

variable {r n:ℕ}
lemma cube_pref_abs (hr:2≤r) {k:ℕ} (hk:k≤n) :
    |pref (signed (total (cubeData r n) (cubeWeight r n))) k|=B (r:ℝ) n k := by
  have h : total (cubeData r n) (cubeWeight r n)=cubicalWeights (r:ℝ) n := funext (cube_total r n)
  rw [h]; exact abs_prefix_B (by exact_mod_cast (show 1<r by omega)) hk
lemma cube_prefix_value (hr:2≤r) {k:ℕ} (hk:k≤n) :
    |(idealMu (cubeData r n) (prefixIdeal (cubeData r n) k):ℝ)|=B (r:ℝ) n k := by
  rw [prefix_mu (cube_hmu r n),abs_neg,cube_pref_abs hr hk]

lemma cube_unique_signed (hr:2≤r) (hn:0<n) (σ:ℝ) (hσ:σ=1 ∨ σ= -1)
    (i j:ℕ) (hi:i<(cubeData r n).R) (hj:j<(cubeData r n).R)
    (hei:pref (signed (total (cubeData r n) (cubeWeight r n))) i=σ*B (r:ℝ) n (cutoff r n))
    (hej:pref (signed (total (cubeData r n) (cubeWeight r n))) j=σ*B (r:ℝ) n (cutoff r n)) : i=j := by
  have hpos : 0<B (r:ℝ) n (cutoff r n) := B_pos (by exact_mod_cast (show 1<r by omega)) (cutoff_bounds hr hn).2
  have hσabs : |σ|=1 := by rcases hσ with rfl|rfl <;> norm_num
  have hi' : i≤n := Nat.le_of_lt_succ hi
  have hj' : j≤n := Nat.le_of_lt_succ hj
  have HI := congrArg abs hei
  have HJ := congrArg abs hej
  rw [cube_pref_abs hr hi',abs_mul,hσabs,one_mul,abs_of_pos hpos] at HI
  rw [cube_pref_abs hr hj',abs_mul,hσabs,one_mul,abs_of_pos hpos] at HJ
  rcases (B_peak hr hn hi').2.mp HI with hi1|⟨hir,hin,hiz⟩
  · rcases (B_peak hr hn hj').2.mp HJ with hj1|⟨hjr,hjn,hjz⟩
    · exact hi1.trans hj1.symm
    · subst r n j
      rw [cutoff_exception] at hi1
      subst i
      have h := hei.trans hej.symm
      have ht : total (cubeData 2 1) (cubeWeight 2 1)=cubicalWeights 2 1 := funext (cube_total 2 1)
      rw [ht,prefix_exception_signs.1,prefix_exception_signs.2] at h
      norm_num at h
  · subst r n i
    rcases (B_peak hr hn hj').2.mp HJ with hj1|⟨_,_,hjz⟩
    · rw [cutoff_exception] at hj1
      subst j
      have h := hei.trans hej.symm
      have ht : total (cubeData 2 1) (cubeWeight 2 1)=cubicalWeights 2 1 := funext (cube_total 2 1)
      rw [ht,prefix_exception_signs.1,prefix_exception_signs.2] at h
      norm_num at h
    · exact hjz.symm

-- The exact Ehrenborg–Readdy result is about the actual finite order, not a
-- sequence of hypothetical rank masses. The only other maximizing ideal is
-- the bottom-only ideal of the r=2, n=1 two-atom lattice.
theorem cube_ideal_optimum (r n:ℕ) (hr:2≤r) (hn:0<n) :
    lowerIdeal (prefixIdeal (cubeData r n) (cutoff r n)) ∧
    ∀ I : Finset (Cube r n), lowerIdeal I →
      |(idealMu (cubeData r n) I:ℝ)| ≤ |(idealMu (cubeData r n) (prefixIdeal (cubeData r n) (cutoff r n)):ℝ)| ∧
      (|(idealMu (cubeData r n) I:ℝ)|=|(idealMu (cubeData r n) (prefixIdeal (cubeData r n) (cutoff r n)):ℝ)| ↔
        I=prefixIdeal (cubeData r n) (cutoff r n) ∨ (r=2 ∧ n=1 ∧ I=prefixIdeal (cubeData r n) 0)) := by
  have hk:= (cutoff_bounds hr hn).2
  refine ⟨prefix_ideal _ (Nat.lt_succ_of_le hk),?_⟩
  intro I hI
  rw [cube_prefix_value hr hk]
  have hM : ∀ k<(cubeData r n).R, |pref (signed (total (cubeData r n) (cubeWeight r n))) k|≤B (r:ℝ) n (cutoff r n) := by
    intro k hk'
    rw [cube_pref_abs hr (Nat.le_of_lt_succ hk')]
    exact (B_peak hr hn (Nat.le_of_lt_succ hk')).1
  refine ⟨(weighted_bound (cube_hmu r n) (fun k h=>cube_total_pos hr k h) (fun k h=>cube_couplings hr k h) hI hM).1,?_⟩
  constructor
  · intro he
    obtain ⟨k,hk',hprefix,heq⟩ := ideal_prefix_from_unique_sign (cubeWeight_pos hr) (cube_hmu r n)
      (fun k h=>cube_total_pos hr k h) (fun k h=>cube_couplings hr k h) hI hM he  (fun σ hσ i hi j hj=>cube_unique_signed hr hn σ hσ i j hi hj)
    rw [cube_pref_abs hr (Nat.le_of_lt_succ hk')] at heq
    rcases (B_peak hr hn (Nat.le_of_lt_succ hk')).2.mp heq with he|⟨her,hen,hek⟩
    · exact Or.inl (hprefix.trans (congrArg (prefixIdeal (cubeData r n)) he))
    · exact Or.inr ⟨her,hen,hprefix.trans (congrArg (prefixIdeal (cubeData r n)) hek)⟩
  · rintro (rfl|⟨rfl,rfl,rfl⟩)
    · exact cube_prefix_value hr hk
    · rw [cube_prefix_value (by omega : 2≤2) (by omega : 0≤1),cutoff_exception,B_zero,B_first]
      norm_num

-- Among all nonempty rank selections [1,k], the cutoff is the unique maximizer.
theorem cube_nonempty_prefix_unique {r n:ℕ} (hr:2≤r) (hn:0<n) {k:ℕ} (hk1:1≤k) (hk:k≤n)
    (hne:k≠cutoff r n) :
    |(idealMu (cubeData r n) (prefixIdeal (cubeData r n) k):ℝ)| <
      |(idealMu (cubeData r n) (prefixIdeal (cubeData r n) (cutoff r n)):ℝ)| := by
  rw [cube_prefix_value hr hk,cube_prefix_value hr (cutoff_bounds hr hn).2]
  exact cutoff_unique_nonempty hr hn hk1 hk hne

end Readdy
