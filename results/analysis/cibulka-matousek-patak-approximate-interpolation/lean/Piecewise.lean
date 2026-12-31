import Source
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Defs
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Finset Polynomial Classical
open scoped BigOperators
namespace CMP

def loNode {n:ℕ} (l:Fin (n-1)) : Fin n := ⟨l,by omega⟩
def hiNode {n:ℕ} (l:Fin (n-1)) : Fin n := ⟨(l:ℕ)+1,by omega⟩

def truncPoly {n:ℕ} (p:ℕ) (x:QV n) (l:Fin (n-1)) (j:Fin n) : ℚ[X] :=
    if (l:ℕ)<(j:ℕ) then (Polynomial.C (x j)-Polynomial.X)^p else 0

def piece {m k:ℕ} (x:QV (m+k)) (a:QV m) (l:Fin (m+k-1)) : ℚ[X] :=
    ∑ i,∑ j, Polynomial.C (a i*D x i j)*truncPoly (k-1) x l j

lemma eval_truncPoly {n:ℕ} {x:QV n} (hx:StrictMono x) {p:ℕ} (hp:0<p)
    {l:Fin (n-1)} {j:Fin n} {t:ℝ} (ht:t∈Icc (x (loNode l):ℝ) (x (hiNode l):ℝ)) :
    (truncPoly p x l j).eval₂ (algebraMap ℚ ℝ) t = trunc p x t j := by
  unfold truncPoly trunc
  by_cases h:(l:ℕ)<(j:ℕ)
  · rw [if_pos h]
    have horder:hiNode l ≤ j := by change (l:ℕ)+1 ≤ (j:ℕ); omega
    have hj:(t:ℝ) ≤ (x j:ℝ) := ht.2.trans (by exact_mod_cast hx.monotone horder)
    rw [max_eq_left (sub_nonneg.mpr hj)]
    simp
  · rw [if_neg h]
    have horder:j ≤ loNode l := by change (j:ℕ) ≤ (l:ℕ); omega
    have hj:(x j:ℝ) ≤ t := (show (x j:ℝ) ≤ (x (loNode l):ℝ) by exact_mod_cast hx.monotone horder).trans ht.1
    rw [max_eq_right (sub_nonpos.mpr hj),zero_pow hp.ne']
    simp

lemma eval_piece {m k:ℕ} {x:QV (m+k)} (hx:StrictMono x) (hk:2 ≤ k) (a:QV m)
    {l:Fin (m+k-1)} {t:ℝ} (ht:t∈Icc (x (loNode l):ℝ) (x (hiNode l):ℝ)) :
    (piece x a l).eval₂ (algebraMap ℚ ℝ) t=dot (rvec a) (spline x t) := by
  unfold piece
  rw [Polynomial.eval₂_finset_sum]
  unfold dot rvec spline mv rmat
  apply Finset.sum_congr rfl
  intro i hi
  rw [Polynomial.eval₂_finsetSum]
  unfold dot
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Polynomial.eval₂_mul,Polynomial.eval₂_C,eval_truncPoly hx (show 0<k-1 by omega) ht]
  push_cast
  exact mul_assoc _ _ _

lemma cover_interval {m k:ℕ} {x:QV (m+k)} (hx:StrictMono x) (hk:2 ≤ k)
    {t:ℝ} (ht:t∈Icc (x (firstNode (m:=m) (show 0<k by omega)):ℝ)
      (x (lastNode (m:=m) (show 0<k by omega)):ℝ)) :
    ∃ l:Fin (m+k-1),t∈Icc (x (loNode l):ℝ) (x (hiNode l):ℝ) := by
  let S:Finset (Fin (m+k)) := Finset.univ.filter fun j=>t ≤ (x j:ℝ)
  have hSne:S.Nonempty:=⟨lastNode (by omega),Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht.2⟩⟩
  let j:=S.min' hSne
  have hjS:j∈S:=Finset.min'_mem _ _
  have hj:t ≤ (x j:ℝ):=(Finset.mem_filter.mp hjS).2
  by_cases hj0:(j:ℕ)=0
  · let l:Fin (m+k-1):=⟨0,by omega⟩
    have hjl: j=loNode l := Fin.ext hj0
    refine ⟨l,?_⟩
    have hL:loNode l=firstNode (show 0<k by omega):=rfl
    have hH:loNode l ≤ hiNode l := by change (l:ℕ) ≤ (l:ℕ)+1; omega
    refine ⟨by rw [hL]; exact ht.1,?_⟩
    have hh : t ≤ (x (loNode l):ℝ) := by rwa [←hjl]
    exact hh.trans (by exact_mod_cast hx.monotone hH)
  · let l:Fin (m+k-1):=⟨(j:ℕ)-1,by omega⟩
    have hhi:hiNode l=j := by ext; change (j:ℕ)-1+1=(j:ℕ); omega
    refine ⟨l,?_,by rwa [hhi]⟩
    by_contra! hn
    have hmem:loNode l∈S:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn.le⟩
    have hmin:j ≤ loNode l:=Finset.min'_le _ _ hmem
    change (j:ℕ) ≤ (j:ℕ)-1 at hmin
    omega

/-- Explicit piecewise-polynomial characterization of the query test.
The oracle may test each of exactly n-1 compact knot intervals, without
approximating roots or ignoring zeros. -/
theorem piecewise_nonneg_iff {m k:ℕ} {x:QV (m+k)} (hx:StrictMono x) (hk:2 ≤ k)
    (hKS:KnownKS (show 0<k by omega) x) (a:QV m) :
    rvec a∈Acone x ↔ ∀ l:Fin (m+k-1), ∀ t∈Icc (x (loNode l):ℝ) (x (hiNode l):ℝ),
      0 ≤ (piece x a l).eval₂ (algebraMap ℚ ℝ) t := by
  constructor
  · intro ha l t ht
    rw [eval_piece hx hk a ht]
    exact ha t
  · intro h t
    by_cases ht:t∈Icc (x (firstNode (m:=m) (show 0<k by omega)):ℝ)
      (x (lastNode (m:=m) (show 0<k by omega)):ℝ)
    · obtain ⟨l,hl⟩:=cover_interval hx hk ht
      rw [←eval_piece hx hk a hl]
      exact h l t hl
    · have ht':t<(x (firstNode (m:=m) (show 0<k by omega)):ℝ) ∨
          (x (lastNode (m:=m) (show 0<k by omega)):ℝ)<t := by
        simp only [Set.mem_Icc,not_and_or,not_le] at ht
        exact ht
      rw [spline_zero_outside hx hKS ht',dot_zero]

lemma natDegree_truncPoly {n:ℕ} (x:QV n) (p:ℕ) (l:Fin (n-1)) (j:Fin n) :
    (truncPoly p x l j).natDegree ≤ p := by
  unfold truncPoly
  split
  · apply Polynomial.natDegree_pow_le.trans
    have h: (Polynomial.C (x j)-Polynomial.X).natDegree ≤ 1 := by
      exact (Polynomial.natDegree_sub_le _ _).trans (by simp)
    simpa using Nat.mul_le_mul_left p h
  · simp

lemma natDegree_piece {m k:ℕ} (x:QV (m+k)) (a:QV m) (l:Fin (m+k-1)) :
    (piece x a l).natDegree ≤ k-1 := by
  unfold piece
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i hi
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro j hj
  apply Polynomial.natDegree_mul_le.trans
  rw [Polynomial.natDegree_C,zero_add]
  exact natDegree_truncPoly x (k-1) l j

#print axioms piecewise_nonneg_iff
#print axioms natDegree_piece
end CMP
