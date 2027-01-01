import FiniteSupport
import Gibbs
open MeasureTheory Filter
namespace EPPF
noncomputable section

def shape (n k : ℕ) : List ℕ := if k=0 then [] else (n-k)::List.replicate (k-1) 0

def shapeRatio (P : Law) (n k : ℕ) : ℝ :=
  P.p (shape n k++[0]) / P.p (shape n k)

theorem zero_append (P : Law) (l : List ℕ) (hz : P.p l=0) :
    P.p (l++[0]) = 0 := by
  have H := P.cons l
  have J : 0≤joins P.p l := by
    unfold joins
    exact List.sum_nonneg fun x hx => by obtain ⟨b,hb,rfl⟩:=List.mem_map.mp hx; exact P.nonneg b
  linarith [P.nonneg (l++[0])]

theorem shapeRatio_eq (P : Law) (l : List ℕ) (h : l.Perm (normal l)) :
    P.p (l++[0]) = shapeRatio P (total l) l.length * P.p l := by
  by_cases hz : P.p l=0
  · rw [zero_append P l hz,hz,mul_zero]
  · have h' : l.Perm (shape (total l) l.length) := by
      rwa [normal_eq] at h
    have A := P.symm h'
    have B := P.symm (h'.append_right [0])
    unfold shapeRatio
    rw [B,A]
    have hn : P.p (shape (total l) l.length) ≠ 0 := by rwa [A] at hz
    field_simp

theorem one_positive_shape (R : PaintLaw) (P : Law) (h : Represents R P) (ho : OneAtom R)
    (l : List ℕ) (hp : 0<P.p l) : nonsing l ≤ 1 := by
  by_contra! hh
  have H : ∀ᵐ s ∂R.μ, ¬Eligible s l := by
    filter_upwards [ho] with s H
    intro E
    rcases E with E|⟨hd,E⟩
    · apply H
      intro i hi
      apply E
      have hle : nonsing l ≤ l.length := by
        unfold nonsing
        simpa using Finset.card_filter_le (Finset.univ : Finset (Fin l.length)) (fun j => 0 < l[j])
      omega
    · exact H (fun i hi=>E i (by omega))
  exact (p_pos_iff R P h l).mp hp H

theorem single_one (R : PaintLaw) (P : Law) (h : Represents R P) (ho : OneAtom R) :
    Single P := by
  refine ⟨shapeRatio P,?_⟩
  intro l
  by_cases hz : P.p l=0
  · rw [zero_append P l hz,hz,mul_zero]
  · exact shapeRatio_eq P l (ns_normal l (one_positive_shape R P h ho l
      (lt_of_le_of_ne (P.nonneg l) (Ne.symm hz))))

theorem single_two (R : PaintLaw) (P : Law) (h : Represents R P) (ht : TwoOrDust R) :
    Single P := by
  refine ⟨fun n k => if 2≤k ∧ k<n then 0 else shapeRatio P n k,?_⟩
  intro l
  dsimp only
  split_ifs with H
  · rw [zero_mul]
    apply (p_zero_iff R P h _).mpr
    have hn : 0<nonsing l := by
      by_contra! hh
      have Z : nonsing l=0 := by omega
      exact (not_lt_of_ge ((ns_total l).mp Z).le) H.2
    filter_upwards [ht] with s ⟨hs,hd⟩
    intro E
    rcases E with E|⟨d,E⟩
    · apply hs
      intro i hi
      apply E
      simp only [List.length_append,List.length_singleton]
      omega
    · rcases hd with hz|hh
      · exact (ne_of_gt d) hz
      · apply hh
        intro i hi
        apply E
        simp [ns_append,ns_cons,ns_nil]
        omega
  · have hn : nonsing l≤1 := by
      by_cases hl : l.length≤1
      · have hb : nonsing l ≤ l.length := by
          unfold nonsing
          simpa using Finset.card_filter_le (Finset.univ : Finset (Fin l.length)) (fun j => 0 < l[j])
        omega
      · have htotal : l.length≤total l := by unfold total; omega
        have E : total l=l.length := by omega
        have Z := (ns_total l).mpr E
        omega
    exact shapeRatio_eq P l (ns_normal l hn)
end
end EPPF
