import Spectral
import Covers
open scoped BigOperators
namespace Borsuk8

theorem ip_expand_frame {U : Mat} (hU : Frame U) (u v : Vec) :
    ip u v = ∑ k, ip u (U k)*star (ip v (U k)) := by
  have e : ∑ k, ip u (U k)*star (ip v (U k)) =
      ∑ i, ∑ j, u i*star (v j)*ip (fun k => U k j) (fun k => U k i) := by
    simp only [ip,Fin.sum_univ_three,star_add,star_mul,star_star]
    ring
  rw [e]
  simp only [hU.2,Fin.sum_univ_three]
  unfold ip
  simp only [Fin.sum_univ_three]
  norm_num [show (0:I)≠2 by decide,show (1:I)≠2 by decide,show (2:I)≠0 by decide,show (2:I)≠1 by decide]

theorem cap_overlap_general (ext : ExtendUnit) {T : ℝ} (hT : 1/2<T) (hT1 : T≤1)
    {u v c : Vec} (hu : unit u) (hv : unit v) (hc : unit c)
    (huc : T≤ov u c) (hvc : T≤ov v c) :
    (2*T-1)^2 ≤ ov u v := by
  obtain ⟨U,hU,hc0⟩ := ext c hc
  let a : I→ℂ := fun i=>ip u (U i)
  let b : I→ℂ := fun i=>ip v (U i)
  have ea : ‖a 0‖^2+‖a 1‖^2+‖a 2‖^2=1 := by
    have e := (parseval hU u).trans hu
    simpa [ov,Complex.normSq_eq_norm_sq,Fin.sum_univ_three,add_assoc,a] using e
  have eb : ‖b 0‖^2+‖b 1‖^2+‖b 2‖^2=1 := by
    have e := (parseval hU v).trans hv
    simpa [ov,Complex.normSq_eq_norm_sq,Fin.sum_univ_three,add_assoc,b] using e
  have ha0 : T≤‖a 0‖^2 := by rw [← hc0,ov,Complex.normSq_eq_norm_sq] at huc; exact huc
  have hb0 : T≤‖b 0‖^2 := by rw [← hc0,ov,Complex.normSq_eq_norm_sq] at hvc; exact hvc
  have hn : 0≤T := by linarith
  have h1 : T ≤ ‖a 0‖*‖b 0‖ := by
    have h := mul_le_mul ha0 hb0 hn (_root_.sq_nonneg _)
    have h' : T^2 ≤ (‖a 0‖*‖b 0‖)^2 := by nlinarith
    have hprod := mul_nonneg (norm_nonneg (a 0)) (norm_nonneg (b 0))
    nlinarith
  let A := ‖a 1‖^2+‖a 2‖^2
  let B := ‖b 1‖^2+‖b 2‖^2
  have hA : 0≤A := by dsimp [A]; positivity
  have hB : 0≤B := by dsimp [B]; positivity
  have hA1 : A≤1-T := by dsimp [A]; linarith
  have hB1 : B≤1-T := by dsimp [B]; linarith
  have hAB : A*B ≤ (1-T)^2 := by
    have h := mul_le_mul hA1 hB1 hB (by linarith : 0≤1-T)
    nlinarith
  let L := ‖a 1‖*‖b 1‖+‖a 2‖*‖b 2‖
  have hL : 0≤L := by dsimp [L]; positivity
  have hL2 : L^2≤A*B := by
    dsimp [L,A,B]
    nlinarith [_root_.sq_nonneg (‖a 1‖*‖b 2‖-‖a 2‖*‖b 1‖)]
  have hL1 : L≤1-T := by
    have h := hL2.trans hAB
    nlinarith
  have hep := ip_expand_frame hU u v
  have hsum : ip u v = a 0*star (b 0)+a 1*star (b 1)+a 2*star (b 2) := by
    simpa [a,b,Fin.sum_univ_three,add_assoc] using hep
  have he : a 0*star (b 0) = ip u v-(a 1*star (b 1)+a 2*star (b 2)) := by rw [hsum]; ring
  have hrest := norm_add_le (a 1*star (b 1)) (a 2*star (b 2))
  have hmain := norm_sub_le (ip u v) (a 1*star (b 1)+a 2*star (b 2))
  rw [← he] at hmain
  simp only [norm_mul, norm_star] at hmain hrest
  have hr : 2*T-1≤‖ip u v‖ := by dsimp [L] at hL1; linarith
  rw [ov,Complex.normSq_eq_norm_sq]
  nlinarith [norm_nonneg (ip u v)]

theorem cap_overlap_known (ext : ExtendUnit) : CapOverlap := by
  intro u v c hu hv hc h1 h2
  have h := cap_overlap_general ext (by norm_num : (1/2:ℝ)<21/40) (by norm_num : (21/40:ℝ)≤1) hu hv hc h1 h2
  norm_num at h
  exact h

end Borsuk8
