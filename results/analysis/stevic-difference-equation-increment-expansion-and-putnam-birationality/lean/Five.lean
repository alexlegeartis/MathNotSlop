import Third
import Shift
open Filter Set Topology Asymptotics
noncomputable section
namespace Stevic
def L (r C : ℝ) := B r/2-D r-E r C
def G (r C : ℝ) := model5 (A r) (B r) C (-D r) (L r C)

theorem final_compare (r C : ℝ) :
    Big 1 3 (fun n=>G r C (n+1)-G r C n-(w2 r C n-B r*(invN n)^2)) := by
  have h1 := Big.weaken (Big.const_mul log_second (B r)) (by decide : 0≤1) (by decide : 3≤3)
  have h2 := Big.weaken (Big.const_mul (Big.mul log_first invN_succ_big) (-D r))
    (by decide : 0≤1) (by decide : 3≤3)
  have h3 := Big.weaken (Big.const_mul (Big.mul invN_big inv_diff) (-D r))
    (by decide : 0≤1) (by decide : 3≤3)
  have h4 := Big.mul (affine_log_big (-D r) (L r C)) inv_second
  apply Big.congr (Big.add (Big.add (Big.add h1 h2) h3) h4)
  exact Eventually.of_forall (fun n=>by
    unfold G model5 L w2 w1
    push_cast
    ring)

theorem expansion {r : ℝ} {x : ℕ → ℝ} (h : Sol r x) (hr : 0<r) (hr1 : r<1) :
    ∃ C : ℝ, Big 2 2 (fun n=>x n-G r C n) := by
  obtain ⟨C,hlim,hC⟩ := constant_limit h hr hr1
  have hc' : Big 1 1 (fun n=>x n-A r*(n:ℝ)-S r C n) := by
    apply Big.congr hC
    exact Eventually.of_forall (fun n=>by unfold S; ring)
  have hd := (third_increment h hr hr1 hc').shift
  have hw := Big.weaken (w2_shift r C) (by decide : 1≤2) (by decide : 3≤3)
  have hg := Big.weaken (final_compare r C) (by decide : 1≤2) (by decide : 3≤3)
  have hdelta : Big 2 3 (fun n=>(x (n+1)-G r C (n+1))-(x n-G r C n)) := by
    apply Big.congr (Big.sub (Big.add hd hw) hg)
    exact Eventually.of_forall (fun n=>by simp [d]; ring)
  obtain ⟨c,tc,hc⟩ := tail_by_barrier (e:=fun n=>x n-G r C n) (by decide : 0<2) hdelta log2_bar
  have H := Big.mul (affine_log_big (-D r) (L r C)) invN_big
  have hG := H.tendsto_zero (by decide)
  have hL := hC.tendsto_zero (by decide)
  have he : Tendsto (fun n=>x n-G r C n) atTop (𝓝 0) := by
    have H' := hL.sub hG
    simp only [sub_zero] at H'
    exact H'.congr (fun n=>by unfold G model5; ring)
  have hc0 := tendsto_nhds_unique tc he
  refine ⟨C,?_⟩
  simpa [hc0] using hc

theorem half_expansion {x : ℕ → ℝ} (h : Sol (1/2) x) :
    ∃ C : ℝ, Big 2 2 (fun n=>x n-model5 2 (3/2) C (9/8) (3*C/4-37/8) n) := by
  obtain ⟨C,hC⟩ := expansion h (by norm_num) (by norm_num)
  refine ⟨C,?_⟩
  apply Big.congr hC
  exact Eventually.of_forall (fun n=>by unfold G model5 L E D B A C2 C3; norm_num <;> ring <;> simp)

theorem positive_shift {r : ℝ} {x : ℕ → ℝ} (h : Sol r x) (hr : 0<r) (hr1 : r<1) :
    ∃ (m : ℕ) (a b c d l : ℝ), 0<a ∧ 0<b ∧ 0<c ∧ 0<d ∧ 0<l ∧
      Sol r (fun n=>x (n+m)) ∧ Big 2 2 (fun n=>x (n+m)-model5 a b c d l n) := by
  obtain ⟨C,hC⟩ := expansion h hr hr1
  have hA := A_pos hr1
  have hB : 0<B r := by unfold B C2; exact mul_pos (by positivity) (pow_pos hA 2)
  have hD : 0< -D r := by unfold D; rw [neg_div,neg_neg]; exact div_pos (pow_pos hB 2) hA
  obtain ⟨m,hm⟩ := exists_nat_gt (max (-C/A r) (-L r C/B r))
  have hc : 0<C+A r*(m:ℝ) := by
    have H := (div_lt_iff₀ hA).1 ((le_max_left _ _).trans_lt hm)
    linarith
  have hl : 0<L r C+B r*(m:ℝ) := by
    have H := (div_lt_iff₀ hB).1 ((le_max_right _ _).trans_lt hm)
    linarith
  refine ⟨m,A r,B r,C+A r*m,-D r,L r C+B r*m,hA,hB,hc,hD,hl,?_,?_⟩
  · exact ⟨fun n=>h.1 _,fun n=>by
      have H := h.2 (n+m)
      simpa only [add_assoc,add_left_comm,add_comm] using H⟩
  · exact shift_model5 hC m

end Stevic
