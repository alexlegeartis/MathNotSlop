import Solution
import Decrease
open Filter Set Topology Function
namespace Dar
noncomputable section
def Decreasing (f : ℝ→ℝ) : Prop := ∀ x y : ℝ, 0<x → x≤y → f y≤f x
def splice (ψ : ℝ→ℝ) (R x : ℝ) := seed ψ (max R x)
lemma splice_bound {ψ : ℝ→ℝ} {B : ℝ} (hb : ∀ s,|ψ s|≤B) (R : ℝ) : Bounded (splice ψ R) B :=
  fun x _=>hb (phase (max R x))
lemma splice_drop {ψ : ℝ→ℝ} {L : NNReal} {m R : ℝ}
    (hl : LipschitzWith L ψ) (hm : 0<m) (hb : ∀ t,m≤ψ t)
    (hR : 2≤R) (hLR : (L:ℝ)≤m*Real.log R*Real.log 2) :
    Decreasing (fun x=>splice ψ R x/x) := by
  intro x y hx hxy
  change splice ψ R y/y≤splice ψ R x/x
  have hy : 0<y := hx.trans_le hxy
  have hRp : 0<R := by linarith
  by_cases hxR : R≤x
  · have hyR := hxR.trans hxy
    simpa [splice,seed,max_eq_right hxR,max_eq_right hyR] using seed_drop hl hm hb hR hLR hxR hxy
  · have hxR' : x<R := lt_of_not_ge hxR
    by_cases hyR : R≤y
    · have h := seed_drop hl hm hb hR hLR (le_rfl : R≤R) hyR
      unfold splice seed
      rw [max_eq_left hxR'.le,max_eq_right hyR]
      exact h.trans (div_le_div_of_nonneg_left (hm.trans_le (hb (phase R))).le hx hxR'.le)
    · unfold splice seed
      rw [max_eq_left hxR'.le,max_eq_left (le_of_not_ge hyR)]
      exact div_le_div_of_nonneg_left (hm.trans_le (hb (phase R))).le hx hxy
lemma jump_mono {x y : ℝ} (hx : 0<x) (hxy : x≤y) (n : ℕ) : jump x n≤ jump y n := by
  unfold jump
  have hy := hx.trans_le hxy
  exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
lemma K_drop {g : ℝ→ℝ} {B : ℝ} (hg : Bounded g B) (hd : Decreasing (fun x=>g x/x)) :
    Decreasing (fun x=>K g x/x) := by
  intro x y hx hxy
  have hy := hx.trans_le hxy
  have Hx := K_div_sum hg hx
  have Hy := K_div_sum hg hy
  change K g y/y≤K g x/x
  rw [←Hx.tsum_eq,←Hy.tsum_eq]
  exact Hy.summable.tsum_le_tsum (fun n=>hd _ _ (jump_pos hx n) (jump_mono hx hxy n)) Hx.summable
lemma iter_drop {g : ℝ→ℝ} {B : ℝ} (hg : Bounded g B) (hd : Decreasing (fun x=>g x/x)) (n : ℕ) :
    Decreasing (fun x=>iter g n x/x) := by
  induction n with
  | zero => exact hd
  | succ n ih => simp only [iter_succ]; exact K_drop (iter_bound hg n) ih
lemma splice_eventual {ψ : ℝ→ℝ} {B : ℝ} (hb : ∀ s,|ψ s|≤B) {R x : ℝ} (hx : 0<x) :
    ∀ᶠ n in atTop, iter (splice ψ R) n x=iter (seed ψ) n x := by
  obtain ⟨N,hN⟩ := exists_nat_gt ((R-x)/x^2)
  have he : R≤x+(N:ℝ)*x^2 := by
    have H := (div_lt_iff₀ (sq_pos_of_pos hx)).mp hN
    linarith
  filter_upwards [eventually_ge_atTop N] with n hn
  have H : ∀ y≥x+((0+n:ℕ):ℝ)*x^2, |splice ψ R y-seed ψ y|≤0 := by
    intro y hy
    have hny : R≤y := he.trans ((add_le_add (le_refl x) (mul_le_mul_of_nonneg_right
      (show (N:ℝ)≤(n:ℝ) from by exact_mod_cast hn) (sq_nonneg x))).trans (by simpa using hy))
    simp [splice,max_eq_right hny]
  have J := iter_pull (splice_bound hb R) (seed_bound hb) hx n 0 H x (by simp)
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm J (abs_nonneg _)))
lemma sol_decreasing_lip {ψ : ℝ→ℝ} {L : NNReal} (hp : Function.Periodic ψ 1)
    (hl : LipschitzWith L ψ) (hpos : ∀ s,0<ψ s) : Decreasing (sol ψ) := by
  have hc := hl.continuous
  obtain ⟨B,m,hm0,hm,hb⟩ := profile_bounds hp hc hpos
  have hP : 0<m*Real.log 2 := mul_pos hm0 log_two_pos
  obtain ⟨R,hR,hlog⟩ := ((eventually_ge_atTop (2:ℝ)).and
    (Real.tendsto_log_atTop.eventually (eventually_ge_atTop ((L:ℝ)/(m*Real.log 2))))).exists
  have hLR : (L:ℝ)≤m*Real.log R*Real.log 2 := by
    have H := (div_le_iff₀ hP).mp hlog
    linarith only [H,show Real.log R*(m*Real.log 2)=m*Real.log R*Real.log 2 by ring]
  have hd := splice_drop hl hm0 hm hR hLR
  have H (x : ℝ) (hx : 0<x) :
      Tendsto (fun n=>iter (splice ψ R) n x/x) atTop (𝓝 (sol ψ x)) := by
    refine ((factor_tendsto hp hc hb hx).div_const x).congr' ?_
    exact (splice_eventual hb (R:=R) hx).mono fun n hn=>congrArg (fun z : ℝ=>z/x) hn.symm
  intro x y hx hxy
  exact le_of_tendsto_of_tendsto' (H y (hx.trans_le hxy)) (H x hx)
    (fun n=>iter_drop (splice_bound hb R) hd n x y hx hxy)
lemma sol_decreasing {ψ : ℝ→ℝ} (hp : Function.Periodic ψ 1) (hc : ContDiff ℝ 1 ψ)
    (hpos : ∀ s,0<ψ s) : Decreasing (sol ψ) := by
  obtain ⟨L,hL⟩ := periodic_lip hp hc
  exact sol_decreasing_lip hp hL hpos
def path (x : ℝ) (n : ℕ) := (fun t : ℝ=>t*(t+1))^[n] x
lemma path_zero (x : ℝ) : path x 0=x := rfl
lemma path_succ (x : ℝ) (n : ℕ) : path x (n+1)=path x n*(path x n+1) :=
  Function.iterate_succ_apply' (fun t : ℝ=>t*(t+1)) n x
lemma path_lower {x : ℝ} (hx : 0<x) (n : ℕ) : x+(n:ℝ)*x^2≤path x n := by
  induction n with
  | zero => simp [path_zero]
  | succ n ih =>
    have H : x≤path x n := (le_add_of_nonneg_right (by positivity)).trans ih
    have hs : x^2≤(path x n)^2 := sq_le_sq' (by linarith) H
    rw [path_succ,Nat.cast_succ]; nlinarith
lemma path_pos {x : ℝ} (hx : 0<x) (n : ℕ) : 0<path x n :=
  hx.trans_le ((le_add_of_nonneg_right (by positivity : 0≤(n:ℝ)*x^2)).trans (path_lower hx n))
lemma path_tendsto {x : ℝ} (hx : 0<x) : Tendsto (path x) atTop atTop := by
  apply tendsto_atTop.2
  intro M
  obtain ⟨N,hN⟩ := exists_nat_gt ((M-x)/x^2)
  have H := (div_lt_iff₀ (sq_pos_of_pos hx)).mp hN
  filter_upwards [eventually_ge_atTop N] with n hn
  have hh : (N:ℝ)≤(n:ℝ) := by exact_mod_cast hn
  have H' := mul_le_mul_of_nonneg_right hh (sq_nonneg x)
  exact (by linarith : M≤x+(n:ℝ)*x^2).trans (path_lower hx n)
lemma path_ratio {x y c : ℝ} (hx : 0<x) (hc : 1≤c) (hxy : c*x≤y) (n : ℕ) :
    c*path x n≤path y n := by
  induction n with
  | zero => exact hxy
  | succ n ih =>
    have hxp := path_pos hx n
    have H : path x n≤path y n :=
      (le_mul_of_one_le_left hxp.le hc).trans ih
    rw [path_succ,path_succ,←mul_assoc]
    exact mul_le_mul ih (by linarith) (by linarith) (hxp.trans_le H).le
lemma eq_step {f : ℝ→ℝ} (h : Equation f) (hd : Decreasing f) {x y : ℝ}
    (hx : 0<x) (hxy : x≤y) (he : f x=f y) : f (x*(x+1))=f (y*(y+1)) := by
  have h1 := h x hx
  have h2 := h y (hx.trans_le hxy)
  have h3 := hd (x+1) (y+1) (by linarith) (by linarith)
  have h4 := hd (x*(x+1)) (y*(y+1)) (by positivity) (by
    exact mul_le_mul hxy (by linarith) (by linarith) (hx.trans_le hxy).le)
  linarith
lemma path_eq {f : ℝ→ℝ} (h : Equation f) (hd : Decreasing f) {x y : ℝ}
    (hx : 0<x) (hxy : x≤y) (he : f x=f y) (n : ℕ) : f (path x n)=f (path y n) := by
  induction n with
  | zero => exact he
  | succ n ih =>
    rw [path_succ,path_succ]
    exact eq_step h hd (path_pos hx n) (by simpa only [one_mul] using path_ratio hx (le_rfl : (1:ℝ)≤1) (by simpa using hxy) n) ih
theorem strict_from_RV {f : ℝ→ℝ} (hf : Positive f) (h : Equation f) (hd : Decreasing f)
    (hr : RV f (-1)) : ∀ x y : ℝ, 0<x → x<y → f y<f x := by
  intro x y hx hxy
  by_contra! hle
  have he : f x=f y := le_antisymm hle (hd x y hx hxy.le)
  let c := y/x
  have hc : 1<c := (lt_div_iff₀ hx).mpr (by linarith)
  have hce : c*x=y := div_mul_cancel₀ _ hx.ne'
  have H := (hr c (zero_lt_one.trans hc)).comp (path_tendsto hx)
  have hc' : c^(-1:ℝ)<1 := by rw [Real.rpow_neg_one]; exact inv_lt_one_of_one_lt₀ hc
  obtain ⟨n,hn⟩ := (H.eventually (gt_mem_nhds hc')).exists
  have Hn := path_ratio hx hc.le hce.le n
  have hp := path_pos hx n
  have E := path_eq h hd hx hxy.le he n
  have hmono := hd (c*path x n) (path y n) (mul_pos (zero_lt_one.trans hc) hp) Hn
  rw [←E] at hmono
  have Hratio : 1≤f (c*path x n)/f (path x n) := (one_le_div (hf _ hp)).mpr hmono
  exact (not_lt_of_ge Hratio) hn
/-- The same constructed solution for C¹ periodic profiles is strictly decreasing. -/
theorem construction_strict (ψ : ℝ→ℝ) (hp : Function.Periodic ψ 1)
    (hc : ContDiff ℝ 1 ψ) (hpos : ∀ s,0<ψ s) :
    ∀ x y : ℝ, 0<x → x<y → sol ψ y<sol ψ x := by
  obtain ⟨B,m,hm0,hm,hb⟩ := profile_bounds hp hc.continuous hpos
  exact strict_from_RV (fun x hx=>div_pos (hm0.trans_le (factor_lower hp hc.continuous hb hm x hx)) hx)
    (sol_equation hp hc.continuous hb) (sol_decreasing hp hc hpos) (sol_rv hp hc.continuous hb hm0 hm)
end
end Dar
