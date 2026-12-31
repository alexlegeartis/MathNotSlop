import Certificate
import Tail
import Mathlib.Algebra.Order.Floor.Semiring

namespace ST
open Set Filter
open scoped Topology BigOperators
set_option maxRecDepth 3000
noncomputable section

/-- Normalize the second derivative by the positive 2 exp(-t). -/
def V (t n : ℝ) : ℝ := n^3*(n^2*t-2)*Real.exp (-((n^2-1)*t))

theorem V_summable {t : ℝ} (ht : 0<t) : Summable (fun k : ℕ => V t (N k)) := by
  have he : (fun k : ℕ=>V t (N k)) =
    (fun k => (t*Real.exp t)*kpow 5 t k-(2*Real.exp t)*kpow 3 t k) := by
    funext k
    unfold V kpow
    rw [show -(((N k)^2-1)*t)=t+(-(N k)^2*t) by ring,Real.exp_add]
    ring
  rw [he]
  exact ((kpow_summable 5 ht).mul_left _).sub ((kpow_summable 3 ht).mul_left _)

theorem A2_norm {t : ℝ} (ht : 0<t) :
    A2 t = 2*Real.exp (-t)*(∑' k : ℕ, V t (N k)) := by
  rw [A2_tsum ht,← tsum_mul_left,← tsum_mul_left]
  congr 1
  funext k
  unfold V
  rw [show -(((N k)^2-1)*t)=t+(-(N k)^2*t) by ring,Real.exp_add]
  have he : Real.exp (-t)*Real.exp t=1 := by rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]
  calc
    _ = (2*((N k)^3*(t*(N k)^2-2)*Real.exp (-(N k)^2*t)))*1 := by ring
    _ = (2*((N k)^3*(t*(N k)^2-2)*Real.exp (-(N k)^2*t)))*(Real.exp (-t)*Real.exp t) := by rw [he]
    _ = _ := by ring

theorem V_tail_le {t n : ℝ} (ht1 : 1/2≤t) (ht2 : t≤6/5) (hn : 6≤n) :
    0≤V t n ∧ V t n≤cap n := by
  have hn0 : 0≤n := by linarith
  have hnt : 0≤n^2*t-2 := by
    have hh := mul_le_mul_of_nonneg_right (show 36≤n^2 by nlinarith) (show 0≤t by linarith)
    nlinarith
  have hpoly : n^3*(n^2*t-2)≤(6/5)*n^5 := by
    have hh := mul_le_mul_of_nonneg_left ht2 (sq_nonneg n)
    have hh' := mul_le_mul_of_nonneg_left (show n^2*t-2 ≤ n^2*(6/5) by linarith) (pow_nonneg hn0 3)
    nlinarith
  have hx : Real.exp (-((n^2-1)*t))≤Real.exp (-((n^2-1)/2)) := by
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonneg_left ht1 (show 0≤n^2-1 by nlinarith)
    nlinarith
  unfold V cap
  exact ⟨mul_nonneg (mul_nonneg (pow_nonneg hn0 _) hnt) (Real.exp_pos _).le,
    mul_le_mul hpoly hx (Real.exp_pos _).le (by positivity)⟩

theorem V_tail_bound {t : ℝ} (ht1 : 1/2≤t) (ht2 : t≤6/5) :
    (∑' k : ℕ, V t (N (k+5)))<1/1000 := by
  have hs := (summable_nat_add_iff 5).2 (V_summable (by linarith : 0<t))
  have hle (k : ℕ) : V t (N (k+5))≤cap ((k:ℝ)+6) := by
    rw [show N (k+5)=(k:ℝ)+6 by unfold N; push_cast; ring]
    exact (V_tail_le ht1 ht2 (by linarith [Nat.cast_nonneg (α:=ℝ) k])).2
  exact (Summable.tsum_le_tsum hle hs cap_summable).trans_lt cap_sum_bound

theorem grid_exists {t : ℝ} (ht1 : 1/2≤t) (ht2 : t≤6/5) :
    ∃ i : ℕ, 200 ≤ i ∧ i < 480 ∧ (i:ℝ)/D≤t ∧ t≤((i:ℝ)+1)/D := by
  let k := ⌊400*t⌋₊
  have ht0 : 0≤400*t := by linarith
  have hkl := Nat.floor_le ht0
  have hku := Nat.lt_floor_add_one (400*t)
  change (k:ℝ)≤400*t at hkl
  change 400*t<(k:ℝ)+1 at hku
  have hk : 200 ≤ k := Nat.le_floor (by norm_num; linarith)
  by_cases hh : k < 480
  · exact ⟨k,hk,hh,by norm_num [D]; linarith,by norm_num [D]; linarith⟩
  · have hh' : (480:ℝ)≤k := by exact_mod_cast le_of_not_gt hh
    exact ⟨479,by norm_num,by norm_num,by norm_num [D]; linarith,by norm_num [D]; linarith⟩

theorem compact_term_bound {t : ℝ} {i n : ℕ} (ht1 : 1/2≤t)
    (hi : 200 ≤ i) (hl : (i:ℝ)/D≤t) (hu : t≤((i:ℝ)+1)/D) (hn : 2 ≤ n) :
    (D:ℝ)*(Scale:ℝ)*V t n ≤ (compactTerm i n:ℝ) := by
  have hn' : 2≤(n:ℝ) := by exact_mod_cast hn
  have hi' : 200≤(i:ℝ) := by exact_mod_cast hi
  have hD : 0<(D:ℝ) := by norm_num [D]
  have hSc : 0<(Scale:ℝ) := by norm_num [Scale]
  have hpoly : 0≤(n:ℝ)^2*t-2 := by
    have hh := mul_le_mul_of_nonneg_right (show 4≤(n:ℝ)^2 by nlinarith) (show 0≤t by linarith)
    nlinarith
  have he1 : (D:ℝ)*((n:ℝ)^2*t-2) ≤ (n:ℝ)^2*((i:ℝ)+1)-2*(D:ℝ) := by
    have hh := (le_div_iff₀ hD).mp hu
    have hh' := mul_le_mul_of_nonneg_left hh (sq_nonneg (n:ℝ))
    nlinarith
  have he2 : (Scale:ℝ)*Real.exp (-(((n:ℝ)^2-1)*t))≤(E ((n^2-1)*i):ℝ) := by
    have hn2 : 1 ≤ n^2 := by nlinarith
    have hh := E_upper ((n^2-1)*i)
    push_cast [Nat.cast_sub hn2] at hh
    apply le_trans _ hh
    apply mul_le_mul_of_nonneg_left _ hSc.le
    apply Real.exp_le_exp.mpr
    have hh' := mul_le_mul_of_nonneg_left hl (show 0≤(n:ℝ)^2-1 by nlinarith)
    rw [← mul_div_assoc] at hh'
    linarith
  have hn2 : 2*D ≤ n^2*(i+1) := by
    have h1 : 4≤n^2 := by nlinarith
    have h2 := Nat.mul_le_mul h1 (show 201 ≤ i + 1 by omega)
    norm_num [D] at h2 ⊢
    omega
  unfold compactTerm V
  push_cast [Nat.cast_sub hn2]
  have hh := mul_le_mul he1 he2 (by positivity) ((mul_nonneg hD.le hpoly).trans he1)
  have hP := mul_le_mul_of_nonneg_left hh (pow_nonneg (Nat.cast_nonneg n) 3)
  nlinarith

theorem compact_sum_bound {t : ℝ} (ht1 : 1/2≤t) (ht2 : t≤6/5) :
    t-2+V t 2+V t 3+V t 4+V t 5+1/1000<0 := by
  obtain ⟨i,hi,hu,hl,hr⟩ := grid_exists ht1 ht2
  have hD : 0<(D:ℝ) := by norm_num [D]
  have hSc : 0<(Scale:ℝ) := by norm_num [Scale]
  have hc := compact_certificate i hi hu
  have his : i+1 ≤ 2*D := by norm_num [D]; omega
  have hix : i ≤ 2*D := by omega
  unfold compactGood compactSum at hc
  have hh : (↑(compactTerm i 2):ℝ)+↑(compactTerm i 3)+↑(compactTerm i 4)+↑(compactTerm i 5)
      +(D:ℝ)*(Scale:ℝ)/1000 < (2*(D:ℝ)-(i:ℝ)-1)*(Scale:ℝ) := by
    have hcast : ((compactTerm i 2+compactTerm i 3+compactTerm i 4+compactTerm i 5+D*Scale/1000:ℕ):ℝ)<
      ((2*D-i-1)*Scale:ℕ) := by exact_mod_cast hc
    have hconst : ((D*Scale/1000:ℕ):ℝ)=(D:ℝ)*(Scale:ℝ)/1000 := by norm_num [D,Scale]
    rw [Nat.cast_mul,Nat.cast_sub (show 1≤2*D-i by omega),Nat.cast_sub hix,Nat.cast_one,
      Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_add,Nat.cast_add,Nat.cast_add,hconst] at hcast
    exact hcast
  have h₂ := compact_term_bound ht1 hi hl hr (n:=2) le_rfl
  have h₃ := compact_term_bound ht1 hi hl hr (n:=3) (by norm_num)
  have h₄ := compact_term_bound ht1 hi hl hr (n:=4) (by norm_num)
  have h₅ := compact_term_bound ht1 hi hl hr (n:=5) (by norm_num)
  change (400:ℝ)*1000000000*V t 2≤_ at h₂
  change (400:ℝ)*1000000000*V t 3≤_ at h₃
  change (400:ℝ)*1000000000*V t 4≤_ at h₄
  change (400:ℝ)*1000000000*V t 5≤_ at h₅
  change _+(400:ℝ)*1000000000/1000<(2*400-(i:ℝ)-1)*1000000000 at hh
  change t≤((i:ℝ)+1)/400 at hr
  linarith only [hh,h₂,h₃,h₄,h₅,hr]

theorem A2_compact {t : ℝ} (ht1 : 1/2≤t) (ht2 : t≤6/5) : A2 t<0 := by
  have ht : 0<t := by linarith
  rw [A2_norm ht]
  apply mul_neg_of_pos_of_neg (mul_pos (by norm_num) (Real.exp_pos _))
  have hs := (V_summable ht).sum_add_tsum_nat_add 5
  have hsum : ∑ i ∈ Finset.range 5, V t (N i) = V t 1+V t 2+V t 3+V t 4+V t 5 := by
    norm_num [Finset.sum_range_succ,N]
  rw [← hs,hsum]
  have h := compact_sum_bound ht1 ht2
  have ht' := V_tail_bound ht1 ht2
  have hV : V t 1=t-2 := by unfold V; norm_num
  rw [hV]
  linarith

end
end ST
