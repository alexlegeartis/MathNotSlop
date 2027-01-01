import Near

noncomputable section
open Filter Finset Set Real
open scoped BigOperators Topology
namespace DivisorMode
lemma count_as_ratio (N:ℕ→ℕ→ℕ) {x k:ℕ} (hx:0<x) (hl:0<lam x) :
    (N x k:ℝ)=ratioCount N x k*((x:ℝ)*pois (lam x) k) :=by
  unfold ratioCount; exact (div_mul_cancel₀ _ (mul_ne_zero (by positivity) (pois_pos hl k).ne')).symm
lemma left_compare {N:ℕ→ℕ→ℕ} {x k:ℕ} (hx:0<x) (hl:0<lam x) (h:N x k≤N x (k+1)) :
    ((k:ℝ)+1-lam x)*ratioCount N x k ≤ lam x*(ratioCount N x (k+1)-ratioCount N x k):=by
  have br:(N x k:ℝ)≤N x (k+1):=by exact_mod_cast h
  rw [count_as_ratio N hx hl,count_as_ratio N hx hl,pois_succ hl] at br
  have hpos:0<(x:ℝ)*pois (lam x) k:=by exact mul_pos (by positivity) (pois_pos hl k)
  have he:ratioCount N x (k+1)*((x:ℝ)*(lam x/((k:ℝ)+1)*pois (lam x) k))=
      (ratioCount N x (k+1)*(lam x/((k:ℝ)+1)))*((x:ℝ)*pois (lam x) k):=by ring
  rw [he] at br
  have H:ratioCount N x k≤ratioCount N x (k+1)*(lam x/((k:ℝ)+1)):=(mul_le_mul_iff_left₀ hpos).mp br
  have H':ratioCount N x k*((k:ℝ)+1)≤ratioCount N x (k+1)*lam x:=(le_div_iff₀ (by positivity : 0<(k:ℝ)+1)).mp (by simpa only [mul_div_assoc] using H)
  nlinarith
lemma right_compare {N:ℕ→ℕ→ℕ} {x k:ℕ} (hx:0<x) (hl:0<lam x) (h:N x (k+1)≤N x k) :
    lam x*(ratioCount N x (k+1)-ratioCount N x k)≤((k:ℝ)+1-lam x)*ratioCount N x k:=by
  have br:(N x (k+1):ℝ)≤N x k:=by exact_mod_cast h
  rw [count_as_ratio N hx hl,count_as_ratio N hx hl,pois_succ hl] at br
  have hpos:0<(x:ℝ)*pois (lam x) k:=by exact mul_pos (by positivity) (pois_pos hl k)
  have he:ratioCount N x (k+1)*((x:ℝ)*(lam x/((k:ℝ)+1)*pois (lam x) k))=
      (ratioCount N x (k+1)*(lam x/((k:ℝ)+1)))*((x:ℝ)*pois (lam x) k):=by ring
  rw [he] at br
  have H:ratioCount N x (k+1)*(lam x/((k:ℝ)+1))≤ratioCount N x k:=(mul_le_mul_iff_left₀ hpos).mp br
  have H':ratioCount N x (k+1)*lam x≤ratioCount N x k*((k:ℝ)+1):=(div_le_iff₀ (by positivity : 0<(k:ℝ)+1)).mp (by simpa only [mul_div_assoc] using H)
  nlinarith

lemma mode_bounds_scalar {l k C a b u v J:ℝ} (hC:0<C) (ha:C/2≤a) (hb:C/2≤b)
    (hle:(k-l)*a≤u) (hge:v≤(k+1-l)*b) (hu:|u|≤J) (hv:|v|≤J) (hJ:0≤J) :
    |k-l|≤2*J/C+1 := by
  have hupper:k-l≤2*J/C:=by
    by_cases h:k-l≤0
    · exact h.trans (by positivity)
    · have hpos:0≤k-l:=le_of_not_ge h
      apply (le_div_iff₀ hC).mpr
      nlinarith [mul_le_mul_of_nonneg_left ha hpos,(abs_le.mp hu).2]
  have hlower:-(2*J/C+1)≤k-l:=by
    by_cases h:0≤k+1-l
    · have H:0≤2*J/C:=by positivity
      linarith
    · have hneg:k+1-l≤0:=le_of_not_ge h
      have H:-(2*J/C)≤k+1-l:=by
        have HH:-(2*J)≤(k+1-l)*C:=by nlinarith [mul_le_mul_of_nonpos_left hb hneg,(abs_le.mp hv).1]
        have H0:(-(2*J))/C≤k+1-l:=(div_le_iff₀ hC).mpr HH
        simpa [neg_div] using H0
      linarith
  exact abs_le.mpr ⟨hlower,by linarith⟩

lemma refine_scalar {l k C a b u v G E K:ℝ} (hl:0<l) (hC:0<C) (hK:0≤K) (hE:0≤E)
    (hoff:|k-l|≤K) (ha:|a-C|≤E/l) (hb:|b-C|≤E/l)
    (hu:|u-G|≤E/l) (hv:|v-G|≤E/l) (hle:(k-l)*a≤u) (hge:v≤(k+1-l)*b) :
    l+G/C-1-(K+2)*E/C/l≤k ∧ k≤l+G/C+(K+2)*E/C/l :=by
  have ha':|(k-l)*(a-C)|≤K*(E/l):=by rw [abs_mul]; exact mul_le_mul hoff ha (abs_nonneg _) hK
  have hoff':|k+1-l|≤K+1:=by
    rw [show k+1-l=k-l+1 by ring]; exact (abs_add_le _ _).trans (by rw [abs_one]; linarith)
  have hb':|(k+1-l)*(b-C)|≤(K+1)*(E/l):=by rw [abs_mul]; exact mul_le_mul hoff' hb (abs_nonneg _) (by linarith)
  have H1:(k-l)*C≤G+(K+2)*E/l:=by
    have H0:= (abs_le.mp ha').1
    have H1:= (abs_le.mp hu).2
    have Hp:0≤E/l:=by positivity
    simp only [div_eq_mul_inv] at *
    nlinarith [H0,H1,Hp]
  have H2:G-(K+2)*E/l≤(k+1-l)*C:=by
    have H0:= (abs_le.mp hb').2
    have H1:= (abs_le.mp hv).1
    simp only [div_eq_mul_inv] at *
    nlinarith [H0,H1]
  constructor
  · have H: (G-(K+2)*E/l)/C≤k+1-l:=(div_le_iff₀ hC).mpr H2
    rw [sub_div] at H; rw [div_right_comm ((K+2)*E) l C] at H; linarith
  · have H:k-l≤(G+(K+2)*E/l)/C:=(le_div_iff₀ hC).mpr H1
    rw [add_div,div_right_comm ((K+2)*E) l C] at H; linarith
end DivisorMode
