import Determinant
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Complex.ExponentialBounds

noncomputable section
open scoped BigOperators
open Finset
namespace Lassak

def cycleBound (n:ℕ):ℝ:=((n:ℝ)+1)^(1+1/(n:ℝ))
def edgeBound (n:ℕ):ℝ:=((n:ℝ)+1)^(1/(n:ℝ))

lemma cycle_eq_mul (n:ℕ):cycleBound n=((n:ℝ)+1)*edgeBound n:=by
  unfold cycleBound edgeBound
  rw [Real.rpow_add (by positivity),Real.rpow_one]

lemma edgeBound_pos (n:ℕ):0<edgeBound n:=by unfold edgeBound; positivity
lemma cycleBound_pos (n:ℕ):0<cycleBound n:=by unfold cycleBound; positivity

lemma edgeBound_pow {n:ℕ}(hn:0<n):(edgeBound n)^n=(n:ℝ)+1:=by
  have hnR : (n:ℝ)≠0:=by exact_mod_cast hn.ne'
  have he:1/(n:ℝ)*(n:ℝ)=1:=by field_simp
  unfold edgeBound
  rw [←Real.rpow_natCast,←Real.rpow_mul (by positivity),he,Real.rpow_one]

lemma cycleBound_pow {n:ℕ}(hn:0<n):(cycleBound n)^n=((n:ℝ)+1)^(n+1):=by
  rw [cycle_eq_mul,mul_pow,edgeBound_pow hn,pow_succ]

lemma cycle_mean_pow {n:ℕ}(hn:0<n):
    (cycleBound n/((n:ℝ)+1))^(n+1)=cycleBound n:=by
  rw [cycle_eq_mul,mul_div_cancel_left₀ (edgeBound n) (by positivity),pow_succ,edgeBound_pow hn]

/-- Plain unweighted AM–GM for positive lengths, with exact equality
characterization at the arithmetic mean. -/
lemma amgm {n:ℕ}(l:Fin (n+1)→ℝ)(hl:∀ i,0<l i):
    (∏ i,l i)^(1/((n:ℝ)+1))≤(∑ i,l i)/((n:ℝ)+1):=by
  let m:ℝ:=(n:ℝ)+1
  have hm:0<m:=by dsimp [m]; positivity
  have hw:∑ _i:Fin (n+1),1/m=1:=by
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ]
    change m*(1/m)=1
    field_simp
  have H:=Real.geom_mean_le_arith_mean_weighted (s:=Finset.univ) (fun _i:Fin (n+1)=>1/m) l
    (fun _ _=>one_div_nonneg.mpr hm.le) hw (fun i _=>(hl i).le)
  rw [Real.finsetProd_rpow _ _ (fun i _=>(hl i).le)] at H
  simp only [←Finset.mul_sum] at H
  simpa [m,div_eq_mul_inv,mul_comm] using H

lemma amgm_eq_iff {n:ℕ}(l:Fin (n+1)→ℝ)(hl:∀ i,0<l i):
    (∏ i,l i)^(1/((n:ℝ)+1))=(∑ i,l i)/((n:ℝ)+1) ↔
      ∀ i,l i=(∑ j,l j)/((n:ℝ)+1):=by
  let m:ℝ:=(n:ℝ)+1
  have hm:0<m:=by dsimp [m]; positivity
  have hw:∑ _i:Fin (n+1),1/m=1:=by
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ]
    change m*(1/m)=1
    field_simp
  have H:=Real.geom_mean_eq_arith_mean_weighted_iff_of_pos' (s:=Finset.univ) (fun _i:Fin (n+1)=>1/m) l
    (fun _ _=>one_div_pos.mpr hm) hw (fun i _=>(hl i).le)
  rw [Real.finsetProd_rpow _ _ (fun i _=>(hl i).le)] at H
  simp only [←Finset.mul_sum,Finset.mem_univ,true_implies] at H
  simpa [m,div_eq_mul_inv,mul_comm] using H

lemma amgm_pow {n:ℕ}(l:Fin (n+1)→ℝ)(hl:∀ i,0<l i):
    (∏ i,l i)≤((∑ i,l i)/((n:ℝ)+1))^(n+1):=by
  have hp:0≤∏ i,l i:=Finset.prod_nonneg fun i _=>(hl i).le
  have hm:0<(n:ℝ)+1:=by positivity
  have H:=Real.rpow_le_rpow (by positivity) (amgm l hl) hm.le
  have hmul:1/((n:ℝ)+1)*((n:ℝ)+1)=1:=by field_simp
  rw [←Real.rpow_mul hp,hmul,Real.rpow_one] at H
  have he:((n:ℝ)+1)=(↑(n+1):ℝ):=by push_cast; ring
  rw [he,Real.rpow_natCast] at H
  simpa using H

lemma perimeter_pos {n:ℕ}(hn:0<n){G:Gauge n}{v:Vertices n}(hv:Maximal G v):
    0<perimeter G v:=by
  unfold perimeter
  exact Finset.sum_pos (fun i _=>ell_pos hn hv i) Finset.univ_nonempty

theorem cycle_lower {n:ℕ}(hn:0<n){G:Gauge n}{v:Vertices n}(hv:Maximal G v):
    cycleBound n≤perimeter G v:=by
  let S:=perimeter G v
  let m:ℝ:=(n:ℝ)+1
  have hm:0<m:=by dsimp [m]; positivity
  have hs:0<S:=perimeter_pos hn hv
  have H:S≤(S/m)^(n+1):=(perimeter_le_prod hn hv).trans (amgm_pow (ell G v) (ell_pos hn hv))
  rw [div_pow] at H
  have H2: S*m^(n+1)≤S^(n+1):=(le_div_iff₀ (pow_pos hm _)).mp H
  have H3:m^(n+1)≤S^n:=by
    apply le_of_mul_le_mul_left _ hs
    calc
      S*m^(n+1)≤S^(n+1):=H2
      _=S*S^n:=by rw [pow_succ]; ring
  have H4:(cycleBound n)^n≤S^n:=by rwa [cycleBound_pow hn]
  exact (pow_le_pow_iff_left₀ (cycleBound_pos n).le hs.le hn.ne').mp H4

/-- Equality in the bound exactly forces equal side lengths and another
maximum-volume simplex from the normalized directed edges. -/
theorem cycle_equality {n:ℕ}(hn:0<n){G:Gauge n}{v:Vertices n}(hv:Maximal G v):
    perimeter G v=cycleBound n ↔
      (∀ i,ell G v i=edgeBound n) ∧ Maximal G (normEdges G v):=by
  constructor
  · intro he
    have H₁:=perimeter_le_prod hn hv
    have H₂:=amgm_pow (ell G v) (ell_pos hn hv)
    change (∏ i,ell G v i)≤(perimeter G v/((n:ℝ)+1))^(n+1) at H₂
    rw [he,cycle_mean_pow hn] at H₂
    have hP:∏ i,ell G v i=cycleBound n:=le_antisymm H₂ (by simpa [he] using H₁)
    have hPmean:(∏ i,ell G v i)^(1/((n:ℝ)+1))=perimeter G v/((n:ℝ)+1):=by
      have hm:0<(n:ℝ)+1:=by positivity
      have hpe:(↑(n+1):ℝ)*(1/((n:ℝ)+1))=1:=by push_cast; field_simp
      calc
        _ = (cycleBound n)^(1/((n:ℝ)+1)) := by rw [hP]
        _ = ((cycleBound n/((n:ℝ)+1))^(n+1))^(1/((n:ℝ)+1)) := by rw [cycle_mean_pow hn]
        _ = cycleBound n/((n:ℝ)+1) := by
          rw [←Real.rpow_natCast,←Real.rpow_mul (div_nonneg (cycleBound_pos n).le hm.le),hpe,Real.rpow_one]
        _ = _ := by rw [he]
    have hi:∀ i,ell G v i=perimeter G v/((n:ℝ)+1):=
      (amgm_eq_iff (ell G v) (ell_pos hn hv)).mp hPmean
    have hMax : volumeDet (normEdges G v)=volumeDet v:=by
      have H:=volume_identity hn hv
      rw [hP,he] at H
      exact mul_left_cancel₀ (cycleBound_pos n).ne' H
    constructor
    · intro i
      rw [hi,he,cycle_eq_mul,mul_div_cancel_left₀ _ (by positivity)]
    · refine ⟨normalized_in_ball hn hv,?_⟩
      intro w hw
      rw [hMax]
      exact hv.2 w hw
  · rintro ⟨he,_⟩
    unfold perimeter
    simp [he,cycle_eq_mul,nsmul_eq_mul]

lemma planar_bound_value : cycleBound 2=3*Real.sqrt 3:=by
  rw [cycle_eq_mul]
  unfold edgeBound
  norm_num [Real.sqrt_eq_rpow]

lemma planar_edge_value : edgeBound 2=Real.sqrt 3:=by
  unfold edgeBound
  norm_num [Real.sqrt_eq_rpow]

theorem planar_lower {G:Gauge 2}{v:Vertices 2}(hv:Maximal G v):3*Real.sqrt 3≤perimeter G v:=by
  rw [←planar_bound_value]
  exact cycle_lower (by norm_num) hv

lemma improved_factor {n:ℕ}(hn:2≤n):
    ((n:ℝ)+1)/(n:ℝ)<edgeBound n:=by
  have hnR:(0:ℝ)<n:=by exact_mod_cast (show 0<n by omega)
  have hn2:2≤(n:ℝ):=by exact_mod_cast hn
  have hx:0<((n:ℝ)+1)/(n:ℝ):=by positivity
  have hlt : Real.log (((n:ℝ)+1)/(n:ℝ)) < 1/(n:ℝ):=by
    have hne:((n:ℝ)+1)/(n:ℝ)≠1:=by
      intro H; have hh:=(div_eq_iff hnR.ne').mp H; linarith
    have H:=Real.log_lt_sub_one_of_pos hx hne
    have he:((n:ℝ)+1)/(n:ℝ)-1=1/(n:ℝ):=by field_simp <;> ring
    linarith
  have H:((n:ℝ)+1)/(n:ℝ)<Real.exp (1/(n:ℝ)):=by
    rw [←Real.exp_log hx]
    exact Real.exp_lt_exp.mpr hlt
  have h_exp:Real.exp (1/(n:ℝ))<edgeBound n:=by
    have h3:Real.exp 1< (n:ℝ)+1:=Real.exp_one_lt_three.trans_le (by linarith)
    have h:=Real.rpow_lt_rpow (Real.exp_pos 1).le h3 (one_div_pos.mpr hnR)
    rw [Real.exp_one_rpow] at h
    exact h
  exact H.trans h_exp

#print axioms planar_lower
#print axioms cycle_equality
#print axioms improved_factor
end Lassak
