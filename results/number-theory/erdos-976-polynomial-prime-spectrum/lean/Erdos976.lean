import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Irreducible.Lemmas
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Monomial
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.ZMod.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! ## Separation -/

namespace OSP.Erdos976
open Polynomial

theorem dilation_defect_nonzero (f : ℚ[X]) (hf : Irreducible f) (hd : 2≤ f.natDegree)
    (a b s : ℚ) (hs : s≠1) :
    f.comp (C a*X+C ((a-1)*b)) - C s*f ≠ 0 := by
  intro hz
  have hh : f.comp (C a*X+C ((a-1)*b)) = C s*f := sub_eq_zero.mp hz
  have h := congrArg (Polynomial.eval (-b)) hh
  simp only [eval_comp,eval_add,eval_mul,eval_C,eval_X] at h
  have he : a*(-b)+(a-1)*b = -b := by ring
  rw [he] at h
  have hzero : f.eval (-b)=0 := by
    have H : (1-s)*f.eval (-b)=0 := by linarith
    exact (mul_eq_zero.mp H).resolve_left (sub_ne_zero.mpr (Ne.symm hs))
  exact hf.not_isRoot_of_natDegree_ne_one (by omega) hzero

theorem liouville_local (d : ℕ) (e c : ℤ) (alpha : ℝ) (hd : 0<d) (he : 0<e)
    (hroot : (e:ℝ)*alpha^d=c)
    (hir : ∀ a q : ℤ, 0<q → e*a^d≠c*q^d) :
    ∃ K : ℝ, 0<K ∧ ∀ a q : ℤ, 0<q → |alpha-(a:ℝ)/q| ≤1 →
        K ≤ |alpha-(a:ℝ)/q| *(q:ℝ)^d := by
  let L : ℝ := e * d * (|alpha|+1)^(d-1)
  have hL : 0<L := by
    dsimp [L]
    positivity
  refine ⟨L⁻¹,inv_pos.mpr hL,?_⟩
  intro a q hq ha
  have hqr : 0 < (q:ℝ) := by exact_mod_cast hq
  have he0 : 0 ≤ (e:ℝ) := by exact_mod_cast he.le
  let z : ℝ := a/(q:ℝ)
  have hz : |z| ≤|alpha|+1 := by
    have h := abs_add_le alpha (z-alpha)
    have h1 : |z-alpha| = |alpha-z| := abs_sub_comm _ _
    have h2 : alpha+(z-alpha)=z := by ring
    rw [h2,h1] at h
    exact h.trans (by dsimp [z]; linarith)
  have hm : max |alpha| |z| ≤|alpha|+1 := max_le (by linarith) hz
  have hh := abs_pow_sub_pow_le (a:=z) (b:=alpha) (n:=d)
  have hp : |(e:ℝ)*(z^d-alpha^d)| ≤L*|alpha-z| := by
    rw [abs_mul,abs_of_nonneg he0]
    have hpow := pow_le_pow_left₀ (le_trans (abs_nonneg _) (le_max_left _ _)) hm (d-1)
    rw [abs_sub_comm z alpha,max_comm |z| |alpha|] at hh
    have hbound : |z^d-alpha^d| ≤|alpha-z| *d*(|alpha|+1)^(d-1) :=
      hh.trans (mul_le_mul_of_nonneg_left hpow (mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _)))
    have hr := mul_le_mul_of_nonneg_left hbound he0
    dsimp [L]
    nlinarith
  have hi : (1:ℤ)≤|e*a^d-c*q^d| := by
    have h := abs_pos.mpr (sub_ne_zero.mpr (hir a q hq))
    omega
  have hi' : (1:ℝ)≤|(e:ℝ)*(a:ℝ)^d-(c:ℝ)*(q:ℝ)^d| := by exact_mod_cast hi
  have H : (e:ℝ)*(a:ℝ)^d-(c:ℝ)*(q:ℝ)^d = ((e:ℝ)*(z^d-alpha^d))*(q:ℝ)^d := by
    dsimp [z]
    rw [div_pow, (show (c:ℝ)=(e:ℝ)*alpha^d from hroot.symm)]
    field_simp [pow_ne_zero _ hqr.ne']
    <;> ring
  rw [H,abs_mul,abs_of_nonneg (pow_nonneg hqr.le _)] at hi'
  have x := hi'.trans (mul_le_mul_of_nonneg_right hp (pow_nonneg hqr.le _))
  apply (inv_le_iff_one_le_mul₀' hL).mpr
  simpa only [mul_assoc] using x

#print axioms dilation_defect_nonzero
#print axioms liouville_local
end OSP.Erdos976

/-! ## Spacing -/
namespace OSP.Erdos976

/-- Intersections of two cofactor lines force integer index spacing. -/
theorem collision_gap (d : ℕ) (alpha b B N K : ℝ) (dpos : 0<d)
    (hB : 0≤B) (hN : 0<N) (hNB : 2*B≤N)
    (hK : ∀ a q : ℤ, 0<q → |alpha-(a:ℝ)/q|≤1 →
        K ≤ |alpha-(a:ℝ)/q| * (q:ℝ)^d)
    (m₀ n₀ m₁ n₁ : ℤ) (hn : n₀<n₁)
    (h₀ : |(m₀:ℝ)-alpha*n₀-b| ≤ B/N)
    (h₁ : |(m₁:ℝ)-alpha*n₁-b| ≤ B/N) :
    K*N ≤ (2*B)*((n₁-n₀ : ℤ):ℝ)^(d-1) := by
  let q : ℤ := n₁-n₀
  let a : ℤ := m₁-m₀
  have hq : 0<q := by dsimp [q]; omega
  have hqr : (0:ℝ)<q := by exact_mod_cast hq
  have hq1 : (1:ℝ)≤q := by exact_mod_cast (show (1:ℤ)≤q by omega)
  have habs : |(a:ℝ)-alpha*q|≤2*B/N := by
    have H := abs_sub ((m₁:ℝ)-alpha*n₁-b) ((m₀:ℝ)-alpha*n₀-b)
    have E : (a:ℝ)-alpha*q =
        ((m₁:ℝ)-alpha*n₁-b)-((m₀:ℝ)-alpha*n₀-b) := by
      dsimp [a,q]; push_cast; ring
    rw [E]
    have E' := add_le_add h₁ h₀
    exact H.trans (E'.trans (le_of_eq (by rw [← add_div]; congr 1; ring)))
  have H : |alpha-(a:ℝ)/q| = |(a:ℝ)-alpha*q|/q := by
    calc
      _ = |((a:ℝ)-alpha*q)/q| := by
        rw [abs_sub_comm (alpha:ℝ)]
        congr 1
        field_simp [hqr.ne']
      _ = _ := by rw [abs_div,abs_of_pos hqr]
  have Hbound : |alpha-(a:ℝ)/q|≤ (2*B/N)/q := by
    rw [H]
    exact div_le_div_of_nonneg_right habs hqr.le
  have hsmall : |alpha-(a:ℝ)/q|≤1 := Hbound.trans
    ((div_le_iff₀ hqr).mpr (by simpa using ((div_le_iff₀ hN).mpr (by simpa using hNB)).trans hq1))
  have h := hK a q hq hsmall
  have hpow : (q:ℝ)^d = (q:ℝ)^(d-1) * q := by
    have hd : d=d-1+1 := by omega
    conv_lhs => rw [hd,pow_succ]
  have h' := h.trans (mul_le_mul_of_nonneg_right Hbound (pow_nonneg hqr.le _))
  have he : (2*B/N / q)*(q:ℝ)^d = ((2*B)*(q:ℝ)^(d-1))/N := by
    rw [hpow]
    field_simp [hqr.ne',hN.ne']
  rw [he] at h'
  exact (le_div_iff₀ hN).mp h'

#print axioms collision_gap
end OSP.Erdos976

/-! ## CollisionCount -/

namespace OSP.Erdos976
open Filter Asymptotics

/-- A finite set separated by at least a positive distance, in a fixed interval. -/
theorem packing_on_line (S : Finset ℤ) (x y g : ℝ)
    (hg : 0<g) (hxy : x≤y)
    (hs : ∀ i∈S, x≤(i:ℝ) ∧ (i:ℝ)≤y)
    (hgap : ∀ i∈S, ∀ j∈S, i<j → g≤(j:ℝ)-i) :
    (S.card:ℝ) ≤ 1+(y-x)/g := by
  by_cases h : S.card=0
  · simp only [h,Nat.cast_zero]
    positivity
  let e := S.orderEmbOfFin rfl
  have hp : 0<S.card := Nat.pos_of_ne_zero h
  let i₀ : Fin S.card := ⟨0,hp⟩
  have hm (i : Fin S.card) : e i ∈ S := S.orderEmbOfFin_mem rfl i
  have seq : ∀ k : ℕ, ∀ hk : k<S.card,
      (k:ℝ)*g ≤ (e ⟨k,hk⟩:ℝ)-(e i₀:ℝ) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have he : (⟨0,hk⟩ : Fin S.card)=i₀ := rfl
      simp [he]
    | succ k ih =>
      intro hk
      let i : Fin S.card := ⟨k,by omega⟩
      let j : Fin S.card := ⟨k+1,hk⟩
      have hij : i<j := Nat.lt_succ_self _
      have H := hgap (e i) (hm i) (e j) (hm j) (e.strictMono hij)
      have P := ih (show k<S.card by omega)
      change (k:ℝ)*g ≤ (e i:ℝ)-(e i₀:ℝ) at P
      change ((k+1:ℕ):ℝ)*g ≤ (e j:ℝ)-(e i₀:ℝ)
      push_cast
      linarith
  let top : Fin S.card := ⟨S.card-1,by omega⟩
  have hc := seq (S.card-1) top.isLt
  change (((S.card-1:ℕ):ℝ))*g ≤ (e top:ℝ)-(e i₀:ℝ) at hc
  rw [Nat.cast_sub (show 1≤S.card by omega),Nat.cast_one] at hc
  have hh : ((S.card:ℝ)-1)*g ≤ y-x := by
    linarith [(hs (e top) (hm top)).2,(hs (e i₀) (hm i₀)).1]
  have H := (le_div_iff₀ hg).2 hh
  linarith

/-- A power-saving bound is negligible on the prime-count scale. -/
theorem prime_scale_negligible (A B r : ℝ) (hA : 0≤A) (hB : 0≤B) (hr : 0<r)
    (F : ℝ → ℝ)
    (h : ∀ᶠ N in atTop, 0≤F N ∧ F N≤ A+B*N/(N^r)) :
    Tendsto (fun N => (Real.log N / N) * F N) atTop (nhds 0) := by
  have hlog : Tendsto (fun N : ℝ => Real.log N/N) atTop (nhds 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hp : Tendsto (fun N : ℝ => Real.log N/N^r) atTop (nhds 0) :=
    (isLittleO_log_rpow_atTop hr).tendsto_div_nhds_zero
  have H := (hlog.const_mul A).add (hp.const_mul B)
  simp only [mul_zero,add_zero] at H
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H
  · filter_upwards [h,eventually_ge_atTop (1:ℝ)] with N hn hn1
    exact mul_nonneg (div_nonneg (Real.log_nonneg hn1) (by linarith)) hn.1
  · filter_upwards [h,eventually_ge_atTop (1:ℝ)] with N hn hn1
    have hn0 : 0<N := by linarith
    have HN := mul_le_mul_of_nonneg_left hn.2 (div_nonneg (Real.log_nonneg hn1) hn0.le)
    convert HN using 1
    field_simp [hn0.ne', (Real.rpow_pos_of_pos hn0 r).ne']

#print axioms packing_on_line
#print axioms prime_scale_negligible
end OSP.Erdos976

/-! ## RootExpansion -/
namespace OSP.Erdos976

theorem pow_distance_lower (d : ℕ) (hd : 0<d) (x y : ℝ) (hx : 0≤x) (hy : 0≤y) :
    |x-y| *y^(d-1) ≤ |x^d-y^d| := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  rw [Nat.succ_sub_one,pow_succ,pow_succ]
  have E : x^k*x-y^k*y=(x-y)*y^k+x*(x^k-y^k) := by ring
  rw [E]
  by_cases H : y≤x
  · have h1 : 0≤x-y := sub_nonneg.mpr H
    have h2 : 0≤x*(x^k-y^k) := mul_nonneg hx (sub_nonneg.mpr (pow_le_pow_left₀ hy H k))
    rw [abs_of_nonneg h1,abs_of_nonneg (add_nonneg (mul_nonneg h1 (pow_nonneg hy _)) h2)]
    linarith
  · have H' := le_of_lt (lt_of_not_ge H)
    have h1 : x-y≤0 := sub_nonpos.mpr H'
    have h2 : x*(x^k-y^k)≤0 := mul_nonpos_of_nonneg_of_nonpos hx (sub_nonpos.mpr (pow_le_pow_left₀ hx H' k))
    rw [abs_of_nonpos h1,abs_of_nonpos (add_nonpos (mul_nonpos_of_nonpos_of_nonneg h1 (pow_nonneg hy _)) h2)]
    linarith

/-- A two-leading-coefficient approximation gives a uniform first-order root expansion. -/
theorem normalized_root_error (d : ℕ) (hd : 2≤d) (x y u L : ℝ) (hx : 0<x)
    (hy : x/2≤y) (hu : 0≤u) (hL : 0≤L)
    (h : |u^d-y^d| ≤ L*x^(d-2)) :
    |u-y| ≤ (L*2^(d-1))/x := by
  have hx2 : 0<x/2 := by positivity
  have H := pow_distance_lower d (by omega) u y hu (hx2.le.trans hy)
  have H' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx2.le hy (d-1)) (abs_nonneg (u-y))
  have p := H'.trans (H.trans h)
  rw [div_pow] at p
  have hp2 : (0:ℝ)<2^(d-1) := by positivity
  rw [← mul_div_assoc] at p
  have q := (div_le_iff₀ hp2).mp p
  have he : d-1=d-2+1 := by omega
  conv at q in x^(d-1) => rw [he,pow_succ]
  have heq : |u-y| *(x^(d-2)*x)= (|u-y| *x)*x^(d-2) := by ring
  rw [heq,mul_right_comm L] at q
  have g := le_of_mul_le_mul_right q (pow_pos hx _)
  exact (le_div_iff₀ hx).2 g

#print axioms pow_distance_lower
#print axioms normalized_root_error
end OSP.Erdos976

/-! ## PolynomialResidual -/
namespace OSP.Erdos976
open Polynomial

theorem polynomial_power_bound (p : ℝ[X]) (k : ℕ) (h : p.natDegree≤k) :
    ∃ L : ℝ, 0≤L ∧ ∀ x : ℝ, 1≤x → |p.eval x|≤L*x^k := by
  refine ⟨∑ i ∈ Finset.range (p.natDegree+1), |p.coeff i|, Finset.sum_nonneg (fun _ _ => abs_nonneg _),?_⟩
  intro x hx
  have hx0 : 0≤x := by linarith
  rw [eval_eq_sum_range,Finset.sum_mul]
  calc
    _ ≤ ∑ i ∈ Finset.range (p.natDegree+1), |p.coeff i*x^i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul,abs_of_nonneg (pow_nonneg hx0 _)]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact pow_le_pow_right₀ hx (by have H := Finset.mem_range.mp hi; omega)

theorem leading_residual (p : ℝ[X]) (d : ℕ) (hd : 2≤d) (hp : p.natDegree≤d)
    (A b : ℝ) (hA : p.coeff d=A) (hb : p.coeff (d-1)=(d:ℝ)*A*b) :
    (p-C A*(X+C b)^d).natDegree ≤ d-2 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [coeff_sub,coeff_C_mul,coeff_X_add_C_pow]
  by_cases h : d < i
  · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp h),Nat.choose_eq_zero_of_lt h]
    simp
  have H : i=d ∨ i=d-1 := by omega
  rcases H with rfl | rfl
  · simp [hA]
  · have hd' : d-(d-1)=1 := by omega
    rw [hd',pow_one,hb]
    have hc : d.choose (d-1)=d := by
      rw [Nat.choose_symm (show 1≤d by omega),Nat.choose_one_right]
    rw [hc]
    ring

theorem actual_polynomial_root_error (p : ℝ[X]) (d : ℕ) (hd : 2≤d) (hp : p.natDegree≤d)
    (A b : ℝ) (hAp : 0<A) (hA : p.coeff d=A) (hb : p.coeff (d-1)=(d:ℝ)*A*b) :
    ∃ B : ℝ, 0≤B ∧ ∀ x u : ℝ, 1≤x → x/2≤x+b → 0≤u →
      u^d=p.eval x/A → |u-(x+b)|≤B/x := by
  obtain ⟨L,hL,HL⟩ := polynomial_power_bound _ _
    (leading_residual p d hd hp A b hA hb)
  refine ⟨L/A*2^(d-1), by positivity,?_⟩
  intro x u hx hxb hu hroot
  specialize HL x hx
  simp only [eval_sub,eval_mul,eval_C,eval_pow,eval_add,eval_X] at HL
  apply normalized_root_error d hd _ _ _ _ (by linarith) hxb hu (by positivity)
  rw [hroot]
  have H : p.eval x / A - (x+b)^d = (p.eval x - A*(x+b)^d)/A := by field_simp [hAp.ne'] 
  rw [H]
  rw [abs_div,abs_of_pos hAp,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right HL hAp.le

#print axioms polynomial_power_bound
#print axioms leading_residual
#print axioms actual_polynomial_root_error
end OSP.Erdos976

/-! ## Threshold -/
namespace OSP.Erdos976
open Polynomial Filter

theorem leading_error (p : ℝ[X]) (d : ℕ) (hd : 0<d) (hp : p.natDegree≤d)
    (A : ℝ) (hA : p.coeff d=A) :
    ∃ L : ℝ, 0≤L ∧ ∀ m N : ℝ, 1≤m → m≤N → |p.eval m-A*m^d|≤L*N^(d-1) := by
  have H : (p-C A*X^d).natDegree ≤ d-1 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [coeff_sub,coeff_C_mul,coeff_X_pow]
    by_cases h : d=i
    · subst i
      simp [hA]
    · have hi' : d < i := by omega
      simp [Ne.symm h,coeff_eq_zero_of_natDegree_lt (hp.trans_lt hi')]
  obtain ⟨L,hL,HL⟩ := polynomial_power_bound _ _ H
  refine ⟨L,hL,fun m N hm hmn => ?_⟩
  have Q := HL m hm
  simp only [eval_sub,eval_mul,eval_C,eval_pow,eval_X] at Q
  exact Q.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hmn _) hL)

theorem threshold_band (d : ℕ) (hd : 0<d)
    (p : ℝ[X]) (A θ : ℝ) (hA : 0<A) (hθ : 0<θ)
    (hdeg : p.natDegree≤d) (hc : p.coeff d=A) :
    ∃ K : ℝ, 0≤K ∧ ∀ m N : ℝ, 1≤m → m≤N →
      (A*θ^d*N^d≤p.eval m → θ*N-K≤m) ∧
      (θ*N+K≤m → A*θ^d*N^d≤p.eval m) := by
  obtain ⟨L,hL,HL⟩ := leading_error p d hd hdeg A hc
  let K := L/(A*θ^(d-1))
  have hden : 0<A*θ^(d-1) := by positivity
  have hK : 0≤K := div_nonneg hL hden.le
  have he : K*(A*θ^(d-1))=L := div_mul_cancel₀ _ hden.ne'
  refine ⟨K,hK,?_⟩
  intro m N hm hmN
  have hm0 : 0≤m := by linarith
  have hN : 0<N := by linarith
  have hy : 0≤θ*N := mul_nonneg hθ.le hN.le
  have H := HL m N hm hmN
  have T := pow_distance_lower d hd m (θ*N) hm0 hy
  have HA := mul_le_mul_of_nonneg_left T hA.le
  have E : A*θ^d*N^d=A*(θ*N)^d := by rw [mul_pow]; ring
  rw [E]
  constructor
  · intro hh
    by_cases hh' : m≤θ*N
    · rw [abs_of_nonpos (sub_nonpos.mpr hh'),
        abs_of_nonpos (sub_nonpos.mpr (pow_le_pow_left₀ hm0 hh' d)),mul_pow] at HA
      have HP : (θ*N-m)*(A*θ^(d-1))*N^(d-1) ≤ L*N^(d-1) := by
        have H' := (abs_le.mp H).2
        nlinarith only [hh,H',HA]
      have H' := le_of_mul_le_mul_right HP (pow_pos hN _)
      rw [← he] at H'
      have X := le_of_mul_le_mul_right H' hden
      linarith
    · linarith
  · intro hh
    have hh' : θ*N≤m := by linarith
    rw [abs_of_nonneg (sub_nonneg.mpr hh'),
         abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hy hh' d)),mul_pow] at HA
    have hW : K≤m-θ*N := by linarith
    have HP := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hW hden.le) (pow_nonneg hN.le (d-1))
    rw [he] at HP
    have H' := (abs_le.mp H).1
    nlinarith only [HA,HP,H']

theorem all_cofactors_bound (d : ℕ) (hd : 0<d) (p : ℝ[X]) (A t : ℝ)
    (ht : 0<t) (hp : p.natDegree≤d) (hc : p.coeff d=A) (hA : 0≤A) :
    ∃ L : ℝ, 0≤L ∧ ∀ m N c : ℝ, 1≤m → m≤N → c*t*N^d≤p.eval m →
      c≤A/t+L/(t*N) := by
  obtain ⟨L,hL,HL⟩ := leading_error p d hd hp A hc
  refine ⟨L,hL,?_⟩
  intro m N c hm hmN h
  have hm0 : 0≤m := by linarith
  have hN : 0<N := by linarith
  have H := (abs_le.mp (HL m N hm hmN)).2
  have G := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm0 hmN d) hA
  have D : c*t*N^d ≤ A*N^d+L*N^(d-1) := by linarith
  have he : d=d-1+1 := by omega
  have eqp : N^d = N^(d-1)*N := by conv_lhs => rw [he,pow_succ]
  rw [eqp] at D
  have h' : (c*t*N)*N^(d-1) ≤ (A*N+L)*N^(d-1) := by nlinarith only [D]
  have T := le_of_mul_le_mul_right h' (pow_pos hN _)
  have R0 : c ≤ (A*N+L)/(t*N) := (le_div_iff₀ (mul_pos ht hN)).mpr (by linarith only [T])
  apply R0.trans (le_of_eq ?_)
  have R : (A/t+L/(t*N))*(t*N)=A*N+L := by field_simp [ht.ne',hN.ne']
  exact (div_eq_iff (mul_pos ht hN).ne').mpr R.symm

#print axioms leading_error
#print axioms threshold_band
#print axioms all_cofactors_bound
end OSP.Erdos976

/-! ## BHAffine -/
namespace OSP.Erdos976
open Filter

theorem fixed_divisor_dvd_cofactor (D c p : ℕ) (hD : 0<D)
    (hp : p.Prime) (hlt : D<p) (h : D ∣ c*p) : D∣c := by
  have hn : ¬p ∣ D := fun k => (not_le_of_gt hlt) (Nat.le_of_dvd hD k)
  exact (hp.coprime_iff_not_dvd.mpr hn).symm.dvd_of_dvd_mul_right h

/-- Transport a prime-counting asymptotic to a positive affine progression parameter. -/
theorem affine_count_scale (F : ℝ→ℝ) (L a b : ℝ) (ha : 0<a)
    (h : Tendsto (fun x=>Real.log x / x * F x) atTop (nhds L)) :
    Tendsto (fun N=>Real.log N/N*F (a*N+b)) atTop (nhds (a*L)) := by
  let X : ℝ→ℝ := fun N => a*N+b
  have ht : Tendsto X atTop atTop :=
    tendsto_atTop_add_const_right _ b (tendsto_id.const_mul_atTop ha)
  have hl : Tendsto (fun N : ℝ => a+b/N) atTop (nhds a) := by
    simpa using tendsto_const_nhds.add (tendsto_id.const_div_atTop b)
  have he : ∀ᶠ N : ℝ in atTop, 1<N ∧ 0<a+b/N :=
    (eventually_gt_atTop 1).and (hl.eventually (lt_mem_nhds ha))
  have hlX : Tendsto (fun N=>X N/N) atTop (nhds a) := by
    apply hl.congr'
    filter_upwards [he] with N hn
    have hn0 : N≠0 := by linarith [hn.1]
    dsimp [X]
    field_simp [hn0]
  have hlLog : Tendsto (fun N : ℝ=>Real.log (a+b/N)) atTop (nhds (Real.log a)) :=
    (Real.continuousAt_log ha.ne').tendsto.comp hl
  have hdiv : Tendsto (fun N : ℝ=>Real.log (a+b/N)/Real.log N) atTop (nhds 0) :=
    hlLog.div_atTop Real.tendsto_log_atTop
  have hr : Tendsto (fun N=>Real.log (X N)/Real.log N) atTop (nhds 1) := by
    have E : Tendsto (fun N : ℝ=>1+Real.log (a+b/N)/Real.log N) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.add hdiv
    apply E.congr'
    filter_upwards [he] with N hn
    have hn0 : 0<N := by linarith [hn.1]
    have hlog : Real.log N≠0 := (Real.log_pos hn.1).ne'
    have hx : X N=N*(a+b/N) := by
      change a*N+b=N*(a+b/N)
      field_simp [hn0.ne']
      <;> ring
    rw [hx,Real.log_mul hn0.ne' hn.2.ne',add_div,div_self hlog]
  have hinv := hr.inv₀ one_ne_zero
  simp only [inv_one,inv_div] at hinv
  have H := (hinv.mul hlX).mul (h.comp ht)
  simp only [one_mul] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ),ht.eventually (eventually_gt_atTop (1:ℝ))] with N hn hx
  have hN : N≠0 := by linarith
  have hx' : X N≠0 := by linarith
  have hlog : Real.log (X N)≠0 := (Real.log_pos hx).ne'
  change (Real.log N/Real.log (X N)*(X N/N))*(Real.log (X N)/X N*F (X N)) = Real.log N/N * F (X N)
  field_simp [hN,hx',hlog]
  <;> ring

/-- The normalized difference between two affine prefix counts is the interval length times L. -/
theorem affine_interval_scale (F : ℝ→ℝ) (L a b c e : ℝ)
    (ha : 0<a) (hc : 0<c)
    (h : Tendsto (fun x=>Real.log x / x * F x) atTop (nhds L)) :
    Tendsto (fun N=>Real.log N/N*(F (a*N+b)-F (c*N+e))) atTop (nhds ((a-c)*L)) := by
  have H := (affine_count_scale F L a b ha h).sub (affine_count_scale F L c e hc h)
  simpa only [mul_sub,sub_mul] using H

#print axioms fixed_divisor_dvd_cofactor
#print axioms affine_count_scale
#print axioms affine_interval_scale
end OSP.Erdos976

/-! ## CRTCount -/

namespace OSP.Erdos976
open scoped BigOperators Function

noncomputable def crtResidues {ι : Type*} (s : Finset ι) (q : ι→ℕ)
    (hq : ∀ i∈s, q i ≠ 0) (hp : Set.Pairwise (↑s : Set ι) (Nat.Coprime on q)) :
    Fin (∏ i ∈ s, q i) ≃ (∀ i : s, Fin (q i)) := by
  classical
  let f : Fin (∏ i ∈ s, q i) → (∀ i : s, Fin (q i)) :=
    fun a i => ⟨a.val % q i, Nat.mod_lt _ (Nat.pos_of_ne_zero (hq i i.2))⟩
  apply Equiv.ofBijective f
  apply (Fintype.bijective_iff_surjective_and_card f).mpr
  constructor
  · intro g
    let r (i : ι) : ℕ := if h : i∈s then (g ⟨i,h⟩).val else 0
    let a := Nat.chineseRemainderOfFinset r q s hq hp
    refine ⟨⟨a.val,Nat.chineseRemainderOfFinset_lt_prod r q hq hp⟩,?_⟩
    funext i
    apply Fin.ext
    have HH := a.property i i.2
    change a.val % q i = (g i).val
    rw [show a.val % q i = (r i)%q i from HH,
        show r i = (g i).val from dif_pos i.2, Nat.mod_eq_of_lt (g i).isLt]
  · simp [Fintype.card_pi,Finset.prod_attach]

theorem crt_card_restricted {ι : Type*} (s : Finset ι) (q : ι→ℕ)
    (hq : ∀ i∈s, q i≠0) (hp : Set.Pairwise (↑s : Set ι) (Nat.Coprime on q))
    (P : ι→ℕ→Prop) :
    Nat.card {a : Fin (∏ i ∈ s, q i) // ∀ i∈s, P i (a.val%q i)} =
      ∏ i ∈ s, Nat.card {a : Fin (q i) // P i a.val} := by
  classical
  let C := crtResidues s q hq hp
  have hc (a : Fin (∏ i ∈ s, q i)) (i : s) : (C a i).val=a.val%q i := rfl
  let E : {a : Fin (∏ i ∈ s, q i) // ∀ i∈s, P i (a.val%q i)} ≃
      (∀ i:s, {a : Fin (q i) // P i a.val}) := by
    refine ⟨fun a i => ⟨C a.val i, ?_⟩,fun z => ?_,?_ ,?_⟩
    · rw [hc]
      exact a.2 i i.2
    · let z0 : ∀ i:s, Fin (q i) := fun i => (z i).val
      refine ⟨C.symm z0,?_⟩
      intro i hi
      have hz := (z ⟨i,hi⟩).2
      rw [← hc (C.symm z0) ⟨i,hi⟩,C.apply_symm_apply]
      exact hz
    · intro a
      apply Subtype.ext
      exact C.symm_apply_apply a.val
    · intro z
      funext i
      apply Subtype.ext
      exact congrFun (C.apply_symm_apply (fun i => (z i).val)) i
  rw [Nat.card_congr E,Nat.card_pi]
  exact Finset.prod_coe_sort s (fun i => Nat.card {a : Fin (q i) // P i a.val})

#print axioms crt_card_restricted
end OSP.Erdos976

/-! ## LocalFactor -/
open Polynomial
namespace OSP.Erdos976

theorem affine_mod_const (f : ℤ[X]) (a M : ℤ) (m : ℕ)
    (hm : (m:ℤ)∣M) :
    (f.comp (C a+C M*X)).map (Int.castRingHom (ZMod m)) =
      C ((f.eval a : ℤ):ZMod m) := by
  let z : ℤ →+* ZMod m := Int.castRingHom _
  change (f.comp (C a+C M*X)).map z = C (z (f.eval a))
  have hM : z M=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd M m).mpr hm
  rw [Polynomial.map_comp,Polynomial.map_add,Polynomial.map_mul,map_C,map_C,map_X,hM]
  simp only [map_zero,zero_mul,add_zero,comp_C,eval_map,eval₂_at_apply]

theorem cofactor_nonconstant_dvd (f g : ℤ[X]) (a M : ℤ) (c : ℕ) (p : ℕ)
    (hc : c≠0) (hm : (c:ℤ)*p ∣M) (hg : C (c:ℤ)*g=f.comp (C a+C M*X))
    (j : ℕ) (hj : j≠0) : (p:ℤ)∣g.coeff j := by
  have hm' : ((c*p:ℕ):ℤ)∣M := by exact_mod_cast hm
  have hh := affine_mod_const f a M (c*p) hm'
  have he := congrArg (fun w : (ZMod (c*p))[X] => w.coeff j) hh
  rw [← hg] at he
  simp only [coeff_map,coeff_C_mul,coeff_C,if_neg hj] at he
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd ((c:ℤ)*g.coeff j) (c*p)).mp he
  obtain ⟨u,hu⟩ := hd
  refine ⟨u,?_⟩
  push_cast at hu
  have he : (c:ℤ) * (g.coeff j-(p:ℤ)*u)=0 := by nlinarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (by exact_mod_cast hc))

def root_equiv_affine {K : Type*} [Field K] (f g : K[X]) (a M c : K)
    (hM : M≠0) (hc : c≠0) (he : C c*g=f.comp (C a+C M*X)) :
    {x : K // g.eval x=0} ≃ {y : K // f.eval y=0} := by
  have EqEval (x : K) : c * g.eval x = f.eval (a+M*x) := by
    have h := congrArg (Polynomial.eval x) he
    simpa only [eval_comp,eval_mul,eval_add,eval_C,eval_X] using h
  refine ⟨fun x => ⟨a+M*x.1,by rw [←EqEval,x.2,mul_zero]⟩,
    fun y => ⟨(y.1-a)/M,?_⟩, ?_,?_⟩
  · have hh : a+M*((y.1-a)/M)=y.1 := by field_simp [hM]; ring
    exact (mul_eq_zero.mp (by rw [EqEval,hh,y.2])).resolve_left hc
  · intro x
    apply Subtype.ext
    dsimp
    field_simp [hM]
    <;> ring
  · intro x
    apply Subtype.ext
    dsimp
    field_simp [hM]
    <;> ring

#print axioms cofactor_nonconstant_dvd
#print axioms root_equiv_affine
end OSP.Erdos976

/-! ## BHSpec -/
namespace OSP.Erdos976
open Polynomial Filter

noncomputable def primePrefix (f : ℤ[X]) (N : ℝ) : ℝ := by
  classical
  exact (((Finset.range (Nat.floor N)).filter fun n =>
    let z := f.eval ((n+1:ℕ):ℤ)
    0<z ∧ z.natAbs.Prime).card : ℝ)

noncomputable def modRootCount (f : ℤ[X]) (p : ℕ) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Fin p)).filter fun a =>
    (p:ℤ) ∣ f.eval (a.val:ℤ)).card

noncomputable def localFactor (f : ℤ[X]) (p : ℕ) : ℝ :=
  (1-(modRootCount f p:ℝ)/p)/(1-1/(p:ℝ))

noncomputable def truncatedSeries (f : ℤ[X]) (N : ℕ) : ℝ :=
  ∏ p ∈ ((Finset.range (N+1)).filter Nat.Prime), localFactor f p

def isAdmissible (f : ℤ[X]) : Prop := ∀ p : ℕ, p.Prime → modRootCount f p < p

/-- The one-polynomial Bateman–Horn input, stated as convergence of the
ordered local series and the normalized prime-value count. -/
def SingleBH : Prop :=
  ∀ f : ℤ[X], Irreducible (f.map (Int.castRingHom ℚ)) →
    0<f.natDegree → 0<f.leadingCoeff → isAdmissible f →
    ∃ S : ℝ, 0<S ∧ Tendsto (truncatedSeries f) atTop (nhds S) ∧
      Tendsto (fun N=>Real.log N/N*primePrefix f N) atTop (nhds (S/f.natDegree))

theorem bh_interval (BH : SingleBH) (f : ℤ[X])
    (hi : Irreducible (f.map (Int.castRingHom ℚ))) (hd : 0<f.natDegree)
    (hlead : 0<f.leadingCoeff) (ha : isAdmissible f)
    (a b c e : ℝ) (ha0 : 0<a) (hc0 : 0<c) :
    ∃ S : ℝ, 0<S ∧ Tendsto (truncatedSeries f) atTop (nhds S) ∧
      Tendsto (fun N=>Real.log N/N*(primePrefix f (a*N+b)-primePrefix f (c*N+e)))
        atTop (nhds ((a-c)*(S/f.natDegree))) := by
  obtain ⟨S,hS,htr,hf⟩ := BH f hi hd hlead ha
  exact ⟨S,hS,htr,affine_interval_scale _ _ _ _ _ _ ha0 hc0 hf⟩

#print axioms bh_interval
end OSP.Erdos976

/-! ## Cofactor -/
open Polynomial
open scoped BigOperators
namespace OSP.Erdos976

theorem affine_coeff_dvd (f : ℤ[X]) (a M : ℤ) (c : ℕ)
    (hcM : (c:ℤ)∣M) (hca : (c:ℤ)∣f.eval a) :
    ∀ i, (c:ℤ)∣(f.comp (C a+C M*X)).coeff i := by
  let z : ℤ →+* ZMod c := Int.castRingHom _
  have hM : z M = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd M c).mpr hcM
  have ha : z (f.eval a) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (f.eval a) c).mpr hca
  have pzero : (f.comp (C a+C M*X)).map z = 0 := by
    rw [Polynomial.map_comp,Polynomial.map_add,Polynomial.map_mul,map_C,map_C,map_X,hM]
    simp only [map_zero,zero_mul,add_zero,comp_C,eval_map]
    simpa only [eval₂_at_apply, map_zero] using congrArg C ha
  intro i
  have h := congrArg (fun p : (ZMod c)[X] => p.coeff i) pzero
  simp only [coeff_map,coeff_zero] at h
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ c).mp h

theorem exists_affine_cofactor (f : ℤ[X]) (a M : ℤ) (c : ℕ)
    (hcM : (c:ℤ)∣M) (hca : (c:ℤ)∣f.eval a) :
    ∃ g : ℤ[X], C (c:ℤ)*g=f.comp (C a+C M*X) := by
  classical
  let p := f.comp (C a+C M*X)
  let g : ℤ[X] := ∑ i ∈ Finset.range (p.natDegree+1), monomial i (p.coeff i / (c:ℤ))
  refine ⟨g,?_⟩
  ext i
  rw [coeff_C_mul]
  dsimp [g]
  rw [finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq' _ _ (fun j => p.coeff j / (c:ℤ))]
  split_ifs with h
  · exact Int.mul_ediv_cancel' (affine_coeff_dvd f a M c hcM hca i)
  · simp only [mul_zero]
    have hi : p.natDegree < i := by simpa using h
    exact (coeff_eq_zero_of_natDegree_lt (p:=p) hi).symm

#print axioms exists_affine_cofactor
end OSP.Erdos976

/-! ## CofactorBH -/
namespace OSP.Erdos976
open Polynomial

noncomputable def affineEquiv {K : Type*} [Field K] (a M : K) (hM : M≠0) :
    K[X] ≃+* K[X] := by
  refine { (compRingHom (C a+C M*X)) with
    invFun := fun f => f.comp (C (-(a/M))+C M⁻¹*X)
    left_inv := ?_, right_inv := ?_ }
  · intro f
    have H : (C a+C M*X : K[X]).comp (C (-(a/M))+C M⁻¹*X)=X := by
      simp only [add_comp,mul_comp,C_comp,X_comp,mul_add,← add_assoc,← mul_assoc,← C_mul,← C_add]
      rw [show a+M*(-(a/M))=0 by field_simp [hM] <;> ring,
          show M*M⁻¹=1 from mul_inv_cancel₀ hM,C_0,zero_add,C_1,one_mul]
    change (f.comp (C a+C M*X)).comp (C (-(a/M))+C M⁻¹*X) = f
    rw [comp_assoc,H,comp_X]
  · intro f
    have H : (C (-(a/M))+C M⁻¹*X : K[X]).comp (C a+C M*X)=X := by
      simp only [add_comp,mul_comp,C_comp,X_comp,mul_add,← add_assoc,← mul_assoc,← C_mul,← C_add]
      rw [show -(a/M)+M⁻¹*a=0 by field_simp [hM] <;> ring,
          show M⁻¹*M=1 from inv_mul_cancel₀ hM,C_0,zero_add,C_1,one_mul]
    change (f.comp (C (-(a/M))+C M⁻¹*X)).comp (C a+C M*X) = f
    rw [comp_assoc,H,comp_X]

theorem cofactor_irreducible_degree (f g : ℤ[X]) (a M c : ℤ)
    (hM : 0<M) (hc : 0<c) (hf : 0<f.leadingCoeff)
    (hi : Irreducible (f.map (Int.castRingHom ℚ)))
    (h : C c*g=f.comp (C a+C M*X)) :
    Irreducible (g.map (Int.castRingHom ℚ)) ∧ g.natDegree=f.natDegree ∧ 0<g.leadingCoeff := by
  have hMq : (M:ℚ)≠0 := by exact_mod_cast hM.ne'
  have hcq : (c:ℚ)≠0 := by exact_mod_cast hc.ne'
  let fQ := f.map (Int.castRingHom ℚ)
  let gQ := g.map (Int.castRingHom ℚ)
  have T : C (c:ℚ)*gQ = fQ.comp (C (a:ℚ)+C (M:ℚ)*X) := by
    have z := congrArg (Polynomial.map (Int.castRingHom ℚ)) h
    simp only [Polynomial.map_comp,Polynomial.map_add,Polynomial.map_mul,map_C,map_X] at z
    exact z
  have I : Irreducible (fQ.comp (C (a:ℚ)+C (M:ℚ)*X)) :=
    (MulEquiv.irreducible_iff (affineEquiv (a:ℚ) M hMq).toMulEquiv).mpr hi
  have U : IsUnit (C (c:ℚ)) := (isUnit_iff_ne_zero.mpr hcq).map C
  rw [← T,mul_comm,irreducible_mul_isUnit U] at I
  refine ⟨I,?_⟩
  have degree : (C a+C M*X).natDegree=1 := by
    rw [add_comm, natDegree_add_eq_left_of_natDegree_lt]
    · simp [hM.ne']
    · simp [hM.ne']
  have dg := congrArg natDegree h
  rw [natDegree_C_mul hc.ne',natDegree_comp,degree,mul_one] at dg
  refine ⟨dg,?_⟩
  have H := congrArg (fun p : ℤ[X] => p.coeff g.natDegree) h
  rw [coeff_C_mul,coeff_natDegree] at H
  have hdC : (f.comp (C a+C M*X)).natDegree=g.natDegree := by rw [natDegree_comp,degree,mul_one,dg]
  rw [← hdC,coeff_natDegree,leadingCoeff_comp (by rw [degree]; decide)] at H
  have K : (C a+C M*X).leadingCoeff=M := by
    rw [← coeff_natDegree,degree]
    simp only [coeff_add, coeff_C, coeff_C_mul, coeff_X_one, if_neg (show (1:ℕ)≠0 by decide), zero_add,mul_one]
  rw [K] at H
  have Hpos : 0<c*g.leadingCoeff := by rw [H]; exact mul_pos hf (pow_pos hM _)
  exact pos_of_mul_pos_right Hpos hc.le

#print axioms cofactor_irreducible_degree
end OSP.Erdos976

/-! ## LocalBHConst -/
namespace OSP.Erdos976
open Polynomial

theorem mod_cofactor_constant (f g : ℤ[X]) (a M : ℤ) (c p : ℕ)
    (hc : c≠0) (hm : (c:ℤ)*p∣M) (h : C (c:ℤ)*g=f.comp (C a+C M*X)) :
    modRootCount g p = if (c:ℤ)*p ∣ f.eval a then p else 0 := by
  classical
  let z : ℤ →+* ZMod p := Int.castRingHom _
  have Hp : g.map z=C (z (g.coeff 0)) := by
    ext i
    by_cases H : i=0
    · subst i
      simp only [coeff_map,coeff_C_zero]
    · rw [coeff_map,coeff_C,if_neg H]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
        (cofactor_nonconstant_dvd f g a M c p hc hm h i H)
  have h0 := congrArg (fun t : ℤ[X] => t.eval 0) h
  simp only [eval_mul,eval_C,eval_comp,eval_add,eval_X,mul_zero,add_zero,← coeff_zero_eq_eval_zero] at h0
  have eqv : ((c:ℤ)*p∣f.eval a) ↔ (p:ℤ)∣g.coeff 0 := by
    rw [← h0]
    constructor
    · rintro ⟨k,hk⟩
      refine ⟨k,?_⟩
      exact mul_left_cancel₀ (show (c:ℤ)≠0 by exact_mod_cast hc) (by rw [hk,mul_assoc])
    · rintro ⟨k,hk⟩; exact ⟨k,by rw [hk,mul_assoc]⟩
  have root (u : ℤ) : ((p:ℤ)∣g.eval u) ↔ (p:ℤ)∣g.coeff 0 := by
    have K := congrArg (fun g : (ZMod p)[X] => g.eval (z u)) Hp
    rw [eval_C,eval_map,eval₂_at_apply] at K
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).symm.trans
      ((congrArg (·=0) K).to_iff.trans (ZMod.intCast_zmod_eq_zero_iff_dvd _ _))
  classical
  simp only [eqv]
  unfold modRootCount
  simp_rw [root]
  split_ifs with hb <;> simp [hb]

noncomputable def modRootsEquiv (f : ℤ[X]) (p : ℕ) [NeZero p] :
    {a : Fin p // (p:ℤ)∣f.eval (a.val:ℤ)} ≃
    {a : ZMod p // (f.map (Int.castRingHom (ZMod p))).eval a=0} := by
  let R : Fin p ≃ ZMod p :=
    ⟨fun a => a.val,fun a => ⟨a.val,ZMod.val_lt a⟩,
      fun a => Fin.ext (ZMod.val_natCast_of_lt a.isLt),ZMod.natCast_zmod_val⟩
  refine R.subtypeEquiv ?_
  intro a
  change ((p:ℤ)∣f.eval (a.val:ℤ)) ↔
    (f.map (Int.castRingHom (ZMod p))).eval ((a.val:ℕ):ZMod p)=0
  have J : (Int.castRingHom (ZMod p)) (a.val:ℤ) = ((a.val:ℕ):ZMod p) := map_natCast _ _
  rw [← J,eval_map,eval₂_at_apply]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).symm

theorem modRootCount_natCard (f : ℤ[X]) (p : ℕ) :
    modRootCount f p = Nat.card {a : Fin p // (p:ℤ) ∣ f.eval (a.val:ℤ)} := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

#print axioms mod_cofactor_constant
#print axioms modRootsEquiv
end OSP.Erdos976

/-! ## LocalBHUnram -/
namespace OSP.Erdos976
open Polynomial
set_option maxHeartbeats 240000 in
theorem mod_cofactor_unramified (f g : ℤ[X]) (a M : ℤ) (c p : ℕ)
    (hp : p.Prime) (hm : ¬(p:ℤ)∣M) (hc : ¬(p:ℤ)∣c)
    (h : C (c:ℤ)*g=f.comp (C a+C M*X)) :
    modRootCount g p = modRootCount f p := by
  haveI : Fact (Nat.Prime p) := ⟨hp⟩
  let z : ℤ →+* ZMod p := Int.castRingHom _
  have hM : z M≠0 := fun H => hm ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp H)
  have hC : z (c:ℤ)≠0 := fun H => hc ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp H)
  have H := congrArg (Polynomial.map z) h
  simp only [Polynomial.map_comp,Polynomial.map_add,Polynomial.map_mul,map_C,map_X] at H
  let e : {a : Fin p // (p:ℤ)∣g.eval (a.val:ℤ)} ≃ {a : Fin p // (p:ℤ)∣f.eval (a.val:ℤ)} := (modRootsEquiv g p).trans
    ((root_equiv_affine (f.map z) (g.map z) (z a) (z M) (z (c:ℤ)) hM hC H).trans (modRootsEquiv f p).symm)
  classical
  rw [modRootCount_natCard,modRootCount_natCard]
  exact Nat.card_congr e

#print axioms mod_cofactor_unramified
end OSP.Erdos976

/-! ## EulerSplit -/
namespace OSP.Erdos976
open Polynomial Filter

noncomputable def goodPart (f : ℤ[X]) (S : Finset ℕ) (N : ℕ) : ℝ :=
  ∏ p ∈ ((Finset.range (N+1)).filter fun p => p.Prime ∧ p∉S), localFactor f p

noncomputable def changedFactor (S : Finset ℕ) : ℝ :=
  ∏ p ∈ S, (1-1/(p:ℝ))⁻¹

theorem factor_positive (S : Finset ℕ) (hs : ∀ p∈S, p.Prime) :
    0<changedFactor S := by
  unfold changedFactor
  apply Finset.prod_pos
  intro p hp
  have H : (1:ℝ)<p := by exact_mod_cast (hs p hp).one_lt
  exact inv_pos.mpr (sub_pos.mpr ((div_lt_one (show 0<(p:ℝ) by linarith)).mpr H))

theorem localFactor_partition (f g : ℤ[X]) (S : Finset ℕ)
    (hSp : ∀ p∈S, p.Prime)
    (hS : ∀ p∈S, modRootCount g p=0)
    (hF : ∀ p : ℕ, p.Prime → p∉S → modRootCount g p=modRootCount f p) :
    truncatedSeries g =ᶠ[atTop] fun N => changedFactor S*goodPart f S N := by
  classical
  have hS' : ∀ᶠ N : ℕ in atTop, ∀ p∈S, p≤N := by
    apply eventually_ge_atTop (S.sup id) |>.mono
    intro N hN p hp
    exact (Finset.le_sup (f:=id) hp).trans hN
  filter_upwards [hS'] with N hN
  let T := (Finset.range (N+1)).filter Nat.Prime
  have st : S⊆T := by
    intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hN p hp)),hSp p hp⟩
  have e1 : T.filter (·∈S) = S := by
    ext p
    constructor
    · intro h; exact (Finset.mem_filter.mp h).2
    · intro h; exact Finset.mem_filter.mpr ⟨st h,h⟩
  have e2 : T.filter (·∉S) = (Finset.range (N+1)).filter (fun p=>p.Prime ∧ p∉S) := by
    ext p
    simp [T,and_assoc]
  change (∏ p∈T, localFactor g p)=_
  rw [← Finset.prod_filter_mul_prod_filter_not T (·∈S),e1,e2]
  congr 1
  · unfold changedFactor
    apply Finset.prod_congr rfl
    intro p hp
    unfold localFactor
    simp [hS p hp,one_div]
  · unfold goodPart
    apply Finset.prod_congr rfl
    intro p hp
    obtain ⟨_,hp0,hpS⟩ := Finset.mem_filter.mp hp
    simp [localFactor,hF p hp0 hpS]

/-- The good part of the ordered product converges whenever one productive cofactor does. -/
theorem goodPart_limit (f g : ℤ[X]) (S : Finset ℕ)
    (hSp : ∀ p∈S, p.Prime)
    (hS : ∀ p∈S, modRootCount g p=0)
    (hF : ∀ p : ℕ, p.Prime → p∉S → modRootCount g p=modRootCount f p)
    (L : ℝ) (h : Tendsto (truncatedSeries g) atTop (nhds L)) :
    Tendsto (goodPart f S) atTop (nhds (L / changedFactor S)) := by
  have c := (factor_positive S hSp).ne'
  have H := h.div_const (changedFactor S)
  apply H.congr'
  filter_upwards [localFactor_partition f g S hSp hS hF] with N hN
  rw [hN]
  exact mul_div_cancel_left₀ _ c

#print axioms localFactor_partition
#print axioms goodPart_limit
end OSP.Erdos976

/-! ## FixedAdmissibility -/
namespace OSP.Erdos976
open Polynomial

def FixedDivisor (f : ℤ[X]) (D : ℕ) : Prop :=
  (∀ n : ℤ, (D:ℤ)∣f.eval n) ∧
  (∀ q : ℕ, (∀ n : ℤ, (q:ℤ)∣f.eval n) → q∣D)

theorem fixedDivisor_root_lt (f : ℤ[X]) (D p : ℕ)
    (hD : FixedDivisor f D) (hp : p.Prime) (hn : ¬p∣D) :
    modRootCount f p < p := by
  classical
  haveI : NeZero p := ⟨hp.ne_zero⟩
  let S := (Finset.univ : Finset (Fin p)).filter fun a => (p:ℤ)∣f.eval (a.val:ℤ)
  change S.card<p
  have hs : S⊆Finset.univ := Finset.subset_univ _
  have H := Finset.card_le_card hs
  rw [Finset.card_univ,Fintype.card_fin] at H
  apply lt_of_le_of_ne H
  intro j
  have eqS : S=Finset.univ := by
    apply Finset.eq_of_subset_of_card_le hs
    simpa using j.ge
  apply hn (hD.2 p ?_)
  intro n
  let z := Int.castRingHom (ZMod p)
  let u : Fin p := ⟨(z n).val,ZMod.val_lt _⟩
  have hu : u∈S := by rw [eqS]; simp
  have hpv := (Finset.mem_filter.mp hu).2
  have Hval : z (u.val:ℤ) = z n := by
    rw [map_natCast]
    exact ZMod.natCast_zmod_val _
  have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hpv
  change z (f.eval (u.val:ℤ))=0 at hh
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  change z (f.eval n)=0
  rw [← eval₂_at_apply,← Hval,eval₂_at_apply]
  exact hh

theorem cofactor_admissible_with_productive (f g : ℤ[X]) (D c : ℕ) (a M : ℤ)
    (hD : FixedDivisor f D) (hDc : D∣c) (hc : c≠0)
    (h : C (c:ℤ)*g=f.comp (C a+C M*X))
    (hm : ∀ p : ℕ, p.Prime → p∣c → (c:ℤ)*p∣M)
    (hm' : ∀ p : ℕ, p.Prime → ¬p∣c → ¬(p:ℤ)∣M)
    (hprod : ∀ p : ℕ, p.Prime → p∣c → ¬(c:ℤ)*p∣f.eval a) :
    isAdmissible g := by
  intro p hp
  by_cases Hd : p∣c
  · rw [mod_cofactor_constant f g a M c p hc (hm p hp Hd) h,if_neg (hprod p hp Hd)]
    exact hp.pos
  · have Hd' : ¬(p:ℤ)∣c := by exact_mod_cast Hd
    rw [mod_cofactor_unramified f g a M c p hp (hm' p hp Hd) Hd' h]
    exact fixedDivisor_root_lt f D p hD hp (fun r => Hd (r.trans hDc))

#print axioms fixedDivisor_root_lt
#print axioms cofactor_admissible_with_productive
end OSP.Erdos976

/-! ## ValuationModuli -/
namespace OSP.Erdos976
open Polynomial
open scoped BigOperators

def cofactorModulus (c : ℕ) : ℕ :=
  ∏ p ∈ c.primeFactors, p^(c.factorization p+1)

theorem modulus_factorization (c : ℕ) (hc : c≠0) :
    cofactorModulus c = c * ∏ p ∈ c.primeFactors, p := by
  unfold cofactorModulus
  simp_rw [pow_succ]
  rw [Finset.prod_mul_distrib]
  congr 1
  exact Nat.prod_factorization_pow_eq_self hc

theorem modulus_contains_cofactor (c : ℕ) (hc : c≠0) : c∣cofactorModulus c :=
  modulus_factorization c hc ▸ dvd_mul_right c _

theorem modulus_contains_local_cp (c p : ℕ) (hc : c≠0) (hp : p.Prime)
    (hpc : p∣c) : c*p∣cofactorModulus c := by
  rw [modulus_factorization c hc]
  exact Nat.mul_dvd_mul_left c (Finset.dvd_prod_of_mem id (hp.mem_primeFactors hpc hc))

theorem modulus_unramified_outside (c p : ℕ) (hc : c≠0)
    (hp : p.Prime) (hn : ¬p∣c) : ¬p∣cofactorModulus c := by
  rw [modulus_factorization c hc, hp.dvd_mul]
  refine not_or.mpr ⟨hn,?_⟩
  apply (Nat.prime_iff.mp hp).not_dvd_finsetProd
  intro q hq h
  have H := (Nat.dvd_prime (Nat.prime_of_mem_primeFactors hq)).mp h
  rcases H with E|E
  · exact hp.ne_one E
  · subst q
    exact hn (Nat.dvd_of_mem_primeFactors hq)

theorem exact_high_power (c p n : ℕ) (hc : c≠0) (hp : p.Prime) (h : c∣n) :
    c*p∣n ↔ p^(c.factorization p+1)∣n := by
  by_cases hn : n=0
  · simp [hn]
  rw [hp.pow_dvd_iff_le_factorization hn,
      ← Nat.factorization_le_iff_dvd (mul_ne_zero hc hp.ne_zero) hn,
      Nat.factorization_mul hc hp.ne_zero,hp.factorization]
  constructor
  · intro H
    simpa using H p
  · intro H
    have H0 := (Nat.factorization_le_iff_dvd hc hn).2 h
    intro q
    by_cases Eq : q=p
    · subst q
      simpa using H
    · simpa [Finsupp.single_eq_of_ne Eq] using H0 q

theorem fixedDivisor_exact_local_exists (f : ℤ[X]) (D p : ℕ) (hD : FixedDivisor f D)
    (hD0 : 0<D) (hp : p.Prime) :
    ∃ n : ℤ, ¬((p^(D.factorization p+1):ℕ):ℤ)∣f.eval n := by
  by_contra H
  push Not at H
  have d : D*p∣D := hD.2 (D*p) fun n=> by
    have Hd : D∣(f.eval n).natAbs := by exact (Int.natCast_dvd_natCast.mp (by simpa using Int.dvd_natAbs.mpr (hD.1 n)))
    have Hp : p^(D.factorization p+1)∣(f.eval n).natAbs := by exact (Int.natCast_dvd_natCast.mp (by simpa using Int.dvd_natAbs.mpr (H n)))
    have Hdp := (exact_high_power D p (f.eval n).natAbs hD0.ne' hp Hd).2 Hp
    have hh : ((D*p:ℕ):ℤ)∣((f.eval n).natAbs:ℤ) := by exact_mod_cast Hdp
    simpa using Int.dvd_natAbs.mp hh
  have le := Nat.le_of_dvd hD0 d
  have Hlt : D<D*p := lt_mul_of_one_lt_right hD0 hp.one_lt
  exact (not_lt_of_ge le) Hlt

#print axioms modulus_factorization
#print axioms modulus_unramified_outside
#print axioms exact_high_power
#print axioms fixedDivisor_exact_local_exists
end OSP.Erdos976

/-! ## ProductiveCRT -/
namespace OSP.Erdos976
open Polynomial
open scoped Function BigOperators

def localValuationTest (f : ℤ[X]) (c p : ℕ) (a : ℤ) : Prop :=
  ((p^(c.factorization p):ℕ):ℤ) ∣ f.eval a ∧
    ¬ ((p^(c.factorization p+1):ℕ):ℤ) ∣ f.eval a

theorem eval_dvd_periodic (f : ℤ[X]) (d : ℕ) (a b : ℤ)
    (h : (a:ZMod d)=(b:ZMod d)) : ((d:ℤ)∣f.eval a) ↔ (d:ℤ)∣f.eval b := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  let z := Int.castRingHom (ZMod d)
  change z (f.eval a)=0 ↔ z (f.eval b)=0
  rw [← eval₂_at_apply, ← eval₂_at_apply]
  change eval₂ z (a:ZMod d) f=0 ↔ eval₂ z (b:ZMod d) f=0
  rw [h]

theorem low_cast_eq {d e : ℕ} (hde : d∣e) (a b : ℤ) (h : (a:ZMod e)=(b:ZMod e)) :
    (a:ZMod d)=(b:ZMod d) := by
  let v := ZMod.castHom hde (ZMod d)
  have := congrArg v h
  simpa only [map_intCast] using this

theorem valuation_test_periodic (f : ℤ[X]) (c p : ℕ) (a b : ℤ)
    (h : (a:ZMod (p^(c.factorization p+1)))=(b:ZMod (p^(c.factorization p+1)))) :
    localValuationTest f c p a ↔ localValuationTest f c p b := by
  have d : p^c.factorization p∣p^(c.factorization p+1) := by rw [pow_succ]; exact dvd_mul_right _ _
  unfold localValuationTest
  rw [eval_dvd_periodic _ _ _ _ (low_cast_eq d _ _ h),eval_dvd_periodic _ _ _ _ h]

theorem crt_local_pairwise (c : ℕ) :
    Set.Pairwise (↑c.primeFactors : Set ℕ) (Nat.Coprime on (fun p=>p^(c.factorization p+1))) := by
  intro p hp q hq hpq
  change (p^(c.factorization p+1)).Coprime (q^(c.factorization q+1))
  have hp0 := Nat.prime_of_mem_primeFactors (show p∈c.primeFactors from hp)
  have hq0 := Nat.prime_of_mem_primeFactors (show q∈c.primeFactors from hq)
  have cc : Nat.Coprime p q := (Nat.coprime_primes hp0 hq0).mpr hpq
  exact (cc.pow_left _).pow_right _

theorem productive_residue_count (f : ℤ[X]) (c : ℕ) :
    Nat.card {a : Fin (cofactorModulus c) // ∀ p∈c.primeFactors, localValuationTest f c p a.val} =
      ∏ p ∈ c.primeFactors,
      Nat.card {a : Fin (p^(c.factorization p+1)) // localValuationTest f c p a.val} := by
  classical
  let q := fun p=>p^(c.factorization p+1)
  have hq : ∀ i∈c.primeFactors, q i≠0 :=
    fun p hp => pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero
  have H := crt_card_restricted c.primeFactors q hq (crt_local_pairwise c)
    (fun p a=>localValuationTest f c p (a:ℤ))
  apply Eq.trans _ H
  apply Nat.card_congr
  apply Equiv.subtypeEquiv (Equiv.refl _)
  intro a
  change (∀ p∈c.primeFactors, localValuationTest f c p a.val) ↔
    (∀ p∈c.primeFactors, localValuationTest f c p (a.val%q p:ℕ))
  have L (p : ℕ) : (a.val:ZMod (q p))=((a.val%q p:ℕ):ZMod (q p)) := by
    exact (ZMod.natCast_eq_natCast_iff _ _ _).2 (Nat.mod_modEq _ _).symm
  constructor <;> intro T p hp
  · exact (valuation_test_periodic f c p _ _ (by simpa only [Int.cast_natCast] using L p)).mp (T p hp)
  · exact (valuation_test_periodic f c p _ _ (by simpa only [Int.cast_natCast] using L p)).mpr (T p hp)

theorem fixedDivisor_local_card_pos (f : ℤ[X]) (D p : ℕ) (hD : FixedDivisor f D)
    (h0 : 0<D) (hp : p.Prime) :
    0 < Nat.card {a : Fin (p^(D.factorization p+1)) // localValuationTest f D p a.val} := by
  classical
  obtain ⟨n,hn⟩ := fixedDivisor_exact_local_exists f D p hD h0 hp
  let k := p^(D.factorization p+1)
  letI : NeZero k := ⟨pow_ne_zero _ hp.ne_zero⟩
  let a : Fin k := ⟨(n:ZMod k).val,ZMod.val_lt _⟩
  have Ht : localValuationTest f D p n := by
    refine ⟨?_,hn⟩
    have Hd : D∣(f.eval n).natAbs := by
      exact Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr (hD.1 n))
    have Hpow : p^D.factorization p∣D :=
      (hp.pow_dvd_iff_le_factorization h0.ne').2 le_rfl
    have A : ((p^D.factorization p:ℕ):ℤ)∣((f.eval n).natAbs:ℤ) := by exact_mod_cast Hpow.trans Hd
    exact Int.dvd_natAbs.mp A
  have E : (n:ZMod k)=((a.val:ℤ):ZMod k) := by
    rw [Int.cast_natCast]; exact (ZMod.natCast_zmod_val _).symm
  have Ha := (valuation_test_periodic f D p _ _ E).mp Ht
  haveI : Nonempty {a : Fin k // localValuationTest f D p a.val} := ⟨⟨a,Ha⟩⟩
  exact Nat.card_pos

#print axioms productive_residue_count
#print axioms fixedDivisor_local_card_pos
end OSP.Erdos976

/-! ## ProductiveGlue -/
namespace OSP.Erdos976
open Polynomial
open scoped BigOperators

theorem all_low_valuations {c n : ℕ} (hc : c≠0) :
    c∣n ↔ ∀ p∈c.primeFactors, p^c.factorization p∣n := by
  by_cases hn : n=0
  · simp [hn]
  rw [← Nat.factorization_le_iff_dvd hc hn]
  constructor
  · intro h p hp
    exact ((Nat.prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization hn).mpr (h p)
  · intro h p
    by_cases hp : p∈c.primeFactors
    · exact ((Nat.prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization hn).mp (h p hp)
    · have z : c.factorization p = 0 := by
        rw [← Nat.support_factorization] at hp
        exact Finsupp.notMem_support_iff.mp hp
      simp [z]

theorem int_cofactor_valuation_iff (f : ℤ[X]) (c : ℕ) (hc : c≠0) (a : ℤ) :
    (∀ p∈c.primeFactors, localValuationTest f c p a) ↔
      ((c:ℤ)∣f.eval a) ∧ ∀ p∈c.primeFactors, ¬(c:ℤ)*p∣f.eval a := by
  let n := (f.eval a).natAbs
  have D (d : ℕ) : ((d:ℤ)∣f.eval a) ↔ d∣n :=
    Int.dvd_natAbs.symm.trans Int.natCast_dvd_natCast
  constructor
  · intro h
    have c0 : c∣n := (all_low_valuations hc).mpr fun p hp => (D _).mp (h p hp).1
    refine ⟨(D _).mpr c0,?_⟩
    intro p hp H
    have hN : c*p∣n := (D (c*p)).mp (by exact_mod_cast H)
    exact (h p hp).2 ((D _).mpr ((exact_high_power c p n hc (Nat.prime_of_mem_primeFactors hp) c0).mp hN))
  · rintro ⟨hc0,h⟩ p hp
    have H := (D _).mp hc0
    refine ⟨(D _).mpr ((all_low_valuations hc).mp H p hp),?_⟩
    intro k
    have k' := (exact_high_power c p n hc (Nat.prime_of_mem_primeFactors hp) H).mpr ((D _).mp k)
    have z := (D (c*p)).mpr k'
    exact h p hp (by exact_mod_cast z)

theorem fixedDivisor_productive_nonempty (f : ℤ[X]) (D : ℕ)
    (hD : FixedDivisor f D) (hD0 : 0<D) :
    0 < Nat.card {a : Fin (cofactorModulus D) // ∀ p∈D.primeFactors, localValuationTest f D p a.val} := by
  rw [productive_residue_count]
  exact Finset.prod_pos fun p hp =>
    fixedDivisor_local_card_pos f D p hD hD0 (Nat.prime_of_mem_primeFactors hp)

noncomputable def localDensity (f : ℤ[X]) (c p : ℕ) : ℝ :=
  (Nat.card {a : Fin (p^(c.factorization p+1)) // localValuationTest f c p a.val} : ℝ) /
    (p^(c.factorization p+1):ℕ)

theorem productive_ratio (f : ℤ[X]) (c : ℕ) :
    (Nat.card {a : Fin (cofactorModulus c) // ∀ p∈c.primeFactors, localValuationTest f c p a.val} : ℝ) /
      (cofactorModulus c:ℝ) =
    ∏ p ∈ c.primeFactors, localDensity f c p := by
  rw [productive_residue_count]
  unfold cofactorModulus localDensity
  rw [Finset.prod_div_distrib]
  push_cast
  rfl

#print axioms int_cofactor_valuation_iff
#print axioms fixedDivisor_productive_nonempty
#print axioms productive_ratio
end OSP.Erdos976

/-! ## ProductiveBH -/
namespace OSP.Erdos976
open Polynomial Filter

theorem actual_productive_bh
    (BH : SingleBH) (f : ℤ[X]) (d c D : ℕ) (a : ℤ) (hc : c≠0)
    (hD : FixedDivisor f D) (hDc : D∣c)
    (hI : Irreducible (f.map (Int.castRingHom ℚ)))
    (hd : f.natDegree=d) (hd0 : 0<d) (hL : 0<f.leadingCoeff)
    (ha : ∀ p∈c.primeFactors, localValuationTest f c p a) :
    ∃ g : ℤ[X], C (c:ℤ)*g=f.comp (C a+C ((cofactorModulus c:ℕ):ℤ)*X) ∧
      ∃ S : ℝ, 0<S ∧
        Tendsto (goodPart f c.primeFactors) atTop (nhds S) ∧
        Tendsto (fun N=>Real.log N/N*primePrefix g N) atTop
          (nhds ((changedFactor c.primeFactors*S)/d)) := by
  let M := cofactorModulus c
  have hM : 0<M := by
    unfold M cofactorModulus
    exact Finset.prod_pos fun p hp => pow_pos (Nat.pos_of_mem_primeFactors hp) _
  obtain ⟨hc0,hprod0⟩ := (int_cofactor_valuation_iff f c hc a).mp ha
  have cM : (c:ℤ) ∣ (M:ℤ) := by exact_mod_cast modulus_contains_cofactor c hc
  obtain ⟨g,hg⟩ := exists_affine_cofactor f a M c cM hc0
  have HM (p : ℕ) (hp : p.Prime) (hpc : p∣c) : (c:ℤ)*p∣(M:ℤ) := by
    exact_mod_cast modulus_contains_local_cp c p hc hp hpc
  have HU (p : ℕ) (hp : p.Prime) (hpc : ¬p∣c) : ¬(p:ℤ)∣(M:ℤ) := by
    exact_mod_cast modulus_unramified_outside c p hc hp hpc
  have hp0 (p : ℕ) (hp : p.Prime) (hpc : p∣c) : ¬(c:ℤ)*p∣f.eval a :=
    hprod0 p (hp.mem_primeFactors hpc hc)
  obtain ⟨gi,gd,gp⟩ := cofactor_irreducible_degree f g a M c (by exact_mod_cast hM)
    (by exact_mod_cast Nat.pos_of_ne_zero hc) hL hI hg
  have hdg : g.natDegree=d := gd.trans hd
  obtain ⟨L,hP,htr,hpr⟩ := BH g gi (hdg.symm ▸ hd0) gp
    (cofactor_admissible_with_productive f g D c a M hD hDc hc hg HM HU hp0)
  have hS (p : ℕ) (hp : p∈c.primeFactors) : modRootCount g p=0 := by
    have pr := Nat.prime_of_mem_primeFactors hp
    have dv := Nat.dvd_of_mem_primeFactors hp
    rw [mod_cofactor_constant f g a M c p hc (HM p pr dv) hg,if_neg (hprod0 p hp)]
  have Hf (p : ℕ) (hp : p.Prime) (hpc : p∉c.primeFactors) :
      modRootCount g p=modRootCount f p := by
    have hn : ¬p∣c := fun h=>hpc (hp.mem_primeFactors h hc)
    exact mod_cofactor_unramified f g a M c p hp (HU p hp hn) (by exact_mod_cast hn) hg
  let F := changedFactor c.primeFactors
  have hF : 0<F := factor_positive _ fun _ hp=>Nat.prime_of_mem_primeFactors hp
  refine ⟨g,hg,L/F,div_pos hP hF,?_ ,?_⟩
  · exact goodPart_limit f g c.primeFactors
      (fun _ hp=>Nat.prime_of_mem_primeFactors hp) hS Hf L htr
  · rw [hdg] at hpr
    simpa [F,mul_div_cancel₀ _ hF.ne'] using hpr

#print axioms actual_productive_bh
end OSP.Erdos976

/-! ## CofactorWindow -/
namespace OSP.Erdos976
open Polynomial Filter

/-- Bounded finite candidate cofactors with no rounding exception above A/t. -/
theorem eventual_cofactor_cutoff (d : ℕ) (hd : 0<d) (f : ℝ[X]) (A t : ℝ)
    (hA : 0≤A) (ht : 0<t) (hf : f.natDegree≤d) (hfc : f.coeff d=A) :
    ∀ᶠ N : ℝ in atTop, ∀ (m : ℝ) (c : ℕ), 1≤m → m≤N → (c:ℝ)*t*N^d≤f.eval m →
      (c:ℝ)≤A/t := by
  obtain ⟨L,hL,HL⟩ := all_cofactors_bound d hd f A t ht hf hfc hA
  let z : ℤ := ⌊A/t⌋
  let δ : ℝ := (z:ℝ)+1-A/t
  have hδ : 0<δ := sub_pos.mpr (Int.lt_floor_add_one (A/t))
  have hn : Tendsto (fun N : ℝ=>L/(t*N)) atTop (nhds 0) :=
    (tendsto_id.const_mul_atTop ht).const_div_atTop L
  filter_upwards [hn.eventually (gt_mem_nhds hδ)] with N hN
  intro m c hm hmn he
  have B := HL m N c hm hmn he
  have H : (c:ℝ) < (z:ℝ)+1 := by dsimp [δ] at hN; linarith
  have hI : (c:ℤ)<z+1 := by exact_mod_cast H
  have H' : (c:ℝ)≤(z:ℝ) := by exact_mod_cast (show (c:ℤ)≤z by omega)
  exact H'.trans (Int.floor_le _)

/-- The equality cofactor's indices lie within a fixed distance of the right endpoint. -/
theorem boundary_cofactor_band (d : ℕ) (hd : 0<d) (f : ℝ[X]) (A t : ℝ)
    (hA : 0<A) (ht : 0<t) (hf : f.natDegree≤d) (hfc : f.coeff d=A) :
    ∃ K : ℝ, 0≤K ∧ ∀ (m N : ℝ) (c : ℕ), (c:ℝ)=A/t →
      1≤m → m≤N → (c:ℝ)*t*N^d≤f.eval m → N-K≤m := by
  obtain ⟨K,hK,H⟩ := threshold_band d hd f A 1 hA one_pos hf hfc
  refine ⟨K,hK,?_⟩
  intro m N c hc hm hmn he
  have e : (c:ℝ)*t=A := by rw [hc]; field_simp
  rw [e] at he
  have Q := (H m N hm hmn).1
  simpa only [one_pow,mul_one,one_mul] using Q (by simpa using he)

/-- Large factors have indices at least ηN, with positivity of f at those indices. -/
theorem large_indices (d : ℕ) (hd : 0<d) (f : ℝ[X]) (A t : ℝ)
    (hA : 0<A) (ht : 0<t) (hf : f.natDegree≤d) (hfc : f.coeff d=A) :
    ∃ η : ℝ, 0<η ∧ ∀ᶠ N : ℝ in atTop, ∀ m : ℝ, 1≤m → m≤N →
      t*N^d≤|f.eval m| → η*N≤m ∧ 0<f.eval m := by
  obtain ⟨L,hL,HL⟩ := leading_error f d hd hf A hfc
  let η := min 1 (t/(A+L))
  have hAL : 0<A+L := by linarith
  have hη : 0<η := lt_min zero_lt_one (div_pos ht hAL)
  have hη1 : η≤1 := min_le_left _ _
  have hηt : η≤t/(A+L) := min_le_right _ _
  have hpη : η^d≤η := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    rw [pow_succ]
    exact mul_le_of_le_one_left hη.le (pow_le_one₀ hη.le hη1)
  have hx : (A+L)*η^d≤t := by
    exact (mul_le_mul_of_nonneg_left (hpη.trans hηt) hAL.le).trans (by rw [mul_div_cancel₀]; exact hAL.ne')
  refine ⟨η,hη,?_⟩
  have hb : ∀ᶠ N : ℝ in atTop, L/A<η*N :=
    (tendsto_id.const_mul_atTop hη).eventually (eventually_gt_atTop _)
  filter_upwards [eventually_gt_atTop (0:ℝ),hb] with N hN hbig
  intro m hm hmn h
  have hm0 : 0<m := by linarith
  have e := HL m m hm le_rfl
  have hpoly : |f.eval m|≤(A+L)*m^d := by
    have ep := abs_add_le (f.eval m-A*m^d) (A*m^d)
    rw [sub_add_cancel,abs_of_pos (mul_pos hA (pow_pos hm0 _))] at ep
    have P : m^(d-1)≤m^d := pow_le_pow_right₀ hm (by omega)
    have Q := e.trans (mul_le_mul_of_nonneg_left P hL)
    nlinarith only [Q,ep]
  have step : (η*N)^d≤m^d := by
    apply le_of_mul_le_mul_left _ hAL
    rw [mul_pow]
    have H := mul_le_mul_of_nonneg_right hx (pow_nonneg hN.le d)
    nlinarith only [H,h,hpoly]
  have key : η*N≤m := le_of_pow_le_pow_left₀ hd.ne' hm0.le step
  refine ⟨key,?_⟩
  have Hm : L/A<m := hbig.trans_le key
  have HH : 0 < (A*m-L)*m^(d-1) := mul_pos
    (sub_pos.mpr ((div_lt_iff₀ hA).1 Hm |>.trans_eq (mul_comm m A))) (pow_pos hm0 _)
  have E : m^d=m^(d-1)*m := by
    have z : d=d-1+1 := by omega
    conv_lhs => rw [z,pow_succ]
  rw [E] at e
  linarith [(abs_le.mp e).1,show (A*m-L)*m^(d-1)=A*(m^(d-1)*m)-L*m^(d-1) by ring]

#print axioms eventual_cofactor_cutoff
#print axioms boundary_cofactor_band
#print axioms large_indices
end OSP.Erdos976

/-! ## PrimeWitness -/
namespace OSP.Erdos976
open Polynomial Filter

theorem prefix_gap_witness (g : ℤ[X]) (l u : ℝ)
    (h : primePrefix g l<primePrefix g u) :
    ∃ j : ℕ, l<(j:ℝ) ∧ (j:ℝ)≤u ∧ 0<g.eval (j:ℤ) ∧ (g.eval (j:ℤ)).natAbs.Prime := by
  classical
  let H (N : ℝ) := (Finset.range (Nat.floor N)).filter fun n =>
    0<g.eval ((n+1:ℕ):ℤ) ∧ (g.eval ((n+1:ℕ):ℤ)).natAbs.Prime
  change ((H l).card:ℝ)<((H u).card:ℝ) at h
  have b : (H l).card<(H u).card := by exact_mod_cast h
  obtain ⟨j,hj,hn⟩ := Finset.exists_mem_notMem_of_card_lt_card b
  have hh := Finset.mem_filter.mp hj
  have hi : Nat.floor l≤j := by
    by_contra! C
    exact hn (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr C,hh.2⟩)
  have hu : j<Nat.floor u := Finset.mem_range.mp hh.1
  refine ⟨j+1,(Nat.lt_floor_add_one l).trans_le (by exact_mod_cast Nat.succ_le_succ hi),?_,hh.2⟩
  have up : (0:ℝ)≤u := (Nat.pos_of_floor_pos (by omega)).le
  exact (show ((j+1:ℕ):ℝ)≤(Nat.floor u:ℝ) by exact_mod_cast (show j+1≤Nat.floor u by omega)).trans (Nat.floor_le up)

theorem eventual_large_prime_witness
    (BH : SingleBH) (f : ℤ[X]) (D : ℕ) (hD : FixedDivisor f D)
    (hD0 : 0<D) (hd : 0<f.natDegree) (hA : 0<f.leadingCoeff)
    (hi : Irreducible (f.map (Int.castRingHom ℚ))) (t : ℝ) (ht : 0<t)
    (htA : t<(f.leadingCoeff:ℝ)/(D:ℝ)) :
    ∀ᶠ N : ℝ in atTop, ∃ (n : ℤ) (p : ℕ), 1≤n ∧ (n:ℝ)≤N ∧
      p.Prime ∧ 0<f.eval n ∧ (p:ℤ)∣f.eval n ∧ t*N^f.natDegree≤(p:ℝ) := by
  let A : ℝ := f.leadingCoeff
  let d := f.natDegree
  let M := cofactorModulus D
  have hM : 0<M := by
    unfold M cofactorModulus
    exact Finset.prod_pos fun p hp => pow_pos (Nat.pos_of_mem_primeFactors hp) _
  have hMr : (0:ℝ)<M := Nat.cast_pos.mpr hM
  have hDr : (0:ℝ)<D := Nat.cast_pos.mpr hD0
  have hAr : 0<A := by dsimp [A]; exact_mod_cast hA
  let z : ℝ := t*D/A
  have hz : 0<z := by dsimp [z]; positivity
  have hz1 : z<1 := (div_lt_one hAr).mpr ((lt_div_iff₀ hDr).mp htA)
  let theta := z^((d:ℝ)⁻¹)
  have hθ : 0<theta := Real.rpow_pos_of_pos hz _
  have hθ1 : theta<1 := Real.rpow_lt_one hz.le hz1 (by positivity)
  have thpow : theta^d=z := by
    dsimp [theta]
    rw [← Real.rpow_mul_natCast hz.le,inv_mul_cancel₀ (by positivity),Real.rpow_one]
  let beta := (1+theta)/2
  have hβ : 0<beta := by dsimp [beta]; positivity
  have hβ1 : beta<1 := by dsimp [beta]; linarith
  have hθβ : theta<beta := by dsimp [beta]; linarith
  have hTh : A*theta^d=t*D := by rw [thpow]; dsimp [z]; field_simp [hAr.ne']
  obtain ⟨a,ha⟩ : Nonempty {a : Fin M // ∀ p∈D.primeFactors, localValuationTest f D p a.val} :=
    Nat.card_pos_iff.mp (fixedDivisor_productive_nonempty f D hD hD0) |>.1
  obtain ⟨g,hg,L,hL,_,hgBH⟩ := actual_productive_bh BH f d D D a.val hD0.ne'
    hD dvd_rfl hi rfl hd hA ha
  have hF : 0<changedFactor D.primeFactors := factor_positive _ fun _ hp=>Nat.prime_of_mem_primeFactors hp
  let af : ℝ := a.val
  have hb : 0<beta/(M:ℝ) := div_pos hβ hMr
  have hInv : 0<(1:ℝ)/M := div_pos one_pos hMr
  have H := affine_interval_scale (primePrefix g) _ (1/(M:ℝ)) (-af/M) (beta/(M:ℝ)) (-af/M)
    hInv hb hgBH
  have qPos : 0<((1/(M:ℝ)-beta/M)*(changedFactor D.primeFactors*L/d)) :=
    mul_pos (sub_pos.mpr (div_lt_div_of_pos_right hβ1 hMr)) (by positivity)
  have hE := H.eventually (lt_mem_nhds qPos)
  let q := f.map (Int.castRingHom ℝ)
  have eQ : q.natDegree=d := natDegree_map_eq_of_injective Int.cast_injective _
  have cQ : q.coeff d=A := by rw [← eQ,coeff_natDegree,leadingCoeff_map_of_injective Int.cast_injective]; rfl
  obtain ⟨K,_,hK⟩ := threshold_band d hd q A theta hAr hθ eQ.le cQ
  have hB1 : ∀ᶠ N : ℝ in atTop, 1<beta*N :=
    (tendsto_id.const_mul_atTop hβ).eventually (eventually_gt_atTop _)
  have hB2 : ∀ᶠ N : ℝ in atTop, K<(beta-theta)*N :=
    (tendsto_id.const_mul_atTop (sub_pos.mpr hθβ)).eventually (eventually_gt_atTop _)
  filter_upwards [eventually_gt_atTop (1:ℝ),hE,hB1,hB2] with N hN hEp hb1 hb2
  have hpref : primePrefix g (beta/M*N+-af/M) < primePrefix g (1/M*N+-af/M) :=
    sub_pos.mp (pos_of_mul_pos_right hEp (div_nonneg (Real.log_nonneg hN.le) (by linarith)))
  obtain ⟨j,hj0,hj1,hgv,hprime⟩ := prefix_gap_witness g _ _ hpref
  let n : ℤ := (a.val:ℤ)+(M:ℤ)*(j:ℤ)
  have en : (n:ℝ)=af+M*(j:ℝ) := by dsimp [n,af]; push_cast; rfl
  have hn1 : beta*N<(n:ℝ) := by
    have J := (div_lt_iff₀ hMr).mp (show (beta*N-af)/(M:ℝ)<j by convert hj0 using 1 <;> ring)
    rw [en]; linarith
  have hnN : (n:ℝ)≤N := by
    have J := (le_div_iff₀ hMr).mp (show (j:ℝ)≤(N-af)/(M:ℝ) by convert hj1 using 1 <;> ring)
    rw [en]; linarith
  have hnz : (1:ℝ)≤n := by linarith
  have hgEval := congrArg (fun f : ℤ[X] => f.eval (j:ℤ)) hg
  simp only [eval_mul,eval_add,eval_C,eval_X,eval_comp] at hgEval
  change (D:ℤ)*g.eval (j:ℤ)=f.eval n at hgEval
  have gn : ((g.eval (j:ℤ)).natAbs:ℤ)=g.eval (j:ℤ) := Int.natAbs_of_nonneg hgv.le
  have W := (hK n N hnz hnN).2 (by nlinarith only [hb2,hn1])
  rw [hTh] at W
  have qn : q.eval (n:ℝ)=((f.eval n:ℤ):ℝ) := by
    let z := Int.castRingHom ℝ
    change (f.map z).eval (z n)=z (f.eval n)
    rw [eval_map,eval₂_at_apply]
  rw [qn,← hgEval] at W
  push_cast at W
  rw [mul_right_comm] at W
  refine ⟨n,(g.eval (j:ℤ)).natAbs,by exact_mod_cast hnz,hnN,hprime,?_,?_,?_⟩
  · rw [←hgEval]
    exact mul_pos (by exact_mod_cast hD0) hgv
  · rw [gn,←hgEval]
    exact dvd_mul_left _ _
  · rw [show ((g.eval (j:ℤ)).natAbs:ℝ)=((g.eval (j:ℤ):ℤ):ℝ) by simpa only [Int.cast_natCast] using congrArg (fun x : ℤ => (x : ℝ)) gn]
    exact le_of_mul_le_mul_right (W.trans_eq (mul_comm _ _)) hDr

#print axioms eventual_large_prime_witness
end OSP.Erdos976

/-! ## ActualLargest -/
namespace OSP.Erdos976
open Polynomial Filter
open scoped Topology

noncomputable def occurringPrimes (f : ℤ[X]) (N : ℝ) : Finset ℕ :=
  (Finset.range (Nat.floor N)).biUnion fun j => (f.eval ((j+1:ℕ):ℤ)).natAbs.primeFactors

noncomputable def largestPrime (f : ℤ[X]) (N : ℝ) : ℕ :=
  (occurringPrimes f N).sup id

theorem eventually_no_prime_above (f : ℤ[X]) (D : ℕ) (hD : FixedDivisor f D)
    (hD0 : 0<D) (hd : 0<f.natDegree) (hA : 0<f.leadingCoeff)
    (t : ℝ) (ht : (f.leadingCoeff:ℝ)/(D:ℝ)<t) :
    ∀ᶠ N : ℝ in atTop, ∀ p∈occurringPrimes f N, (p:ℝ)<t*N^f.natDegree := by
  classical
  let d := f.natDegree
  let A : ℝ := f.leadingCoeff
  let q := f.map (Int.castRingHom ℝ)
  have hAr : 0<A := by dsimp [A]; exact_mod_cast hA
  have hDr : (0:ℝ)<D := Nat.cast_pos.mpr hD0
  have ht0 : 0<t := (div_pos hAr hDr).trans ht
  have eQ : q.natDegree=d := natDegree_map_eq_of_injective Int.cast_injective _
  have cQ : q.coeff d=A := by rw [←eQ,coeff_natDegree,leadingCoeff_map_of_injective Int.cast_injective]; rfl
  obtain ⟨η,hη,Hη⟩ := large_indices d hd q A t hAr ht0 eQ.le cQ
  have HL : ∀ᶠ N : ℝ in atTop, (D:ℝ)/t<N := eventually_gt_atTop _
  filter_upwards [eventually_gt_atTop (1:ℝ),HL,Hη,
    eventual_cofactor_cutoff d hd q A t hAr.le ht0 eQ.le cQ] with N hN hDN hηN hc p hp
  obtain ⟨j,hj,hp⟩ := Finset.mem_biUnion.mp hp
  let m : ℕ := j+1
  let z := f.eval (m:ℤ)
  change p∈z.natAbs.primeFactors at hp
  have pp := Nat.prime_of_mem_primeFactors hp
  have pd := Nat.dvd_of_mem_primeFactors hp
  have hmn : (m:ℝ)≤N :=
    (show (m:ℝ)≤(Nat.floor N:ℝ) by exact_mod_cast (Nat.succ_le_of_lt (Finset.mem_range.mp hj))).trans
      (Nat.floor_le (by linarith))
  have hm : (1:ℝ)≤m := by exact_mod_cast (Nat.succ_pos j)
  have eq : q.eval (m:ℝ)=((z:ℤ):ℝ) := by
    let h := Int.castRingHom ℝ
    change (f.map h).eval (h (m:ℤ))=h z
    rw [eval_map,eval₂_at_apply]
  have hz : z.natAbs≠0 := by
    intro h; simpa [h] using hp
  have hle : (p:ℝ)≤z.natAbs := by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hz) pd
  have habs : (z.natAbs:ℝ)=|q.eval (m:ℝ)| := by
    rw [eq,← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  by_contra! hpbig
  have hpD : (D:ℝ)<p := by
    have E := (div_lt_iff₀ ht0).mp hDN
    have P : N≤N^d := by
      simpa only [pow_one] using pow_le_pow_right₀ hN.le (show 1≤d by omega)
    exact (E.trans_le ((mul_comm N t).le.trans
      (mul_le_mul_of_nonneg_left P ht0.le))).trans_le hpbig
  have Q := (hηN m hm hmn (hpbig.trans (hle.trans_eq habs))).2
  rw [eq] at Q
  have zpos : 0<z := by exact_mod_cast Q
  have hzD : D∣z.natAbs :=
    Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr (hD.1 (m:ℤ)))
  have neq : ¬p∣D := fun E => (not_lt_of_ge (Nat.le_of_dvd hD0 E)) (by exact_mod_cast hpD)
  have dp : D*p∣z.natAbs := (pp.coprime_iff_not_dvd.mpr neq).symm.mul_dvd_of_dvd_of_dvd hzD pd
  have dp' : (D:ℝ)*p≤z.natAbs := by
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hz) dp
  rw [habs,abs_of_pos (eq.symm ▸ Q)] at dp'
  have bad := hc m D hm hmn (by nlinarith only [dp',mul_le_mul_of_nonneg_left hpbig hDr.le])
  exact (not_le_of_gt ((div_lt_iff₀ hDr).mp ht)) ((le_div_iff₀ ht0).mp bad |> (mul_comm (D:ℝ) t ▸ ·))

#print axioms eventually_no_prime_above

theorem mem_occurringPrimes (f : ℤ[X]) (N : ℝ) (n : ℤ) (p : ℕ)
    (hn : 1≤n) (hnN : (n:ℝ)≤N) (hp : p.Prime)
    (hf : f.eval n ≠ 0) (hpd : (p:ℤ)∣f.eval n) :
    p∈occurringPrimes f N := by
  classical
  let j := n.toNat-1
  have jn : ((j+1:ℕ):ℤ)=n := by dsimp [j]; omega
  have hj : j<Nat.floor N := by
    have E : (↑(j+1):ℝ)≤N := by exact_mod_cast (show (((j+1:ℕ):ℤ):ℝ)≤N by rwa [jn])
    have b := Nat.le_floor E
    omega
  apply Finset.mem_biUnion.mpr
  refine ⟨j,Finset.mem_range.mpr hj,?_⟩
  rw [jn]
  exact Nat.mem_primeFactors.mpr ⟨hp,Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hpd),by simpa using hf⟩

theorem largest_prime_limit (BH : SingleBH) (f : ℤ[X]) (D : ℕ)
    (hD : FixedDivisor f D) (hD0 : 0<D) (hd : 0<f.natDegree)
    (hA : 0<f.leadingCoeff) (hi : Irreducible (f.map (Int.castRingHom ℚ))) :
    Tendsto (fun N : ℝ => (largestPrime f N:ℝ)/N^f.natDegree) atTop
      (𝓝 ((f.leadingCoeff:ℝ)/(D:ℝ))) := by
  classical
  let A : ℝ := (f.leadingCoeff:ℝ)/(D:ℝ)
  have hA' : 0<A := by dsimp [A]; positivity
  apply tendsto_order.mpr
  constructor
  · intro b hb
    let t := (max b 0+A)/2
    have h1 : 0<t := by dsimp [t]; linarith [le_max_right b 0]
    have h2 : t<A := by dsimp [t]; linarith [max_lt hb hA']
    have h3 : b<t := by dsimp [t]; linarith [le_max_left b 0,max_lt hb hA']
    filter_upwards [eventually_gt_atTop (0:ℝ),
      eventual_large_prime_witness BH f D hD hD0 hd hA hi t h1 h2] with N hN h
    obtain ⟨n,p,hn,hnN,hp,hf,hpd,htp⟩ := h
    have H : p≤largestPrime f N := Finset.le_sup (f:=id)
      (mem_occurringPrimes f N n p hn hnN hp hf.ne' hpd)
    exact h3.trans_le ((le_div_iff₀ (pow_pos hN _)).mpr (htp.trans (by exact_mod_cast H)))
  · intro b hb
    filter_upwards [eventually_gt_atTop (0:ℝ),
      eventually_no_prime_above f D hD hD0 hd hA b hb] with N hN H
    apply (div_lt_iff₀ (pow_pos hN _)).mpr
    by_cases e : (occurringPrimes f N).Nonempty
    · obtain ⟨p,hp,ep⟩ := Finset.sup_mem_of_nonempty (f:=id) e
      simpa [largestPrime,←ep] using H p hp
    · simp [largestPrime,Finset.not_nonempty_iff_eq_empty.mp e,
        mul_pos (hA'.trans hb) (pow_pos hN f.natDegree)]

#print axioms largest_prime_limit
end OSP.Erdos976

/-! ## Occurrence -/
namespace OSP.Erdos976
open Polynomial Filter

noncomputable def largePrimes (f : ℤ[X]) (t N : ℝ) : Finset ℕ :=
  (occurringPrimes f N).filter fun p=>t*N^f.natDegree≤(p:ℝ)

theorem productive_of_exact (f : ℤ[X]) (c p : ℕ) (n : ℤ) (hc : 0<c)
    (hp : p.Prime) (hpc : c<p) (h : f.eval n=(c:ℤ)*(p:ℤ)) :
    ∀ l∈c.primeFactors, localValuationTest f c l n := by
  rw [int_cofactor_valuation_iff f c hc.ne' n,h]
  refine ⟨dvd_mul_right _ _,?_⟩
  intro l hl H
  obtain ⟨v,hv⟩ := H
  have ht : (p:ℤ)=(l:ℤ)*v := by
    apply mul_left_cancel₀ (show (c:ℤ)≠0 by exact_mod_cast hc.ne')
    calc
      (c:ℤ)*(p:ℤ)=(c:ℤ)*(l:ℤ)*v := hv
      _=(c:ℤ)*((l:ℤ)*v) := mul_assoc _ _ _
  have hlp : l∣p := Int.natCast_dvd_natCast.mp ⟨v,ht⟩
  rcases (Nat.dvd_prime hp).mp hlp with h1|h2
  · exact (Nat.prime_of_mem_primeFactors hl).ne_one h1
  · have le := Nat.le_of_dvd hc (Nat.dvd_of_mem_primeFactors hl)
    omega

theorem eventual_exact_occurrences (f : ℤ[X]) (D : ℕ) (hD : FixedDivisor f D) (hD0 : 0<D)
    (hd : 0<f.natDegree) (hA : 0<f.leadingCoeff) (t : ℝ) (ht : 0<t) :
    ∃ η>0, ∀ᶠ N : ℝ in atTop, ∀ p∈largePrimes f t N, ∃ (n : ℤ) (c : ℕ),
      1≤n ∧ η*N≤(n:ℝ) ∧ (n:ℝ)≤N ∧ 0<c ∧ D∣c ∧ (c:ℝ)≤(f.leadingCoeff:ℝ)/t ∧
      c<p ∧ p.Prime ∧ f.eval n=(c:ℤ)*(p:ℤ) ∧
      ∀ l∈c.primeFactors, localValuationTest f c l n := by
  classical
  let q := f.map (Int.castRingHom ℝ)
  let d := f.natDegree
  let A : ℝ := f.leadingCoeff
  have hAr : 0<A := by dsimp [A]; exact_mod_cast hA
  have eQ : q.natDegree=d := natDegree_map_eq_of_injective Int.cast_injective _
  have cQ : q.coeff d=A := by rw [←eQ,coeff_natDegree,leadingCoeff_map_of_injective Int.cast_injective]; rfl
  obtain ⟨η,hη,Hη⟩ := large_indices d hd q A t hAr ht eQ.le cQ
  refine ⟨η,hη,?_⟩
  have hbig : ∀ᶠ N : ℝ in atTop, max (A/t) D / t < N := eventually_gt_atTop _
  filter_upwards [eventually_gt_atTop (1:ℝ),hbig,Hη,
    eventual_cofactor_cutoff d hd q A t hAr.le ht eQ.le cQ] with N hN hDN hηN hc p hp
  obtain ⟨hm,hpt⟩ := Finset.mem_filter.mp hp
  obtain ⟨j,hj,hp'⟩ := Finset.mem_biUnion.mp hm
  let m : ℕ := j+1
  let z := f.eval (m:ℤ)
  change p∈z.natAbs.primeFactors at hp'
  have pp := Nat.prime_of_mem_primeFactors hp'
  have pd := Nat.dvd_of_mem_primeFactors hp'
  have hmn : (m:ℝ)≤N :=
    (show (m:ℝ)≤(Nat.floor N:ℝ) by exact_mod_cast (Nat.succ_le_of_lt (Finset.mem_range.mp hj))).trans
      (Nat.floor_le (by linarith))
  have hm1 : (1:ℝ)≤m := by exact_mod_cast (Nat.succ_pos j)
  have eq : q.eval (m:ℝ)=((z:ℤ):ℝ) := by
    let h := Int.castRingHom ℝ
    change (f.map h).eval (h (m:ℤ))=h z
    rw [eval_map,eval₂_at_apply]
  have hz : z.natAbs≠0 := (Nat.mem_primeFactors.mp hp').2.2
  have hle : (p:ℝ)≤z.natAbs := by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hz) pd
  have habs : (z.natAbs:ℝ)=|q.eval (m:ℝ)| := by
    rw [eq,← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  have es := hηN m hm1 hmn (hpt.trans (hle.trans_eq habs))
  have zp : 0<z := by exact_mod_cast (eq ▸ es.2)
  obtain ⟨c,hc0⟩ := pd
  have c0 : 0<c := by
    by_contra! no
    exact hz (by simp [hc0,show c=0 by omega])
  have E : z=(c:ℤ)*(p:ℤ) := by
    have J := Int.natAbs_of_nonneg zp.le
    rw [hc0,Nat.cast_mul,mul_comm] at J
    exact J.symm
  have cpR : (c:ℝ)*(p:ℝ)=q.eval (m:ℝ) := by rw [eq,E,Int.cast_mul,Int.cast_natCast,Int.cast_natCast]
  have cs : (c:ℝ)≤A/t := hc m c hm1 hmn (by linarith [mul_le_mul_of_nonneg_left hpt (Nat.cast_nonneg c)])
  have Mlt : max (A/t) (D:ℝ)<p := by
    have P : N≤N^d := by
      simpa only [pow_one] using pow_le_pow_right₀ hN.le (show 1≤d by omega)
    exact (((div_lt_iff₀ ht).mp hDN).trans_eq (mul_comm _ _)).trans_le
      ((mul_le_mul_of_nonneg_left P ht.le).trans hpt)
  have cpl : c<p := by exact_mod_cast cs.trans_lt ((le_max_left _ _).trans_lt Mlt)
  have dpl : D<p := by exact_mod_cast (le_max_right _ _).trans_lt Mlt
  have pdn : ¬p∣D := fun E=> (not_le_of_gt dpl) (Nat.le_of_dvd hD0 E)
  have dcp : D∣p*c := by
    rw [←hc0]
    exact Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr (hD.1 (m:ℤ)))
  have cD : D∣c := ((pp.coprime_iff_not_dvd.mpr pdn).symm).dvd_of_dvd_mul_left dcp
  exact ⟨m,c,by exact_mod_cast hm1,by push_cast; exact es.1,by push_cast; exact hmn,
    c0,cD,cs,cpl,pp,E,productive_of_exact f c p m c0 pp cpl E⟩

#print axioms productive_of_exact
#print axioms eventual_exact_occurrences
end OSP.Erdos976

/-! ## ResidueWitness -/
namespace OSP.Erdos976
open Polynomial Filter

theorem residue_quotient_witness (f : ℤ[X]) (n : ℤ) (c p : ℕ)
    (hc : 0<c) (hn : 0≤n) (hp : p.Prime) (hpc : c<p)
    (he : f.eval n=(c:ℤ)*(p:ℤ)) :
    ∃ (a : Fin (cofactorModulus c)) (j : ℕ) (g : ℤ[X]),
      n=(a.val:ℤ)+(cofactorModulus c:ℤ)*(j:ℤ) ∧
      (∀ l∈c.primeFactors, localValuationTest f c l a.val) ∧
      C (c:ℤ)*g=f.comp (C (a.val:ℤ)+C (cofactorModulus c:ℤ)*X) ∧
      g.eval (j:ℤ)=(p:ℤ) := by
  let M := cofactorModulus c
  have hM : 0<M := by
    unfold M cofactorModulus
    exact Finset.prod_pos fun l hl=>pow_pos (Nat.pos_of_mem_primeFactors hl) _
  letI : NeZero M := ⟨hM.ne'⟩
  let a : Fin M := ⟨(n:ZMod M).val,ZMod.val_lt _⟩
  let j := n.toNat/M
  have Hn : (n.toNat:ℤ)=n := Int.toNat_of_nonneg hn
  have ha : a.val=n.toNat%M := by
    dsimp [a]
    conv_lhs => rw [←Hn,Int.cast_natCast,ZMod.val_natCast]
  have e : n=(a.val:ℤ)+(M:ℤ)*(j:ℤ) := by
    rw [ha,←Hn]
    dsimp [j]; exact_mod_cast (Nat.mod_add_div n.toNat M).symm
  have E : (n:ZMod M)=((a.val:ℤ):ZMod M) := by
    rw [Int.cast_natCast]; exact (ZMod.natCast_zmod_val _).symm
  have hpa (l : ℕ) (hl : l∈c.primeFactors) : localValuationTest f c l a.val := by
    have d : l^(c.factorization l+1)∣M := Finset.dvd_prod_of_mem _ hl
    exact (valuation_test_periodic f c l _ _ (low_cast_eq d _ _ E)).mp
      (productive_of_exact f c p n hc hp hpc he l hl)
  have cm : (c:ℤ)∣(M:ℤ) := by exact_mod_cast modulus_contains_cofactor c hc.ne'
  obtain ⟨g,hg⟩ := exists_affine_cofactor f a.val M c cm ((int_cofactor_valuation_iff f c hc.ne' _).mp hpa).1
  refine ⟨a,j,g,e,hpa,hg,?_⟩
  have L := congrArg (fun f : ℤ[X]=>f.eval (j:ℤ)) hg
  simp only [eval_mul,eval_C,eval_comp,eval_add,eval_X] at L
  rw [←e,he] at L
  exact mul_left_cancel₀ (show (c:ℤ)≠0 by exact_mod_cast hc.ne') L

#print axioms residue_quotient_witness
end OSP.Erdos976

/-! ## PrimeWindow -/
namespace OSP.Erdos976
open Polynomial Filter

noncomputable def primeSet (g : ℤ[X]) (N : ℝ) : Finset ℕ :=
  (Finset.range (Nat.floor N)).filter fun n =>
    0<g.eval ((n+1:ℕ):ℤ) ∧ (g.eval ((n+1:ℕ):ℤ)).natAbs.Prime

noncomputable def primeWindow (g : ℤ[X]) (l u : ℝ) : Finset ℕ :=
  (primeSet g u) \ (primeSet g l)

theorem primeSet_mono (g : ℤ[X]) : Monotone (primeSet g) := by
  intro a b h j hj
  have J := Finset.mem_filter.mp hj
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
    ((Finset.mem_range.mp J.1).trans_le (Nat.floor_mono h)),J.2⟩

theorem primeWindow_card (g : ℤ[X]) (l u : ℝ) (hl : l≤u) :
    ((primeWindow g l u).card:ℝ)=primePrefix g u-primePrefix g l := by
  have h := primeSet_mono g hl
  unfold primeWindow primePrefix
  change (((primeSet g u) \ (primeSet g l)).card:ℝ) =
    ((primeSet g u).card:ℝ)-((primeSet g l).card:ℝ)
  rw [Finset.card_sdiff_of_subset h,Nat.cast_sub (Finset.card_le_card h)]

theorem mem_primeSet (g : ℤ[X]) (N : ℝ) (j : ℕ) :
    j∈primeSet g N ↔ ((j+1:ℕ):ℝ)≤N ∧
      0<g.eval ((j+1:ℕ):ℤ) ∧ (g.eval ((j+1:ℕ):ℤ)).natAbs.Prime := by
  unfold primeSet
  rw [Finset.mem_filter,Finset.mem_range]
  constructor
  · rintro ⟨h,hp⟩
    have z : 0<N := Nat.pos_of_floor_pos (by omega)
    exact ⟨(show ((j+1:ℕ):ℝ)≤(Nat.floor N:ℝ) by exact_mod_cast Nat.succ_le_of_lt h).trans
      (Nat.floor_le z.le),hp⟩
  · rintro ⟨h,hp⟩
    have z := Nat.le_floor h
    exact ⟨by omega,hp⟩

theorem mem_primeWindow (g : ℤ[X]) (l u : ℝ) (j : ℕ) :
    j∈primeWindow g l u ↔ l<((j+1:ℕ):ℝ) ∧ ((j+1:ℕ):ℝ)≤u ∧
      0<g.eval ((j+1:ℕ):ℤ) ∧ (g.eval ((j+1:ℕ):ℤ)).natAbs.Prime := by
  rw [primeWindow,Finset.mem_sdiff,mem_primeSet,mem_primeSet]
  constructor
  · rintro ⟨⟨hu,hg,hp⟩,h⟩
    exact ⟨lt_of_not_ge fun e=>h ⟨e,hg,hp⟩,hu,hg,hp⟩
  · rintro ⟨hl,hu,hg,hp⟩
    exact ⟨⟨hu,hg,hp⟩,fun h=>(not_le_of_gt hl) h.1⟩

noncomputable def cofactorIndex (f : ℝ[X]) (g : ℤ[X]) (c d : ℕ)
    (a M t N : ℝ) : Finset ℕ :=
  (primeSet g ((N-a)/M)).filter fun j =>
    (c:ℝ)*t*N^d≤f.eval (a+M*((j+1:ℕ):ℝ))

theorem cofactor_window_sandwich
    (f : ℝ[X]) (g : ℤ[X]) (c d : ℕ) (A a M t theta : ℝ)
    (hd : 0<d) (hA : 0<A) (ha : 0≤a) (hM : 1≤M) (ht : 0<theta)
    (hc : A*theta^d=(c:ℝ)*t) (hf : f.natDegree≤d) (hfc : f.coeff d=A) :
    ∃ K≥(0:ℝ), ∀ N : ℝ,
      primeWindow g ((theta*N+K-a)/M) ((N-a)/M) ⊆ cofactorIndex f g c d a M t N ∧
      cofactorIndex f g c d a M t N ⊆ primeWindow g ((theta*N-K-1-a)/M) ((N-a)/M) := by
  obtain ⟨K,hK,H⟩ := threshold_band d hd f A theta hA ht hf hfc
  have hMp : 0<M := by linarith
  have h1 (j : ℕ) : (1:ℝ)≤((j+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos j
  refine ⟨K,hK,fun N=>⟨?_,?_⟩⟩
  · intro j hj
    obtain ⟨L,U,hg,hp⟩ := (mem_primeWindow g _ _ j).mp hj
    have u := (le_div_iff₀ hMp).mp U
    have l := (div_lt_iff₀ hMp).mp L
    have jj := h1 j
    have jjM := mul_le_mul_of_nonneg_left jj hMp.le
    have one : 1≤a+M*((j+1:ℕ):ℝ) := by linarith
    have W := (H _ _ one (by linarith [mul_comm M ((j+1:ℕ):ℝ)])).2
      (by linarith [mul_comm M ((j+1:ℕ):ℝ)])
    rw [hc] at W
    exact Finset.mem_filter.mpr ⟨(mem_primeSet g _ j).mpr ⟨U,hg,hp⟩,W⟩
  · intro j hj
    obtain ⟨h,W⟩ := Finset.mem_filter.mp hj
    obtain ⟨U,hg,hp⟩ := (mem_primeSet g _ j).mp h
    have u := (le_div_iff₀ hMp).mp U
    have jj := h1 j
    have jjM := mul_le_mul_of_nonneg_left jj hMp.le
    have one : 1≤a+M*((j+1:ℕ):ℝ) := by linarith
    have l := (H _ _ one (by linarith [mul_comm M ((j+1:ℕ):ℝ)])).1 (by rw [hc]; exact W)
    exact (mem_primeWindow g _ _ j).mpr ⟨(div_lt_iff₀ hMp).mpr
      (by linarith [mul_comm M ((j+1:ℕ):ℝ)]),U,hg,hp⟩

#print axioms primeWindow_card
#print axioms cofactor_window_sandwich
end OSP.Erdos976

/-! ## EventualMonotone -/
namespace OSP.Erdos976
open Polynomial

theorem positive_leading_eventually_strictMono (p : ℝ[X]) (hd : 2≤p.natDegree)
    (hA : 0<p.leadingCoeff) :
    ∃ X≥(1:ℝ), StrictMonoOn (fun x=>p.eval x) (Set.Ici X) := by
  let d := p.natDegree
  let A := p.leadingCoeff
  let L := ∑ k∈Finset.range d, |p.coeff k| * (k:ℝ)
  have hL : 0≤L := Finset.sum_nonneg fun _ _=>by positivity
  refine ⟨max 1 (L/A+1),le_max_left _ _,?_⟩
  intro x hx y hy hxy
  have hx1 : 1≤x := (le_max_left _ _).trans hx
  have hy1 : 1≤y := hx1.trans hxy.le
  have hx0 : 0≤x := by linarith
  have hy0 : 0≤y := by linarith
  have py : L/A<y := by
    have T : L/A+1≤y := (le_max_right _ _).trans hy
    linarith
  have hpow : (y-x)*y^(d-1)≤y^d-x^d := by
    have ed : d=(d-1)+1 := by omega
    conv_rhs => rw [ed,pow_succ,pow_succ]
    have P := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx0 hxy.le (d-1)) hx0
    nlinarith only [P]
  have tail' : |∑ k∈Finset.range d, p.coeff k*(y^k-x^k)|≤L*((y-x)*y^(d-2)) := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    dsimp [L]
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro k hk
    rw [abs_mul]
    have kt : k<d := Finset.mem_range.mp hk
    have W : |y^k-x^k| ≤ (k:ℝ)*((y-x)*y^(d-2)) := by
      have H : |y^k-x^k| ≤ |y-x| * (k:ℝ)*max |y| |x|^(k-1) := abs_pow_sub_pow_le y x k
      rw [abs_of_nonneg (sub_nonneg.mpr hxy.le), abs_of_nonneg hy0, abs_of_nonneg hx0,
        max_eq_left hxy.le] at H
      have W := pow_le_pow_right₀ hy1 (show k-1≤d-2 by omega)
      calc
        _ ≤ (y-x)*(k:ℝ)*y^(k-1) := H
        _ ≤ (y-x)*(k:ℝ)*y^(d-2) := mul_le_mul_of_nonneg_left W (by positivity)
        _ = _ := by ring
    calc
      _ ≤ |p.coeff k| * ((k:ℝ)*((y-x)*y^(d-2))) := mul_le_mul_of_nonneg_left W (abs_nonneg _)
      _ = _ := by ring
  have evalDiff : p.eval y-p.eval x=
      (∑ k∈Finset.range d, p.coeff k*(y^k-x^k)) + A*(y^d-x^d) := by
    rw [eval_eq_sum_range,eval_eq_sum_range]
    change (∑ k∈Finset.range (d+1), p.coeff k*y^k)-(∑ k∈Finset.range (d+1), p.coeff k*x^k)=_
    rw [Finset.sum_range_succ,Finset.sum_range_succ]
    simp only [mul_sub,Finset.sum_sub_distrib]
    rw [coeff_natDegree]
    dsimp [A]
    ring
  have yp : (y-x)*y^(d-2)>0 := mul_pos (sub_pos.mpr hxy) (pow_pos (by linarith) _)
  have pp : L<A*y := by simpa [mul_comm] using (div_lt_iff₀ hA).mp py
  have eq : y^(d-1)=y^(d-2)*y := by
    have E : d-1=d-2+1 := by omega
    conv_lhs => rw [E,pow_succ]
  have E : L*((y-x)*y^(d-2))<A*((y-x)*y^(d-1)) := by
    rw [eq]; nlinarith only [mul_lt_mul_of_pos_right pp yp]
  have H := mul_le_mul_of_nonneg_left hpow hA.le
  have tailNeg := (abs_le.mp tail').1
  change p.eval x<p.eval y
  linarith only [E,H,tailNeg,evalDiff]

#print axioms positive_leading_eventually_strictMono
end OSP.Erdos976

/-! ## CofactorInjective -/
namespace OSP.Erdos976
open Polynomial Filter

noncomputable def cofactorPrimes (f : ℝ[X]) (g : ℤ[X]) (c d : ℕ)
    (a M t N : ℝ) : Finset ℕ :=
  (cofactorIndex f g c d a M t N).image fun j => (g.eval ((j+1:ℕ):ℤ)).natAbs

theorem eventual_cofactor_image_card
    (f : ℝ[X]) (g : ℤ[X]) (c : ℕ) (a M t : ℝ)
    (hd : 2≤f.natDegree) (hA : 0<f.leadingCoeff) (hc : 0<c)
    (ha : 0≤a) (hM : 1≤M) (ht : 0<t)
    (hEval : ∀ j : ℕ, f.eval (a+M*((j+1:ℕ):ℝ))=(c:ℝ)*((g.eval ((j+1:ℕ):ℤ):ℤ):ℝ)) :
    ∀ᶠ N : ℝ in atTop,
      (cofactorPrimes f g c f.natDegree a M t N).card =
      (cofactorIndex f g c f.natDegree a M t N).card := by
  classical
  let d := f.natDegree
  have hd0 : 0<d := by omega
  have hfc : f.coeff d=f.leadingCoeff := coeff_natDegree
  obtain ⟨X,hX,mono⟩ := positive_leading_eventually_strictMono f hd hA
  have ht0 : 0<(c:ℝ)*t := mul_pos (Nat.cast_pos.mpr hc) ht
  obtain ⟨η,hη,Hη⟩ := large_indices d hd0 f f.leadingCoeff ((c:ℝ)*t) hA ht0 le_rfl hfc
  have big : ∀ᶠ N : ℝ in atTop, X<η*N :=
    (tendsto_id.const_mul_atTop hη).eventually (eventually_gt_atTop _)
  filter_upwards [Hη,big] with N H b
  unfold cofactorPrimes
  apply Finset.card_image_of_injOn
  intro i hi j hj hij
  have hMp : 0<M := by linarith
  have ind (k : ℕ) (hk : k∈cofactorIndex f g c d a M t N) :
      a+M*((k+1:ℕ):ℝ)∈Set.Ici X ∧ 0<g.eval ((k+1:ℕ):ℤ) := by
    obtain ⟨h,W⟩ := Finset.mem_filter.mp hk
    obtain ⟨U,hg,hp⟩ := (mem_primeSet g _ k).mp h
    have u := (le_div_iff₀ hMp).mp U
    have kk : (1:ℝ)≤((k+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos k
    have kkM := mul_le_mul_of_nonneg_left kk hMp.le
    have one : 1≤a+M*((k+1:ℕ):ℝ) := by linarith
    have leN : a+M*((k+1:ℕ):ℝ)≤N := by linarith [mul_comm M ((k+1:ℕ):ℝ)]
    have AA := H _ one leN (W.trans (le_abs_self _))
    exact ⟨b.le.trans AA.1,hg⟩
  obtain ⟨i1,ig⟩ := ind i hi
  obtain ⟨j1,jg⟩ := ind j hj
  have ig' := Int.natAbs_of_nonneg ig.le
  have jg' := Int.natAbs_of_nonneg jg.le
  have hz : g.eval ((i+1:ℕ):ℤ)=g.eval ((j+1:ℕ):ℤ) := by rw [←ig',←jg']; exact_mod_cast hij
  have E : f.eval (a+M*((i+1:ℕ):ℝ))=f.eval (a+M*((j+1:ℕ):ℝ)) := by rw [hEval,hEval,hz]
  have zz := mono.injOn i1 j1 E
  have hC : ((i+1:ℕ):ℝ)=((j+1:ℕ):ℝ) := mul_left_cancel₀ hMp.ne' (add_left_cancel zz)
  have he : i+1=j+1 := by exact_mod_cast hC
  omega

#print axioms eventual_cofactor_image_card
end OSP.Erdos976

/-! ## UnionCount -/
open scoped BigOperators
namespace OSP.Erdos976
variable {I P : Type*} [DecidableEq I] [DecidableEq P]

/-- A finite cofactor union loses at most the total number of ordered pair overlaps. -/
theorem cofactor_union_bounds (C : Finset I) (f : I → Finset P) :
    (C.biUnion f).card ≤ ∑ i ∈ C, (f i).card ∧
      (∑ i ∈ C, (f i).card) ≤ (C.biUnion f).card +
        ∑ i ∈ C, ∑ j ∈ C.erase i, ((f i)∩(f j)).card := by
  classical
  induction C using Finset.induction with
  | empty => simp
  | @insert i S hi ih =>
    have hu : ((insert i S).biUnion f) = f i ∪ S.biUnion f := Finset.biUnion_insert
    have hle : ((f i) ∩ S.biUnion f).card ≤ ∑ j ∈ S, ((f i) ∩ (f j)).card := by
      have hh : (f i) ∩ S.biUnion f = S.biUnion (fun j => f i ∩ f j) := by
        ext x
        simp only [Finset.mem_inter,Finset.mem_biUnion]
        constructor
        · rintro ⟨h1,j,hj,h2⟩
          exact ⟨j,hj,h1,h2⟩
        · rintro ⟨j,hj,h1,h2⟩
          exact ⟨h1,j,hj,h2⟩
      rw [hh]
      exact Finset.card_biUnion_le
    constructor
    · rw [hu, Finset.sum_insert hi]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left ih.1 _)
    · rw [hu,Finset.sum_insert hi,Finset.sum_insert hi,Finset.erase_insert hi]
      have h2 : ∑ a ∈ S, ∑ j ∈ S.erase a, ((f a)∩(f j)).card ≤
          ∑ a ∈ S, ∑ j ∈ (insert i S).erase a, ((f a)∩(f j)).card := by
        apply Finset.sum_le_sum
        intro a _
        apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => Nat.zero_le _)
        intro j hj
        have J := Finset.mem_erase.mp hj
        exact Finset.mem_erase.mpr ⟨J.1,Finset.mem_insert_of_mem J.2⟩
      have h3 := Finset.card_union_add_card_inter (f i) (S.biUnion f)
      omega

#print axioms cofactor_union_bounds
end OSP.Erdos976

/-! ## ActualUnion -/
namespace OSP.Erdos976
open Polynomial Filter

noncomputable def actualCofactorPrimes (f : ℤ[X]) (t N : ℝ) (c : ℕ) : Finset ℕ := by
  classical
  exact (largePrimes f t N).filter fun p =>
    ∃ n : ℤ, 1≤n ∧ (n:ℝ)≤N ∧ f.eval n=(c:ℤ)*(p:ℤ)

noncomputable def cofactorCandidates (f : ℤ[X]) (D : ℕ) (t : ℝ) : Finset ℕ :=
  (Finset.range (Nat.floor ((f.leadingCoeff:ℝ)/t)+1)).filter fun c => 0<c ∧ D∣c

theorem actual_cofactor_union_eq (f : ℤ[X]) (D : ℕ) (hD : FixedDivisor f D) (hD0 : 0<D)
    (hd : 0<f.natDegree) (hA : 0<f.leadingCoeff) (t : ℝ) (ht : 0<t) :
    ∀ᶠ N : ℝ in atTop,
      (cofactorCandidates f D t).biUnion (actualCofactorPrimes f t N)=largePrimes f t N := by
  classical
  obtain ⟨η,_,H⟩ := eventual_exact_occurrences f D hD hD0 hd hA t ht
  filter_upwards [H] with N h
  ext p
  simp only [Finset.mem_biUnion]
  constructor
  · rintro ⟨c,_,hp⟩
    exact (Finset.mem_filter.mp hp).1
  · intro hp
    obtain ⟨n,c,hn,_,hnN,hc,hDc,htc,_,_,hf,_⟩ := h p hp
    have F := Nat.le_floor htc
    exact ⟨c,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le F),hc,hDc⟩,
      Finset.mem_filter.mpr ⟨hp,n,hn,hnN,hf⟩⟩

theorem witness_image_card (f : ℤ[X]) (c : ℕ) (hc : 0<c)
    (S : Finset ℕ) (P : ℤ→Prop)
    (h : ∀ p∈S, ∃ n : ℤ, P n ∧ f.eval n=(c:ℤ)*(p:ℤ)) :
    ∃ T : Finset ℤ, T.card=S.card ∧
      ∀ n∈T, P n ∧ ∃ p∈S, f.eval n=(c:ℤ)*(p:ℤ) := by
  classical
  let v (p : S) : ℤ := Classical.choose (h p p.prop)
  have hv (p : S) : P (v p) ∧ f.eval (v p)=(c:ℤ)*(p.val:ℤ) :=
    Classical.choose_spec (h p p.prop)
  let T := S.attach.image v
  have iv : Function.Injective v := by
    intro i j e
    have e := (hv i).2.symm.trans ((congrArg f.eval e).trans (hv j).2)
    have V := mul_left_cancel₀ (show (c:ℤ)≠0 by exact_mod_cast hc.ne') e
    apply Subtype.ext
    exact_mod_cast V
  refine ⟨T,by rw [Finset.card_image_of_injective _ iv,Finset.card_attach],?_⟩
  intro n hn
  obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hn
  exact ⟨(hv p).1,p.val,p.prop,(hv p).2⟩

theorem boundary_actual_negligible (f : ℤ[X]) (c : ℕ) (hc : 0<c)
    (hd : 0<f.natDegree) (hA : 0<f.leadingCoeff) (t : ℝ) (ht : 0<t)
    (hcut : (c:ℝ)=(f.leadingCoeff:ℝ)/t) :
    Tendsto (fun N=>Real.log N/N*((actualCofactorPrimes f t N c).card:ℝ)) atTop (nhds 0) := by
  classical
  let q := f.map (Int.castRingHom ℝ)
  let d := f.natDegree
  let A : ℝ := f.leadingCoeff
  have hAr : 0<A := by dsimp [A]; exact_mod_cast hA
  have eQ : q.natDegree=d := natDegree_map_eq_of_injective Int.cast_injective _
  have cQ : q.coeff d=A := by rw [←eQ,coeff_natDegree,leadingCoeff_map_of_injective Int.cast_injective]; rfl
  obtain ⟨K,hK,HK⟩ := boundary_cofactor_band d hd q A t hAr ht eQ.le cQ
  apply prime_scale_negligible (1+K) 0 1 (by linarith) le_rfl zero_lt_one
  apply Eventually.of_forall
  intro N
  let S := actualCofactorPrimes f t N c
  have h (p : ℕ) (hp : p∈S) : ∃ n : ℤ, (N-K≤(n:ℝ) ∧ (n:ℝ)≤N) ∧
      f.eval n=(c:ℤ)*(p:ℤ) := by
    obtain ⟨hh,n,h1,hN,hf⟩ := Finset.mem_filter.mp hp
    have htp := (Finset.mem_filter.mp hh).2
    change t*N^d≤(p:ℝ) at htp
    have hn1 : (1:ℝ)≤n := by exact_mod_cast h1
    have E : q.eval (n:ℝ)=((f.eval n:ℤ):ℝ) := by
      let z := Int.castRingHom ℝ
      change (f.map z).eval (z n)=z (f.eval n)
      rw [eval_map,eval₂_at_apply]
    rw [hf,Int.cast_mul,Int.cast_natCast,Int.cast_natCast] at E
    have Z : (c:ℝ)*t*N^d≤q.eval (n:ℝ) := by
      rw [E,mul_assoc]
      exact mul_le_mul_of_nonneg_left htp (Nat.cast_nonneg _)
    exact ⟨n,⟨HK n N c hcut hn1 hN Z,hN⟩,hf⟩
  obtain ⟨I,hI,HI⟩ := witness_image_card f c hc S _ h
  have R := packing_on_line I (N-K) N 1 zero_lt_one (by linarith)
    (fun i hi=>(HI i hi).1) (fun i _ j _ hij=>by
      exact_mod_cast (show (1:ℤ)≤j-i by omega))
  rw [hI] at R
  exact ⟨Nat.cast_nonneg _,by simpa [S] using R⟩

#print axioms actual_cofactor_union_eq
#print axioms witness_image_card
#print axioms boundary_actual_negligible
end OSP.Erdos976

/-! ## ActualResidues -/
namespace OSP.Erdos976
open Polynomial Filter

abbrev ProductiveClass (f : ℤ[X]) (c : ℕ) :=
  {a : Fin (cofactorModulus c) // ∀ l∈c.primeFactors, localValuationTest f c l a.val}

noncomputable instance (f : ℤ[X]) (c : ℕ) : Fintype (ProductiveClass f c) := Fintype.ofFinite _

theorem cofactorModulus_pos (c : ℕ) : 0<cofactorModulus c := by
  unfold cofactorModulus
  exact Finset.prod_pos fun l hl=>pow_pos (Nat.pos_of_mem_primeFactors hl) _

theorem affine_eval_eq (f g : ℤ[X]) (a M j : ℤ) (c : ℕ)
    (H : C (c:ℤ)*g=f.comp (C a+C M*X)) :
    (c:ℤ)*g.eval j=f.eval (a+M*j) := by
  have e := congrArg (fun f : ℤ[X]=>f.eval j) H
  simpa only [eval_mul,eval_C,eval_comp,eval_add,eval_X] using e

theorem int_eval_map_real (f : ℤ[X]) (n : ℤ) :
    (f.map (Int.castRingHom ℝ)).eval (n:ℝ)=((f.eval n:ℤ):ℝ) := by
  let h := Int.castRingHom ℝ
  change (f.map h).eval (h n)=h (f.eval n)
  rw [eval_map,eval₂_at_apply]

theorem eventually_actual_residue_union (f : ℤ[X]) (c : ℕ) (hc : 0<c)
    (hd : 0<f.natDegree) (hA : 0<f.leadingCoeff) (t : ℝ) (ht : 0<t)
    (g : ProductiveClass f c→ℤ[X])
    (hg : ∀ a, C (c:ℤ)*g a=f.comp (C (a.val.val:ℤ)+C (cofactorModulus c:ℤ)*X)) :
    ∀ᶠ N : ℝ in atTop,
      (Finset.univ : Finset (ProductiveClass f c)).biUnion (fun a=>
        cofactorPrimes (f.map (Int.castRingHom ℝ)) (g a) c f.natDegree
          a.val.val (cofactorModulus c) t N)=actualCofactorPrimes f t N c := by
  classical
  let q := f.map (Int.castRingHom ℝ)
  let d := f.natDegree
  let A : ℝ := f.leadingCoeff
  let M := cofactorModulus c
  have hM : 0<M := cofactorModulus_pos c
  have hMr : (0:ℝ)<M := by exact_mod_cast hM
  have hAr : 0<A := by dsimp [A]; exact_mod_cast hA
  have ht' : 0<(c:ℝ)*t := mul_pos (Nat.cast_pos.mpr hc) ht
  have eQ : q.natDegree=d := natDegree_map_eq_of_injective Int.cast_injective _
  have cQ : q.coeff d=A := by rw [←eQ,coeff_natDegree,leadingCoeff_map_of_injective Int.cast_injective]; rfl
  obtain ⟨η,hη,Hη⟩ := large_indices d hd q A ((c:ℝ)*t) hAr ht' eQ.le cQ
  have HB : ∀ᶠ N : ℝ in atTop, (M:ℝ)<η*N :=
    (tendsto_id.const_mul_atTop hη).eventually (eventually_gt_atTop _)
  have HB' : ∀ᶠ N : ℝ in atTop, (c:ℝ)/t<N := eventually_gt_atTop _
  filter_upwards [eventually_gt_atTop (1:ℝ),Hη,HB,HB'] with N hN H hbig hb
  ext p
  constructor
  · intro hp
    obtain ⟨a,_,Hj⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp Hj
    obtain ⟨hu,htp⟩ := Finset.mem_filter.mp hj
    obtain ⟨ju,pg,pr⟩ := (mem_primeSet (g a) _ j).mp hu
    let n : ℤ := (a.val.val:ℤ)+(M:ℤ)*((j+1:ℕ):ℤ)
    have en : (n:ℝ)=(a.val.val:ℝ)+(M:ℝ)*((j+1:ℕ):ℝ) := by dsimp [n]; push_cast; rfl
    have n1 : 1≤n := by
      have m1 : (1:ℤ)≤(M:ℤ) := by exact_mod_cast hM
      have j1 : (1:ℤ)≤((j+1:ℕ):ℤ) := by exact_mod_cast Nat.succ_pos j
      dsimp [n]; nlinarith only [m1, j1, (Int.natCast_nonneg a.val.val),
        mul_le_mul_of_nonneg_left j1 (Int.natCast_nonneg M)]
    have nN : (n:ℝ)≤N := by
      have V := (le_div_iff₀ hMr).mp ju
      rw [en]
      linarith [mul_comm (M:ℝ) ((j+1:ℕ):ℝ)]
    have EV := affine_eval_eq f (g a) a.val.val M ((j+1:ℕ):ℤ) c (hg a)
    change (c:ℤ)*(g a).eval ((j+1:ℕ):ℤ)=f.eval n at EV
    have he : (((g a).eval ((j+1:ℕ):ℤ)).natAbs:ℤ)=(g a).eval ((j+1:ℕ):ℤ) :=
      Int.natAbs_of_nonneg pg.le
    have ev : f.eval n=(c:ℤ)*(((g a).eval ((j+1:ℕ):ℤ)).natAbs:ℤ) := by rw [he,EV]
    have nz : f.eval n≠0 := by rw [←EV]; exact (mul_pos (by exact_mod_cast hc) pg).ne'
    have pd : ((((g a).eval ((j+1:ℕ):ℤ)).natAbs:ℤ))∣f.eval n := by rw [ev]; exact dvd_mul_left _ _
    have pm := mem_occurringPrimes f N n _ n1 nN pr nz pd
    have HH : (c:ℝ)*t*N^d ≤ q.eval (n:ℝ) := by rw [en]; exact htp
    rw [int_eval_map_real f n,ev,Int.cast_mul,Int.cast_natCast,Int.cast_natCast,mul_assoc] at HH
    have th: t*N^d≤(((g a).eval ((j+1:ℕ):ℤ)).natAbs:ℝ) :=
      le_of_mul_le_mul_left HH (Nat.cast_pos.mpr hc)
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨pm,th⟩,n,n1,nN,ev⟩
  · intro hp
    obtain ⟨hp',n,n1,nN,nf⟩ := Finset.mem_filter.mp hp
    obtain ⟨pm,th⟩ := Finset.mem_filter.mp hp'
    obtain ⟨i,_,ip⟩ := Finset.mem_biUnion.mp pm
    have prime : p.Prime := Nat.prime_of_mem_primeFactors ip
    have pc : c<p := by
      have eff : (c:ℝ)<N*t := (div_lt_iff₀ ht).mp hb
      have power : N≤N^d := by
        simpa only [pow_one] using pow_le_pow_right₀ hN.le (show 1≤d by omega)
      have E := mul_le_mul_of_nonneg_left power ht.le
      exact_mod_cast eff.trans_le ((mul_comm N t).le.trans (E.trans th))
    obtain ⟨a,j,u,es,ha,hu,hp⟩ := residue_quotient_witness f n c p hc (by omega) prime pc nf
    let a' : ProductiveClass f c := ⟨a,ha⟩
    have pEq : (g a').eval (j:ℤ)=(p:ℤ) := by
      have E := affine_eval_eq f (g a') a.val M j c (hg a')
      rw [←es,nf] at E
      exact mul_left_cancel₀ (show (c:ℤ)≠0 by exact_mod_cast hc.ne') E
    have htr : (c:ℝ)*t*N^d≤q.eval (n:ℝ) := by
      rw [int_eval_map_real f n,nf,Int.cast_mul,Int.cast_natCast,Int.cast_natCast,mul_assoc]
      exact mul_le_mul_of_nonneg_left th (Nat.cast_nonneg _)
    have nR : (1:ℝ)≤n := by exact_mod_cast n1
    have nBig := (H n nR nN (htr.trans (le_abs_self _))).1
    have esR : (n:ℝ)=(a.val:ℝ)+(M:ℝ)*(j:ℝ) := by exact_mod_cast es
    have jpos : 0<j := by
      by_contra! z
      have E : j=0 := by omega
      have av : (a.val:ℝ)<M := by exact_mod_cast a.isLt
      rw [E,Nat.cast_zero,mul_zero,add_zero] at esR
      linarith
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero jpos.ne'
    have egPos : 0<(g a').eval ((k+1:ℕ):ℤ) := by
      rw [pEq]; exact_mod_cast prime.pos
    have enp : ((g a').eval ((k+1:ℕ):ℤ)).natAbs=p := by
      change ((g a').eval (k.succ:ℤ)).natAbs=p
      rw [pEq,Int.natAbs_natCast]
    have U : ((k+1:ℕ):ℝ)≤(N-(a.val:ℝ))/(M:ℝ) := by
      apply (le_div_iff₀ hMr).mpr
      nlinarith only [esR,nN,mul_comm (M:ℝ) ((k+1:ℕ):ℝ)]
    refine Finset.mem_biUnion.mpr ⟨a',Finset.mem_univ _,Finset.mem_image.mpr ⟨k,?_,enp⟩⟩
    apply Finset.mem_filter.mpr
    refine ⟨(mem_primeSet (g a') _ k).mpr ⟨U,egPos,by rw [enp]; exact prime⟩,?_⟩
    change (c:ℝ)*t*N^d≤q.eval ((a.val:ℝ)+(M:ℝ)*((k+1:ℕ):ℝ))
    rwa [←esR]

#print axioms affine_eval_eq
#print axioms eventually_actual_residue_union
end OSP.Erdos976

/-! ## ResidueDisjoint -/
namespace OSP.Erdos976
open Polynomial Filter

theorem eventually_residue_disjoint (f : ℤ[X]) (c : ℕ) (hc : 0<c)
    (hd : 2≤f.natDegree) (hA : 0<f.leadingCoeff) (t : ℝ) (ht : 0<t)
    (g : ProductiveClass f c→ℤ[X])
    (hg : ∀ a, C (c:ℤ)*g a=f.comp (C (a.val.val:ℤ)+C (cofactorModulus c:ℤ)*X)) :
    ∀ᶠ N : ℝ in atTop, ((↑(Finset.univ : Finset (ProductiveClass f c))) : Set _).PairwiseDisjoint
      (fun a=>cofactorPrimes (f.map (Int.castRingHom ℝ)) (g a) c f.natDegree
          a.val.val (cofactorModulus c) t N) := by
  classical
  let q := f.map (Int.castRingHom ℝ)
  let d := f.natDegree
  let A : ℝ := f.leadingCoeff
  let M := cofactorModulus c
  have hM : 0<M := cofactorModulus_pos c
  have hMr : (0:ℝ)<M := by exact_mod_cast hM
  have hAr : 0<A := by dsimp [A]; exact_mod_cast hA
  have ht' : 0<(c:ℝ)*t := mul_pos (Nat.cast_pos.mpr hc) ht
  have eQ : q.natDegree=d := natDegree_map_eq_of_injective Int.cast_injective _
  have cQ : q.coeff d=A := by rw [←eQ,coeff_natDegree,leadingCoeff_map_of_injective Int.cast_injective]; rfl
  have hd0 : 0<d := by omega
  obtain ⟨η,hη,Hη⟩ := large_indices d hd0 q A ((c:ℝ)*t) hAr ht' eQ.le cQ
  obtain ⟨X,hX,MONO⟩ := positive_leading_eventually_strictMono q (eQ.symm ▸ hd) (by rw [leadingCoeff, eQ, cQ]; exact hAr)
  have HB : ∀ᶠ N : ℝ in atTop, X<η*N :=
    (tendsto_id.const_mul_atTop hη).eventually (eventually_gt_atTop _)
  filter_upwards [Hη,HB] with N H hbig
  intro a _ b _ hab
  apply Finset.disjoint_left.mpr
  intro p pa pb
  have k (a : ProductiveClass f c) (hp : p∈cofactorPrimes q (g a) c d a.val.val M t N) :
      ∃ n : ℤ, (n:ℝ)∈Set.Ici X ∧ (n:ℤ)%(M:ℤ)=(a.val.val:ℤ) ∧
        q.eval (n:ℝ)=(c:ℝ)*(p:ℝ) := by
    obtain ⟨j,hj,e⟩ := Finset.mem_image.mp hp
    obtain ⟨hu,hth⟩ := Finset.mem_filter.mp hj
    obtain ⟨ju,pg,pr⟩ := (mem_primeSet (g a) _ j).mp hu
    let n : ℤ := (a.val.val:ℤ)+(M:ℤ)*((j+1:ℕ):ℤ)
    have en : (n:ℝ)=(a.val.val:ℝ)+(M:ℝ)*((j+1:ℕ):ℝ) := by dsimp [n]; push_cast; rfl
    have n1 : (1:ℝ)≤n := by
      have m1 : (1:ℝ)≤M := by exact_mod_cast hM
      have j1 : (1:ℝ)≤((j+1:ℕ):ℝ) := by exact_mod_cast (Nat.succ_pos j)
      rw [en]; nlinarith only [m1,j1,Nat.cast_nonneg (α:=ℝ) a.val.val,
        mul_le_mul_of_nonneg_left j1 hMr.le]
    have nN : (n:ℝ)≤N := by
      have u := (le_div_iff₀ hMr).mp ju
      rw [en]
      linarith [mul_comm (M:ℝ) ((j+1:ℕ):ℝ)]
    have Xn := H n n1 nN ((en.symm ▸ hth).trans (le_abs_self _))
    have EV := affine_eval_eq f (g a) a.val.val M ((j+1:ℕ):ℤ) c (hg a)
    change (c:ℤ)*(g a).eval ((j+1:ℕ):ℤ)=f.eval n at EV
    have pe : (g a).eval ((j+1:ℕ):ℤ)=(p:ℤ) := by
      rw [←Int.natAbs_of_nonneg pg.le,e]
    have qv : q.eval (n:ℝ)=(c:ℝ)*(p:ℝ) := by
      rw [int_eval_map_real,←EV,pe,Int.cast_mul,Int.cast_natCast,Int.cast_natCast]
    have er : n%(M:ℤ)=(a.val.val:ℤ) := by
      dsimp [n]; rw [Int.mul_comm (M:ℤ),Int.add_mul_emod_self_right]
      exact Int.emod_eq_of_lt (by positivity) (by exact_mod_cast a.val.isLt)
    exact ⟨n,hbig.le.trans Xn.1,er,qv⟩
  obtain ⟨m,mX,ma,em⟩ := k a pa
  obtain ⟨n,nX,nb,en⟩ := k b pb
  have eqq := MONO.injOn mX nX (em.trans en.symm)
  have mn : m=n := by exact_mod_cast eqq
  apply hab
  apply Subtype.ext
  apply Fin.ext
  exact_mod_cast ma.symm.trans (mn ▸ nb)

#print axioms eventually_residue_disjoint
end OSP.Erdos976

/-! ## CofactorLimit -/
namespace OSP.Erdos976
open Polynomial Filter

theorem affine_prime_window_limit (g : ℤ[X]) (L a b c e : ℝ)
    (ha : 0<a) (hc : 0<c) (hca : c<a)
    (h : Tendsto (fun x=>Real.log x/x*primePrefix g x) atTop (nhds L)) :
    Tendsto (fun N=>Real.log N/N*((primeWindow g (c*N+e) (a*N+b)).card:ℝ))
       atTop (nhds ((a-c)*L)) := by
  apply (affine_interval_scale (primePrefix g) L a b c e ha hc h).congr'
  have H : ∀ᶠ N : ℝ in atTop, e-b<(a-c)*N :=
    (tendsto_id.const_mul_atTop (sub_pos.mpr hca)).eventually (eventually_gt_atTop _)
  filter_upwards [H] with N hn
  rw [primeWindow_card g _ _ (by linarith)]

theorem cofactor_index_limit (f : ℝ[X]) (g : ℤ[X]) (c d : ℕ)
    (A a M t theta L : ℝ)
    (hd : 0<d) (hA : 0<A) (ha : 0≤a) (hM : 1≤M)
    (ht : 0<theta) (ht1 : theta<1) (hc : A*theta^d=(c:ℝ)*t)
    (hf : f.natDegree≤d) (hfc : f.coeff d=A)
    (h : Tendsto (fun x=>Real.log x/x*primePrefix g x) atTop (nhds L)) :
    Tendsto (fun N=>Real.log N/N*((cofactorIndex f g c d a M t N).card:ℝ))
        atTop (nhds (((1-theta)/M)*L)) := by
  obtain ⟨K,hK,H⟩ := cofactor_window_sandwich f g c d A a M t theta hd hA ha hM ht hc hf hfc
  have hM0 : 0<M := by linarith
  have m1 : 0<1/M := one_div_pos.mpr hM0
  have m2 : 0<theta/M := div_pos ht hM0
  have m3 : theta/M<1/M := div_lt_div_of_pos_right ht1 hM0
  have Hlim (B : ℝ) :
      Tendsto (fun N=>Real.log N/N*((primeWindow g ((theta*N+B-a)/M) ((N-a)/M)).card:ℝ))
      atTop (nhds (((1-theta)/M)*L)) := by
    have V := affine_prime_window_limit g L (1/M) (-a/M) (theta/M) ((B-a)/M) m1 m2 m3 h
    rw [←sub_div] at V
    convert V using 4 <;> field_simp [hM0.ne'] <;> ring
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (Hlim K) (Hlim (-K-1))
  · filter_upwards [eventually_gt_atTop (1:ℝ)] with N hN
    have e := Finset.card_le_card (H N).1
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast e)
      (div_nonneg (Real.log_nonneg hN.le) (by linarith))
  · filter_upwards [eventually_gt_atTop (1:ℝ)] with N hN
    have e := Finset.card_le_card (H N).2
    rw [show (theta*N+(-K-1)-a)/M=(theta*N-K-1-a)/M by ring]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast e)
      (div_nonneg (Real.log_nonneg hN.le) (by linarith))

#print axioms cofactor_index_limit
end OSP.Erdos976

/-! ## ActualCofactorLimit -/
namespace OSP.Erdos976
open Polynomial Filter

noncomputable def goodConstant (f : ℤ[X]) (c : ℕ) : ℝ :=
  limUnder atTop (goodPart f c.primeFactors)

noncomputable def spectrumCoefficient (f : ℤ[X]) (t : ℝ) (c : ℕ) : ℝ :=
  let θ := (t*(c:ℝ)/(f.leadingCoeff:ℝ))^((f.natDegree:ℝ)⁻¹)
  ((∏ p ∈ c.primeFactors, localDensity f c p) *
    changedFactor c.primeFactors * goodConstant f c / (f.natDegree:ℝ)) * (1-θ)

theorem actual_cofactor_limit (BH : SingleBH) (f : ℤ[X]) (D c : ℕ)
    (hD : FixedDivisor f D) (hc : 0<c) (hDc : D∣c)
    (hd : 2≤f.natDegree) (hA : 0<f.leadingCoeff)
    (hi : Irreducible (f.map (Int.castRingHom ℚ))) (t : ℝ) (ht : 0<t)
    (hcut : (c:ℝ)<(f.leadingCoeff:ℝ)/t) :
    Tendsto (fun N=>Real.log N/N*((actualCofactorPrimes f t N c).card:ℝ)) atTop
      (nhds (spectrumCoefficient f t c)) := by
  classical
  let d := f.natDegree
  let A : ℝ := f.leadingCoeff
  let q := f.map (Int.castRingHom ℝ)
  let M := cofactorModulus c
  have hd0 : 0<d := by omega
  have hM : 0<M := cofactorModulus_pos c
  have hMr : (0:ℝ)<M := by exact_mod_cast hM
  have hM1 : (1:ℝ)≤M := by exact_mod_cast hM
  have hAr : 0<A := by dsimp [A]; exact_mod_cast hA
  have hcr : (0:ℝ)<c := by exact_mod_cast hc
  have eQ : q.natDegree=d := natDegree_map_eq_of_injective Int.cast_injective _
  have cQ : q.coeff d=A := by rw [←eQ,coeff_natDegree,leadingCoeff_map_of_injective Int.cast_injective]; rfl
  let z : ℝ := t*c/A
  have hz : 0<z := by dsimp [z]; positivity
  have hz1 : z<1 := (div_lt_one hAr).mpr (((lt_div_iff₀ ht).mp hcut).trans_eq' (mul_comm (c:ℝ) t))
  let θ := z^((d:ℝ)⁻¹)
  have hθ : 0<θ := Real.rpow_pos_of_pos hz _
  have hθ1 : θ<1 := Real.rpow_lt_one hz.le hz1 (by positivity)
  have hh : A*θ^d=(c:ℝ)*t := by
    have H : θ^d=z := by
      dsimp [θ]
      rw [←Real.rpow_mul_natCast hz.le,inv_mul_cancel₀ (by positivity),Real.rpow_one]
    rw [H]; dsimp [z]; field_simp [hAr.ne']
  have W (a : ProductiveClass f c) := actual_productive_bh BH f d c D a.val.val hc.ne'
    hD hDc hi rfl hd0 hA a.prop
  choose g hg C hC hG hP using W
  let L : ℝ := changedFactor c.primeFactors * goodConstant f c / (d:ℝ)
  let Gi (N : ℝ) (a : ProductiveClass f c) :=
    cofactorPrimes q (g a) c d a.val.val M t N
  have Hlim (a : ProductiveClass f c) :
      Tendsto (fun N=>Real.log N/N*((Gi N a).card:ℝ)) atTop (nhds (((1-θ)/M)*L)) := by
    have HP : Tendsto (fun N=>Real.log N/N*primePrefix (g a) N) atTop (nhds L) := by
      have E : goodConstant f c=C a := (hG a).limUnder_eq
      simpa only [L,E] using hP a
    have ev (j : ℕ) : q.eval ((a.val.val:ℝ)+(M:ℝ)*((j+1:ℕ):ℝ))=
        (c:ℝ)*(((g a).eval ((j+1:ℕ):ℤ):ℤ):ℝ) := by
      have E := congrArg (fun x : ℤ=>(x:ℝ)) ((affine_eval_eq f (g a) a.val.val M ((j+1:ℕ):ℤ) c (hg a)).symm)
      rw [←int_eval_map_real] at E
      push_cast at E
      simpa only [Nat.cast_add,Nat.cast_one,Int.natCast_succ] using E
    apply (cofactor_index_limit q (g a) c d A a.val.val M t θ L hd0 hAr
      (Nat.cast_nonneg _) hM1 hθ hθ1 hh eQ.le cQ HP).congr'
    filter_upwards [eventual_cofactor_image_card q (g a) c a.val.val M t (eQ.symm ▸ hd)
      (by rw [leadingCoeff,eQ,cQ]; exact hAr) hc (Nat.cast_nonneg _) hM1 ht ev] with N hn
    dsimp [Gi]
    simpa only [eQ,hn] using congrArg (fun x:ℕ=>Real.log N/N*(x:ℝ)) hn.symm
  have J := tendsto_finsetSum (Finset.univ : Finset (ProductiveClass f c)) (fun a _=>Hlim a)
  have JK : (∑ _a∈(Finset.univ : Finset (ProductiveClass f c)), ((1-θ)/(M:ℝ))*L)=
      spectrumCoefficient f t c := by
    rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,←Nat.card_eq_fintype_card]
    unfold spectrumCoefficient
    change (Nat.card (ProductiveClass f c):ℝ) * ((1-θ)/(M:ℝ)*L) = _
    have E := productive_ratio f c
    dsimp [θ,z,A,L,d,M]
    rw [←E]
    field_simp [hMr.ne',show (f.natDegree:ℝ)≠0 by positivity]
    <;> ring
  rw [JK] at J
  apply J.congr'
  filter_upwards [eventually_actual_residue_union f c hc hd0 hA t ht g hg,
    eventually_residue_disjoint f c hc hd hA t ht g hg] with N e hdis
  rw [←Finset.mul_sum,←Nat.cast_sum,←Finset.card_biUnion hdis]
  simpa only [Gi,e]

#print axioms actual_cofactor_limit
end OSP.Erdos976

/-! ## CollisionBridge -/
namespace OSP.Erdos976
open Polynomial

theorem normalized_collision_line (p : ℝ[X]) (d : ℕ) (hd : 2≤d) (hp : p.natDegree≤d)
    (A b alpha eta : ℝ) (hAp : 0<A) (hA : p.coeff d=A)
    (hb : p.coeff (d-1)=(d:ℝ)*A*b) (ha : 0<alpha) (he : 0<eta) :
    ∃ C : ℝ, 0≤C ∧ ∀ m n N : ℝ, 0<N → eta*N≤m → eta*N≤n →
      1≤m → 1≤n → m/2≤m+b → n/2≤n+b → 0≤p.eval n →
      p.eval m=alpha^d*p.eval n → |m-alpha*n-(alpha-1)*b|≤C/N := by
  obtain ⟨B,hB,HB⟩ := actual_polynomial_root_error p d hd hp A b hAp hA hb
  refine ⟨(1+alpha)*B/eta,by positivity,?_⟩
  intro m n N hN hm hn h1m h1n hbm hbn hpn heq
  let y := p.eval n/A
  have hy : 0≤y := div_nonneg hpn hAp.le
  let u := y^((d:ℝ)⁻¹)
  have hu : 0≤u := Real.rpow_nonneg hy _
  have hdR : 0<(d:ℝ) := by exact_mod_cast (show 0<d by omega)
  have H : u^d=y := by
    dsimp [u]
    rw [← Real.rpow_mul_natCast hy, inv_mul_cancel₀ hdR.ne', Real.rpow_one]
  have Hm : (alpha*u)^d=p.eval m/A := by
    rw [mul_pow,H,heq]
    dsimp [y]
    ring
  have P := HB m (alpha*u) h1m hbm (mul_nonneg ha.le hu) Hm
  have Q := HB n u h1n hbn hu H
  have T := abs_add_le (m+b-alpha*u) (alpha*(u-(n+b)))
  have E : m+b-alpha*u+alpha*(u-(n+b)) = m-alpha*n-(alpha-1)*b := by ring
  rw [E,abs_sub_comm (m+b),abs_mul,abs_of_pos ha] at T
  have Hm' := (div_le_div_of_nonneg_left hB (mul_pos he hN) hm)
  have Hn' := (div_le_div_of_nonneg_left hB (mul_pos he hN) hn)
  have L := add_le_add (P.trans Hm') (mul_le_mul_of_nonneg_left (Q.trans Hn') ha.le)
  apply T.trans (L.trans (le_of_eq ?_))
  field_simp [hN.ne',he.ne']
  <;> ring

#print axioms normalized_collision_line
end OSP.Erdos976

/-! ## CollisionAsymptotic -/
namespace OSP.Erdos976
open Filter

/-- All integer indices of approximate irrational cofactor collisions, not merely
selected pairs, have density zero on the normalized prime-count scale. -/
theorem irrational_overlap_negligible
    (d : ℕ) (hd : 2≤d) (alpha b B K : ℝ) (hB : 0<B) (hK : 0<K)
    (hLiouv : ∀ a q : ℤ, 0<q → |alpha-(a:ℝ)/q|≤1 →
        K ≤ |alpha-(a:ℝ)/q| * (q:ℝ)^d)
    (S : ℝ → Finset ℤ)
    (hS : ∀ᶠ N in atTop, ∀ n∈S N, 0≤(n:ℝ) ∧ (n:ℝ)≤N ∧
      ∃ m : ℤ, |(m:ℝ)-alpha*n-b|≤B/N) :
    Tendsto (fun N => (Real.log N / N) * ((S N).card:ℝ)) atTop (nhds 0) := by
  let r : ℝ := ((d-1:ℕ):ℝ)⁻¹
  have hdp : 0 < (((d-1:ℕ):ℝ)) := Nat.cast_pos.mpr (by omega)
  have hr : 0<r := inv_pos.mpr hdp
  let C : ℝ := (K/(2*B))^r
  have hC : 0<C := Real.rpow_pos_of_pos (by positivity) _
  apply prime_scale_negligible 1 C⁻¹ r zero_le_one (inv_nonneg.mpr hC.le) hr
  filter_upwards [hS,eventually_ge_atTop (max 1 (2*B))] with N hn hN
  have hN1 : 1≤N := (le_max_left _ _).trans hN
  have hNp : 0<N := by linarith
  have hNB : 2*B≤N := (le_max_right _ _).trans hN
  have hg : 0<C*N^r := mul_pos hC (Real.rpow_pos_of_pos hNp _)
  refine ⟨Nat.cast_nonneg _,?_⟩
  have hh := packing_on_line (S N) 0 N (C*N^r) hg hNp.le
      (fun n h => ⟨(hn n h).1,(hn n h).2.1⟩) ?_
  · convert hh using 1
    simp only [sub_zero]
    field_simp [hC.ne', (Real.rpow_pos_of_pos hNp r).ne']
  · intro i hi j hj hij
    obtain ⟨m, hm⟩ := (hn i hi).2.2
    obtain ⟨k, hk⟩ := (hn j hj).2.2
    have sep := collision_gap d alpha b B N K (by omega) hB.le hNp hNB hLiouv m i k j hij hm hk
    push_cast at sep
    have hpos : 0<(j:ℝ)-i := sub_pos.mpr (by exact_mod_cast hij)
    have hpow : K/(2*B)*N≤ ((j:ℝ)-i)^(d-1) := by
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ (show 0<2*B by positivity)).2
      simpa [mul_comm] using sep
    have p := Real.rpow_le_rpow (by positivity) hpow hr.le
    rw [Real.mul_rpow (by positivity) hNp.le, ← Real.rpow_natCast_mul hpos.le] at p
    have e : (((d-1:ℕ):ℝ))*r = 1 := mul_inv_cancel₀ hdp.ne'
    rw [e,Real.rpow_one] at p
    exact p

#print axioms irrational_overlap_negligible
end OSP.Erdos976

/-! ## RationalOverlap -/
namespace OSP.Erdos976
open Filter Polynomial

theorem rational_line_discrete (a b : ℚ) (B N : ℝ)
    (m n : ℤ) (hN : 0<N)
    (hbig : B*((a.den:ℝ)*b.den)<N)
    (h : |(m:ℝ)-(a:ℝ)*n-(b:ℝ)|≤B/N) :
    (m:ℚ)=a*n+b := by
  let z : ℤ := m*(a.den:ℤ)*b.den-a.num*n*b.den-b.num*a.den
  let D : ℝ := (a.den:ℝ)*b.den
  have Da : 0 < (a.den:ℝ) := Nat.cast_pos.mpr a.den_pos
  have Db : 0 < (b.den:ℝ) := Nat.cast_pos.mpr b.den_pos
  have hD : 0 < D := mul_pos Da Db
  have ha : (a:ℝ) = (a.num:ℝ)/a.den := by exact Rat.cast_def a
  have hb : (b:ℝ) = (b.num:ℝ)/b.den := by exact Rat.cast_def b
  have hz : (z:ℝ) = ((m:ℝ)-(a:ℝ)*n-(b:ℝ))*D := by
    dsimp [z,D]
    push_cast
    rw [ha,hb]
    field_simp [Da.ne',Db.ne']
    <;> ring
  have zb : |(z:ℝ)| < 1 := by
    rw [hz, abs_mul, abs_of_pos hD]
    refine (mul_le_mul_of_nonneg_right h hD.le).trans_lt ?_
    rw [div_mul_eq_mul_div]
    exact (div_lt_one hN).2 hbig
  have z0 : z=0 := by
    by_contra hne
    have hpos : (0:ℤ) < |z| := abs_pos.mpr hne
    have hc : (1:ℝ)≤|(z:ℝ)| := by exact_mod_cast (show (1:ℤ)≤|z| by omega)
    exact (not_le_of_gt zb) hc
  have zreal : ((m:ℝ)-(a:ℝ)*n-(b:ℝ))*D=0 := by
    rw [← hz,z0]; simp
  have hz' := (mul_eq_zero.mp zreal).resolve_right hD.ne'
  exact_mod_cast (show (m:ℝ)=(a:ℝ)*n+(b:ℝ) by linarith)

theorem rational_overlap_negligible (f : ℚ[X]) (hf : Irreducible f)
    (hd : 2≤f.natDegree) (a b s : ℚ) (hs : s≠1) (B : ℝ)
    (S : ℝ → Finset ℤ)
    (hS : ∀ᶠ N in atTop, ∀ n∈S N, ∃ m : ℤ,
      |(m:ℝ)-(a:ℝ)*n-(((a-1)*b:ℚ):ℝ)|≤B/N ∧
      f.eval (m:ℚ)=s*f.eval (n:ℚ)) :
    Tendsto (fun N => (Real.log N / N) * ((S N).card:ℝ)) atTop (nhds 0) := by
  let q := f.comp (C a*X+C ((a-1)*b)) - C s*f
  have q0 : q≠0 := dilation_defect_nonzero f hf hd a b s hs
  let emb : ℤ ↪ ℚ := ⟨Int.cast, Int.cast_injective⟩
  let T := q.roots.toFinset
  apply prime_scale_negligible T.card 0 1 (Nat.cast_nonneg _) le_rfl zero_lt_one
  let D : ℝ := (a.den:ℝ)*((a-1)*b).den
  filter_upwards [hS,eventually_gt_atTop (max 0 (B*D))] with N hn hN
  have hN0 : 0<N := (le_max_left _ _).trans_lt hN
  have hBig : B*D<N := (le_max_right _ _).trans_lt hN
  have hsub : (S N).map emb ⊆ T := by
    intro v hv
    obtain ⟨n,hmem,rfl⟩ := Finset.mem_map.mp hv
    obtain ⟨m,hclose,heval⟩ := hn n hmem
    have E := rational_line_discrete a ((a-1)*b) B N m n hN0 hBig hclose
    apply Multiset.mem_toFinset.mpr
    rw [mem_roots q0]
    change q.eval (n:ℚ)=0
    dsimp [q]
    simp only [eval_sub,eval_comp,eval_mul,eval_add,eval_C,eval_X]
    rw [← E,heval,sub_self]
  have hc := Finset.card_le_card hsub
  rw [Finset.card_map] at hc
  refine ⟨Nat.cast_nonneg _, ?_⟩
  simpa using (show ((S N).card:ℝ)≤T.card by exact_mod_cast hc)

#print axioms rational_line_discrete
#print axioms rational_overlap_negligible
end OSP.Erdos976

/-! ## ActualCollision -/
namespace OSP.Erdos976
open Polynomial Filter

theorem actual_collision_indices (f : ℤ[X]) (hcF : 0<f.leadingCoeff)
    (hd : 2≤f.natDegree) (hir : Irreducible (f.map (Int.castRingHom ℚ)))
    (c e : ℕ) (hc : 0<c) (he : 0<e) (hne : c≠e) (η : ℝ) (hη : 0<η)
    (S : ℝ→Finset ℤ)
    (hS : ∀ᶠ N : ℝ in atTop, ∀ n∈S N,
      1≤n ∧ η*N≤(n:ℝ) ∧ (n:ℝ)≤N ∧ 0≤f.eval n ∧
      ∃ m : ℤ, 1≤m ∧ η*N≤(m:ℝ) ∧ (m:ℝ)≤N ∧
        (e:ℤ)*f.eval m=(c:ℤ)*f.eval n) :
    Tendsto (fun N=>Real.log N/N*((S N).card:ℝ)) atTop (nhds 0) := by
  let d := f.natDegree
  let p := f.map (Int.castRingHom ℝ)
  let A : ℝ := f.leadingCoeff
  have hAr : 0<A := by dsimp [A]; exact_mod_cast hcF
  let b : ℚ := (f.coeff (d-1):ℚ)/((d:ℚ)*(f.leadingCoeff:ℚ))
  let s : ℚ := (c:ℚ)/(e:ℚ)
  have hcr : (0:ℝ)<c := by exact_mod_cast hc
  have her : (0:ℝ)<e := by exact_mod_cast he
  have hs : 0<(s:ℝ) := by dsimp [s]; push_cast; positivity
  let alpha := (s:ℝ)^((d:ℝ)⁻¹)
  have ha : 0<alpha := Real.rpow_pos_of_pos hs _
  have hdR : 0<(d:ℝ) := by exact_mod_cast (show 0<d by omega)
  have hroot : alpha^d=(s:ℝ) := by
    dsimp [alpha]
    rw [←Real.rpow_mul_natCast hs.le,inv_mul_cancel₀ hdR.ne',Real.rpow_one]
  have ep : p.natDegree=d := natDegree_map_eq_of_injective Int.cast_injective _
  have hcP : p.coeff d=A := by rw [←ep,coeff_natDegree,leadingCoeff_map_of_injective Int.cast_injective]; rfl
  have hbP : p.coeff (d-1)=(d:ℝ)*A*(b:ℝ) := by
    rw [coeff_map]
    dsimp [A,b]; push_cast
    field_simp [hdR.ne',show ((f.leadingCoeff:ℤ):ℝ)≠0 by exact_mod_cast hcF.ne']
  obtain ⟨B,hB,HB⟩ := normalized_collision_line p d hd ep.le A b alpha η hAr hcP hbP ha hη
  let C := max 1 B
  have hC : 0<C := zero_lt_one.trans_le (le_max_left _ _)
  let q := f.map (Int.castRingHom ℚ)
  have eq : q.natDegree=d := natDegree_map_eq_of_injective Int.cast_injective _
  have evR (x : ℤ) : p.eval (x:ℝ)=((f.eval x:ℤ):ℝ) := by
    let z := Int.castRingHom ℝ
    change (f.map z).eval (z x)=z (f.eval x)
    rw [eval_map,eval₂_at_apply]
  have evQ (x : ℤ) : q.eval (x:ℚ)=((f.eval x:ℤ):ℚ) := by
    let z := Int.castRingHom ℚ
    change (f.map z).eval (z x)=z (f.eval x)
    rw [eval_map,eval₂_at_apply]
  have hN : ∀ᶠ N : ℝ in atTop, 0<N ∧ -(2:ℝ)*(b:ℝ)≤η*N :=
    (eventually_gt_atTop 0).and
    ((tendsto_id.const_mul_atTop hη).eventually (eventually_ge_atTop _))
  have H : ∀ᶠ N : ℝ in atTop, ∀ n∈S N, 0≤(n:ℝ) ∧ (n:ℝ)≤N ∧ ∃ m : ℤ,
      |(m:ℝ)-alpha*n-(alpha-1)*(b:ℝ)|≤C/N ∧ q.eval (m:ℚ)=s*q.eval (n:ℚ) := by
    filter_upwards [hS,hN] with N hn hnN
    intro n hn'
    obtain ⟨n1,nη,nN,nP,m,m1,mη,mN,rel⟩ := hn n hn'
    have nR : (1:ℝ)≤n := by exact_mod_cast n1
    have mR : (1:ℝ)≤m := by exact_mod_cast m1
    have nE : 0≤p.eval (n:ℝ) := by rw [evR]; exact_mod_cast nP
    have E : q.eval (m:ℚ)=s*q.eval (n:ℚ) := by
      rw [evQ,evQ]
      dsimp [s]
      have ee : (e:ℚ)≠0 := by exact_mod_cast he.ne'
      field_simp [ee]
      have r : (e:ℚ)*((f.eval m:ℤ):ℚ)=(c:ℚ)*((f.eval n:ℤ):ℚ) := by exact_mod_cast rel
      simpa [mul_comm] using r
    have ER : p.eval (m:ℝ)=alpha^d*p.eval (n:ℝ) := by
      rw [hroot,evR,evR]
      have Z := congrArg (fun x : ℚ=>(x:ℝ)) E
      rw [evQ,evQ] at Z
      simpa only [Rat.cast_mul,Rat.cast_intCast] using Z
    have L := HB m n N hnN.1 mη nη mR nR
      (by linarith [hnN.2]) (by linarith [hnN.2]) nE ER
    exact ⟨by linarith,nN,m,L.trans (div_le_div_of_nonneg_right (le_max_right _ _) hnN.1.le),E⟩
  by_cases hr : ∃ a : ℚ, (a:ℝ)=alpha
  · obtain ⟨a,ea⟩ := hr
    have hs1 : s≠1 := by
      intro h
      have eQ : (0:ℚ)<e := by exact_mod_cast he
      have es := (div_eq_iff eQ.ne').mp h
      apply hne
      exact_mod_cast (show (c:ℚ)=e by simpa only [one_mul] using es)
    apply rational_overlap_negligible q hir (eq.symm ▸ hd) a b s hs1 C S
    filter_upwards [H] with N h n hn
    obtain ⟨_,_,m,R,E⟩ := h n hn
    exact ⟨m,by simpa only [Rat.cast_mul,Rat.cast_sub,Rat.cast_one,ea] using R,E⟩
  · have root : (e:ℝ)*alpha^d=c := by
      rw [hroot]; dsimp [s]; push_cast; field_simp [her.ne']
    have irr (a v : ℤ) (hv : 0<v) : (e:ℤ)*a^d≠(c:ℤ)*v^d := by
      intro H
      have hp : 0<(v:ℝ) := by exact_mod_cast hv
      have R : (e:ℝ)*((a:ℝ)^d)=(c:ℝ)*((v:ℝ)^d) := by exact_mod_cast H
      have rr : ((a:ℝ)^d)=alpha^d*(v:ℝ)^d := by nlinarith only [R,root,mul_left_cancel₀ her.ne' (show (e:ℝ)*((a:ℝ)^d)=(e:ℝ)*(alpha^d*(v:ℝ)^d) by rw [←mul_assoc,root,R])]
      have rr' := congrArg abs rr
      rw [abs_pow,abs_mul,abs_of_nonneg (pow_nonneg ha.le _),abs_of_nonneg (pow_nonneg hp.le _),←mul_pow] at rr'
      have hh : |(a:ℝ)|=alpha*(v:ℝ) :=
        (pow_left_inj₀ (abs_nonneg _) (mul_nonneg ha.le hp.le) (show d≠0 by omega)).mp rr'
      apply hr
      refine ⟨((|a|:ℤ):ℚ)/(v:ℚ),?_⟩
      push_cast
      exact (div_eq_iff hp.ne').mpr (by exact_mod_cast hh)
    obtain ⟨K,hK,liouville⟩ := liouville_local d e c alpha (by omega) (by exact_mod_cast he) root irr
    apply irrational_overlap_negligible d hd alpha ((alpha-1)*(b:ℝ)) C K hC hK liouville S
    filter_upwards [H] with N h n hn
    obtain ⟨n0,nN,m,R,_⟩ := h n hn
    exact ⟨n0,nN,m,R⟩

#print axioms actual_collision_indices
end OSP.Erdos976

/-! ## ActualOverlap -/
namespace OSP.Erdos976
open Polynomial Filter

theorem actual_cofactor_overlap_negligible (f : ℤ[X]) (hf : 0<f.leadingCoeff)
    (hd : 2≤f.natDegree) (hir : Irreducible (f.map (Int.castRingHom ℚ)))
    (c e : ℕ) (hc : 0<c) (he : 0<e) (hne : c≠e) (t : ℝ) (ht : 0<t) :
    Tendsto (fun N=>Real.log N/N*(((actualCofactorPrimes f t N e)∩
      (actualCofactorPrimes f t N c)).card:ℝ)) atTop (nhds 0) := by
  classical
  let S (N : ℝ) := (actualCofactorPrimes f t N e)∩(actualCofactorPrimes f t N c)
  let P (N : ℝ) (n : ℤ) := 1≤n ∧ (n:ℝ)≤N ∧ ∃ (m : ℤ) (p : ℕ), p∈S N ∧
    1≤m ∧ (m:ℝ)≤N ∧ f.eval n=(e:ℤ)*(p:ℤ) ∧ f.eval m=(c:ℤ)*(p:ℤ)
  have W (N : ℝ) : ∃ T : Finset ℤ, T.card=(S N).card ∧ ∀ n∈T, P N n := by
    have WN : ∀ p∈S N, ∃ n : ℤ, P N n ∧ f.eval n=(e:ℤ)*(p:ℤ) := by
      intro p hp
      obtain ⟨hp1,hp2⟩ := Finset.mem_inter.mp hp
      obtain ⟨_,n,hn,hnN,hnf⟩ := Finset.mem_filter.mp hp1
      obtain ⟨_,m,hm,hmN,hmf⟩ := Finset.mem_filter.mp hp2
      exact ⟨n,⟨hn,hnN,m,p,hp,hm,hmN,hnf,hmf⟩,hnf⟩
    obtain ⟨T,hT,HT⟩ := witness_image_card f e he (S N) (P N) WN
    exact ⟨T,hT,fun n hn=>(HT n hn).1⟩
  choose T hcard H using W
  let q := f.map (Int.castRingHom ℝ)
  let d := f.natDegree
  have hd0 : 0<d := by omega
  let A : ℝ := f.leadingCoeff
  have hA : 0<A := by dsimp [A]; exact_mod_cast hf
  have eQ : q.natDegree=d := natDegree_map_eq_of_injective Int.cast_injective _
  have cQ : q.coeff d=A := by rw [←eQ,coeff_natDegree,leadingCoeff_map_of_injective Int.cast_injective]; rfl
  obtain ⟨η,hη,Hη⟩ := large_indices d hd0 q A t hA ht eQ.le cQ
  have evalQ (n : ℤ) : q.eval (n:ℝ)=((f.eval n:ℤ):ℝ) := by
    let z := Int.castRingHom ℝ
    change (f.map z).eval (z n)=z (f.eval n)
    rw [eval_map,eval₂_at_apply]
  have V := actual_collision_indices f hf hd hir c e hc he hne η hη T ?_
  · simpa only [hcard,S] using V
  · filter_upwards [Hη,eventually_gt_atTop (0:ℝ)] with N hv hN
    intro n hn
    obtain ⟨n1,nN,m,p,hp,m1,mN,hnf,hmf⟩ := H N n hn
    have hp0 := (Finset.mem_filter.mp (Finset.mem_inter.mp hp).1).1
    have hprime := (Finset.mem_filter.mp hp0).2
    change t*N^d≤(p:ℝ) at hprime
    have pp : 0<(p:ℝ) := (mul_pos ht (pow_pos hN _)).trans_le hprime
    have large (n : ℤ) (k : ℕ) (hk : 0<k) (hj : 1≤n) (hN : (n:ℝ)≤N)
        (hnf : f.eval n=(k:ℤ)*(p:ℤ)) : η*N≤(n:ℝ) ∧ 0<q.eval (n:ℝ) := by
      apply hv n (by exact_mod_cast hj) hN
      rw [evalQ,hnf,Int.cast_mul,Int.cast_natCast,Int.cast_natCast]
      exact hprime.trans ((le_mul_of_one_le_left pp.le (by exact_mod_cast hk)).trans (le_abs_self _))
    have hn' := large n e he n1 nN hnf
    have hm' := large m c hc m1 mN hmf
    refine ⟨n1,hn'.1,nN,?_,m,m1,hm'.1,mN,?_⟩
    · rw [evalQ] at hn'
      exact_mod_cast hn'.2.le
    · rw [hnf,hmf]; ring

#print axioms actual_cofactor_overlap_negligible
end OSP.Erdos976

/-! ## UnionLimit -/
namespace OSP.Erdos976
open Filter
theorem cofactor_union_limit {I P : Type*} [DecidableEq I] [DecidableEq P]
    (C : Finset I) (F : ℝ→I→Finset P) (L : I→ℝ)
    (h : ∀ i∈C, Tendsto (fun N=>Real.log N/N*((F N i).card:ℝ)) atTop (nhds (L i)))
    (hp : ∀ i∈C, ∀ j∈C, i≠j →
      Tendsto (fun N=>Real.log N/N*(((F N i)∩(F N j)).card:ℝ)) atTop (nhds 0)) :
    Tendsto (fun N=>Real.log N/N*((C.biUnion (F N)).card:ℝ)) atTop
      (nhds (∑ i∈C,L i)) := by
  classical
  have sumL := tendsto_finsetSum C h
  have err : Tendsto (fun N=>∑ i∈C, ∑ j∈C.erase i,
      Real.log N/N*(((F N i)∩(F N j)).card:ℝ)) atTop (nhds 0) := by
    have P (i : I) (hi : i∈C) : Tendsto (fun N=>∑ j∈C.erase i,
        Real.log N/N*(((F N i)∩(F N j)).card:ℝ)) atTop (nhds 0) := by
      simpa only [Finset.sum_const_zero] using
        tendsto_finsetSum (C.erase i) (fun j hj=>hp i hi j (Finset.mem_erase.mp hj).2
          (Finset.mem_erase.mp hj).1.symm)
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum C P
  have down := sumL.sub err
  rw [sub_zero] at down
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' down sumL
  · filter_upwards [eventually_gt_atTop (1:ℝ)] with N hN
    have hK : 0≤Real.log N/N := div_nonneg (Real.log_nonneg hN.le) (by linarith)
    simp only [←Finset.mul_sum,←mul_sub]
    apply mul_le_mul_of_nonneg_left _ hK
    have B := (cofactor_union_bounds C (F N)).2
    have BB : ((∑ i∈C,(F N i).card : ℕ):ℝ) ≤
        ((C.biUnion (F N)).card:ℝ)+((∑ i∈C, ∑ j∈C.erase i, ((F N i)∩(F N j)).card:ℕ):ℝ) := by
      exact_mod_cast B
    simp only [Nat.cast_sum] at BB
    linarith only [BB]
  · filter_upwards [eventually_gt_atTop (1:ℝ)] with N hN
    rw [←Finset.mul_sum,←Nat.cast_sum]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (cofactor_union_bounds C (F N)).1)
      (div_nonneg (Real.log_nonneg hN.le) (by linarith))

#print axioms cofactor_union_limit
end OSP.Erdos976

/-! ## Main -/
namespace OSP.Erdos976
open Polynomial Filter

theorem distinct_prime_spectrum (BH : SingleBH) (f : ℤ[X]) (D : ℕ)
    (hD : FixedDivisor f D) (hD0 : 0<D) (hd : 2≤f.natDegree)
    (hA : 0<f.leadingCoeff) (hi : Irreducible (f.map (Int.castRingHom ℚ)))
    (t : ℝ) (ht : 0<t) :
    Tendsto (fun N=>Real.log N/N*((largePrimes f t N).card:ℝ)) atTop
      (nhds (∑ c ∈ (cofactorCandidates f D t).filter
        (fun c : ℕ =>(c:ℝ)<(f.leadingCoeff:ℝ)/t),spectrumCoefficient f t c)) := by
  classical
  let W := cofactorCandidates f D t
  let a : ℝ := (f.leadingCoeff:ℝ)/t
  let L (c : ℕ) := if (c:ℝ)<a then spectrumCoefficient f t c else 0
  have ha : 0≤a := by dsimp [a]; positivity
  have hd0 : 0<f.natDegree := by omega
  have strict_or_eq (c : ℕ) (h : c∈W) : 0<c ∧ D∣c ∧ (c:ℝ)≤a := by
    obtain ⟨h0,h1,h2⟩ := Finset.mem_filter.mp h
    have hc : c≤Nat.floor a := Nat.le_of_lt_succ (Finset.mem_range.mp h0)
    exact ⟨h1,h2,(show (c:ℝ)≤(Nat.floor a:ℝ) by exact_mod_cast hc).trans (Nat.floor_le ha)⟩
  have con (c : ℕ) (h : c∈W) : Tendsto (fun N=>Real.log N/N*((actualCofactorPrimes f t N c).card:ℝ)) atTop (nhds (L c)) := by
    obtain ⟨hc,hDc,hcA⟩ := strict_or_eq c h
    by_cases C : (c:ℝ)<a
    · simpa only [L,if_pos C] using actual_cofactor_limit BH f D c hD hc hDc hd hA hi t ht C
    · simpa only [L,if_neg C] using boundary_actual_negligible f c hc hd0 hA t ht (le_antisymm hcA (le_of_not_gt C))
  have J := cofactor_union_limit W (fun N c=>actualCofactorPrimes f t N c) L con
    (fun c hc e he hne=>actual_cofactor_overlap_negligible f hA hd hi e c
      (strict_or_eq e he).1 (strict_or_eq c hc).1 hne.symm t ht)
  have summ : ∑ c ∈ W, L c =
      ∑ c ∈ W.filter (fun c : ℕ =>(c:ℝ)<a), spectrumCoefficient f t c := by
    rw [Finset.sum_filter]
  rw [summ] at J
  apply J.congr'
  filter_upwards [actual_cofactor_union_eq f D hD hD0 hd0 hA t ht] with N h
  dsimp [W]
  rw [h]

#print axioms distinct_prime_spectrum
#print axioms largest_prime_limit
end OSP.Erdos976

/-! ## GoodConstants -/
namespace OSP.Erdos976
open Polynomial Filter

theorem goodPart_remove_finite (f : ℤ[X]) (D c : ℕ) (hD : FixedDivisor f D)
    (hc : 0<c) (hDc : D∣c) (S : ℝ)
    (hS : 0<S) (h : Tendsto (goodPart f D.primeFactors) atTop (nhds S)) :
    ∃ B>0, Tendsto (goodPart f c.primeFactors) atTop (nhds B) := by
  classical
  let U := c.primeFactors \ D.primeFactors
  let M := ∏ p∈U, localFactor f p
  have hM : 0<M := by
    unfold M
    apply Finset.prod_pos
    intro p hp
    obtain ⟨hp0,hpD⟩ := Finset.mem_sdiff.mp hp
    have H := Nat.prime_of_mem_primeFactors hp0
    have H1 : (1:ℝ)<p := by exact_mod_cast H.one_lt
    have H0 : (0:ℝ)<p := by linarith
    have neg : ¬p∣D := fun dv=>hpD (H.mem_primeFactors dv (fun hz => hc.ne' (by simpa [hz] using hDc)))
    have R : (modRootCount f p:ℝ)<(p:ℝ) := by exact_mod_cast fixedDivisor_root_lt f D p hD H neg
    unfold localFactor
    exact div_pos (sub_pos.mpr ((div_lt_one H0).mpr R)) (sub_pos.mpr ((div_lt_one H0).mpr H1))
  have sub : D.primeFactors⊆c.primeFactors := by
    intro p hp
    exact (Nat.prime_of_mem_primeFactors hp).mem_primeFactors
      ((Nat.dvd_of_mem_primeFactors hp).trans hDc) hc.ne'
  refine ⟨S/M,div_pos hS hM,?_⟩
  apply (h.div_const M).congr'
  filter_upwards [eventually_ge_atTop (U.sup id)] with N hN
  let T := (Finset.range (N+1)).filter fun p=>p.Prime ∧ p∉D.primeFactors
  have H (p : ℕ) (hp :p∈U) : p∈T := by
    obtain ⟨h1,h2⟩ := Finset.mem_sdiff.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ((Finset.le_sup (f:=id) hp).trans hN)),
      Nat.prime_of_mem_primeFactors h1,h2⟩
  have T1 : T.filter (·∈c.primeFactors)=U := by
    ext p
    constructor
    · intro hp
      exact Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hp).2,(Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.2⟩
    · intro hp
      exact Finset.mem_filter.mpr ⟨H p hp,(Finset.mem_sdiff.mp hp).1⟩
  have T2 : T.filter (·∉c.primeFactors)=((Finset.range (N+1)).filter fun p=>p.Prime ∧ p∉c.primeFactors) := by
    ext p
    simp only [T,Finset.mem_filter]
    constructor
    · exact fun ⟨⟨a,b,_⟩,c⟩=>⟨a,b,c⟩
    · exact fun ⟨a,b,c⟩=>⟨⟨a,b,fun pD=>c (sub pD)⟩,c⟩
  change (∏ p∈T,localFactor f p)/M=_
  rw [← Finset.prod_filter_mul_prod_filter_not T (·∈c.primeFactors),T1,T2]
  change M*goodPart f c.primeFactors N/M=_
  exact mul_div_cancel_left₀ _ hM.ne'

theorem good_constants_converge (BH : SingleBH) (f : ℤ[X]) (D c : ℕ)
    (hD : FixedDivisor f D) (hD0 : 0<D) (hDc : D∣c) (hc : 0<c)
    (hd : 0<f.natDegree) (hA : 0<f.leadingCoeff)
    (hi : Irreducible (f.map (Int.castRingHom ℚ))) :
    0<goodConstant f c ∧
      Tendsto (goodPart f c.primeFactors) atTop (nhds (goodConstant f c)) := by
  obtain ⟨a,ha⟩ : Nonempty (ProductiveClass f D) :=
    Nat.card_pos_iff.mp (fixedDivisor_productive_nonempty f D hD hD0) |>.1
  obtain ⟨g,hg,S,hS,HS,_⟩ :=
    actual_productive_bh BH f f.natDegree D D a.val hD0.ne'
      hD dvd_rfl hi rfl hd hA ha
  obtain ⟨B,hB,HB⟩ := goodPart_remove_finite f D c hD hc hDc S hS HS
  have E : goodConstant f c=B := HB.limUnder_eq
  exact E.symm ▸ ⟨hB,HB⟩

#print axioms good_constants_converge
end OSP.Erdos976

/-! ## Result -/
namespace OSP.Erdos976
open Polynomial Filter

theorem fixed_divisor_coefficient_positive (BH : SingleBH) (f : ℤ[X]) (D : ℕ)
    (hD : FixedDivisor f D) (hD0 : 0<D) (hd : 0<f.natDegree) (hA : 0<f.leadingCoeff)
    (hi : Irreducible (f.map (Int.castRingHom ℚ))) (t : ℝ)
    (ht : 0<t) (htA : t<(f.leadingCoeff:ℝ)/(D:ℝ)) :
    0<spectrumCoefficient f t D := by
  have H := (good_constants_converge BH f D D hD hD0 dvd_rfl hD0 hd hA hi).1
  have C := factor_positive D.primeFactors fun _ hp=>Nat.prime_of_mem_primeFactors hp
  have P : 0<(∏ p ∈ D.primeFactors, localDensity f D p) := by
    rw [←productive_ratio]
    exact div_pos (Nat.cast_pos.mpr (fixedDivisor_productive_nonempty f D hD hD0))
      (Nat.cast_pos.mpr (cofactorModulus_pos D))
  have hD' : (0:ℝ)<D := Nat.cast_pos.mpr hD0
  have hA' : (0:ℝ)<f.leadingCoeff := by exact_mod_cast hA
  have htD : t*(D:ℝ)/(f.leadingCoeff:ℝ)<1 := (div_lt_one hA').mpr ((lt_div_iff₀ hD').mp htA)
  have Z := Real.rpow_lt_one (show 0≤t*(D:ℝ)/(f.leadingCoeff:ℝ) by positivity) htD
    (show 0<((f.natDegree:ℝ)⁻¹) by positivity)
  unfold spectrumCoefficient
  exact mul_pos (div_pos (mul_pos (mul_pos P C) H) (Nat.cast_pos.mpr hd)) (sub_pos.mpr Z)

theorem erdos_976_conditional_answer (BH : SingleBH) (f : ℤ[X]) (D : ℕ)
    (hD : FixedDivisor f D) (hD0 : 0<D) (hd : 2≤f.natDegree)
    (hA : 0<f.leadingCoeff) (hi : Irreducible (f.map (Int.castRingHom ℚ))) :
    Tendsto (fun N => (largestPrime f N:ℝ)/N^f.natDegree) atTop
      (nhds ((f.leadingCoeff:ℝ)/(D:ℝ))) ∧
    ∀ t : ℝ, 0<t →
      Tendsto (fun N=>Real.log N/N*((largePrimes f t N).card:ℝ)) atTop
        (nhds (∑ c ∈ (cofactorCandidates f D t).filter
          (fun c : ℕ =>(c:ℝ)<(f.leadingCoeff:ℝ)/t),spectrumCoefficient f t c)) :=
  ⟨largest_prime_limit BH f D hD hD0 (by omega) hA hi,
    distinct_prime_spectrum BH f D hD hD0 hd hA hi⟩

#print axioms erdos_976_conditional_answer
#print axioms fixed_divisor_coefficient_positive
#print axioms good_constants_converge
end OSP.Erdos976

/-! ## ProductResult -/
namespace OSP.Erdos976
open Polynomial Filter

noncomputable def absPolynomialProduct (f : ℤ[X]) (N : ℝ) : ℕ :=
  ∏ j∈Finset.range (Nat.floor N), (f.eval ((j+1:ℕ):ℤ)).natAbs

theorem irreducible_eval_int_ne_zero (f : ℤ[X]) (hd : 2≤f.natDegree)
    (hi : Irreducible (f.map (Int.castRingHom ℚ))) (n : ℤ) : f.eval n≠0 := by
  intro hn
  let q := f.map (Int.castRingHom ℚ)
  have he : q.natDegree=f.natDegree := natDegree_map_eq_of_injective Int.cast_injective _
  apply hi.not_isRoot_of_natDegree_ne_one (by rw [he]; omega) (x:=(n:ℚ))
  let h := Int.castRingHom ℚ
  change (f.map h).eval (h n)=0
  rw [eval_map,eval₂_at_apply,hn,map_zero]

theorem occurringPrimes_eq_product (f : ℤ[X]) (hd : 2≤f.natDegree)
    (hi : Irreducible (f.map (Int.castRingHom ℚ))) (N : ℝ) :
    occurringPrimes f N=(absPolynomialProduct f N).primeFactors := by
  classical
  have H (j : ℕ) : (f.eval ((j+1:ℕ):ℤ)).natAbs≠0 := by
    simpa using irreducible_eval_int_ne_zero f hd hi ((j+1:ℕ):ℤ)
  have N0 : absPolynomialProduct f N≠0 :=
    Finset.prod_ne_zero_iff.mpr fun j _=>H j
  ext p
  simp only [occurringPrimes,Finset.mem_biUnion,Nat.mem_primeFactors]
  constructor
  · rintro ⟨j,hj,hp,hpd,_⟩
    refine ⟨hp,hpd.trans ?_,N0⟩
    exact Finset.dvd_prod_of_mem _ hj
  · rintro ⟨hp,hdiv,_⟩
    have HN : Prime p := Nat.prime_iff.mp hp
    obtain ⟨j,hj,hp'⟩ := (HN.dvd_finsetProd_iff (S:=Finset.range (Nat.floor N))
      (fun j => (f.eval ((j+1:ℕ):ℤ)).natAbs)).mp hdiv
    exact ⟨j,hj,hp,hp',H j⟩

theorem erdos_976_product_answer (BH : SingleBH) (f : ℤ[X]) (D : ℕ)
    (hD : FixedDivisor f D) (hD0 : 0<D) (hd : 2≤f.natDegree)
    (hA : 0<f.leadingCoeff) (hi : Irreducible (f.map (Int.castRingHom ℚ))) :
    Tendsto (fun N => (((absPolynomialProduct f N).primeFactors.sup id : ℕ):ℝ)/N^f.natDegree)
      atTop (nhds ((f.leadingCoeff:ℝ)/(D:ℝ))) ∧
    ∀ t : ℝ, 0<t →
      Tendsto (fun N=>Real.log N/N*((((absPolynomialProduct f N).primeFactors).filter
          (fun p : ℕ => t*N^f.natDegree≤(p:ℝ))).card:ℝ)) atTop
        (nhds (∑ c ∈ (cofactorCandidates f D t).filter
          (fun c : ℕ =>(c:ℝ)<(f.leadingCoeff:ℝ)/t),spectrumCoefficient f t c)) := by
  have H := erdos_976_conditional_answer BH f D hD hD0 hd hA hi
  constructor
  · simpa only [largestPrime, occurringPrimes_eq_product f hd hi] using H.1
  · intro t ht
    simpa only [largePrimes, occurringPrimes_eq_product f hd hi] using H.2 t ht

#print axioms erdos_976_product_answer
end OSP.Erdos976
