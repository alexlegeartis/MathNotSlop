import Rankin
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open scoped BigOperators
namespace BalancedPrimeMass

noncomputable def tiltedProduct (s : Finset ℕ) (r : ℝ) := ∏ p∈s, (1-(p : ℝ)^r)⁻¹

private theorem exp_sub_one_le_mul_exp (v : ℝ) :
    Real.exp v - 1 ≤ v*Real.exp v := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-v)) (Real.exp_pos v).le
  rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at h
  linarith

theorem tiltedProduct_le (s : Finset ℕ) {δ : ℝ} (hδ : 0≤δ) (hδ' : δ ≤ 1/2)
    (hs : ∀ p∈s, Nat.Prime p) (hscale : ∀ p∈s, δ * Real.log p ≤ 1) :
    tiltedProduct s (-1+δ) ≤
      tiltedProduct s (-1) * Real.exp
        (Real.exp 1 / (1-(2 : ℝ)^(-(1/2 : ℝ))) * δ * ∑ p∈s, Real.log p / p) := by
  let c := 1-(2 : ℝ)^(-(1/2 : ℝ))
  have hc : 0<c := sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))
  let C := Real.exp 1 / c
  change _ ≤ tiltedProduct s (-1)*Real.exp (C*δ*∑ p∈s,Real.log p / p)
  rw [Finset.mul_sum,Real.exp_sum]
  unfold tiltedProduct
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod
  · intro p hp
    exact inv_nonneg.mpr (sub_nonneg.mpr (Real.rpow_lt_one_of_one_lt_of_neg
      (by exact_mod_cast (hs p hp).one_lt) (by linarith)).le)
  · intro p hp
    have hp0 : (0:ℝ)<p := by exact_mod_cast (hs p hp).pos
    have hp2 : (2:ℝ)≤p := by exact_mod_cast (hs p hp).two_le
    have hpl : 0≤Real.log p := Real.log_nonneg (by linarith)
    have ha : c ≤ 1-(p:ℝ)^(-1+δ) := by
      dsimp [c]
      have h1 : (p:ℝ)^(-1+δ) ≤ (p:ℝ)^(-(1/2:ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      have h2 := Real.rpow_le_rpow_of_nonpos (by norm_num : (0:ℝ)<2) hp2 (by norm_num : -(1/2:ℝ)≤0)
      linarith
    have hv : 0 ≤ δ*Real.log p := mul_nonneg hδ hpl
    have hbase : 0 < 1-(p:ℝ)^(-1:ℝ) :=
      sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by norm_num))
    have H := exp_sub_one_le_mul_exp (δ*Real.log p)
    have he : Real.exp (δ*Real.log p) ≤ Real.exp 1 := Real.exp_le_exp.mpr (hscale p hp)
    have hd :
        (p:ℝ)^(-1+δ)-(p:ℝ)^(-1:ℝ) ≤ Real.exp 1 * δ * (Real.log p / p) := by
      rw [Real.rpow_add hp0,Real.rpow_neg_one,Real.rpow_def_of_pos hp0, mul_comm (Real.log p) δ]
      calc
        _ = (p:ℝ)⁻¹*(Real.exp (δ*Real.log p)-1) := by ring
        _ ≤ (p:ℝ)⁻¹*(δ*Real.log p*Real.exp (δ*Real.log p)) :=
          mul_le_mul_of_nonneg_left H (inv_nonneg.mpr hp0.le)
        _ ≤ (p:ℝ)⁻¹*(δ*Real.log p*Real.exp 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he hv) (inv_nonneg.mpr hp0.le)
        _ = _ := by ring
    have hnum : 0≤Real.exp 1 * δ * (Real.log p / p) := by positivity
    have hc0 : 0<1-(p:ℝ)^(-1+δ) := hc.trans_le ha
    have hddiv : (((p:ℝ)^(-1+δ)-(p:ℝ)^(-1:ℝ))/(1-(p:ℝ)^(-1+δ))) ≤ C*δ*(Real.log p / p) := by
      calc
        _ ≤ (Real.exp 1*δ*(Real.log p/p))/(1-(p:ℝ)^(-1+δ)) :=
          div_le_div_of_nonneg_right hd hc0.le
        _ ≤ (Real.exp 1*δ*(Real.log p/p))/c := div_le_div_of_nonneg_left hnum hc ha
        _ = _ := by dsimp [C]; ring
    have hr : (1-(p:ℝ)^(-1:ℝ))/(1-(p:ℝ)^(-1+δ)) ≤ Real.exp (C*δ*(Real.log p/p)) := by
      calc
        _ = 1+(((p:ℝ)^(-1+δ)-(p:ℝ)^(-1:ℝ))/(1-(p:ℝ)^(-1+δ))) := by
          field_simp
          <;> ring
        _ ≤ 1+C*δ*(Real.log p/p) := by linarith
        _ ≤ _ := by simpa [add_comm] using Real.add_one_le_exp (C*δ*(Real.log p/p))
    have hh := mul_le_mul_of_nonneg_left hr (inv_nonneg.mpr hbase.le)
    calc
      _ = (1-(p:ℝ)^(-1:ℝ))⁻¹*((1-(p:ℝ)^(-1:ℝ))/(1-(p:ℝ)^(-1+δ))) := by
        rw [← mul_div_assoc,inv_mul_cancel₀ hbase.ne',one_div]
      _ ≤ _ := hh

#print axioms tiltedProduct_le

open scoped Classical in
theorem smooth_harmonic_tail (s : Finset ℕ) (hs : ∀ p∈s, Nat.Prime p)
    {δ : ℝ} (hd : 0≤δ) (hd' : δ<1) {x : ℕ} (hx : 0<x) :
    tiltedProduct s (-1) -
      (∑ n∈(Finset.Icc 1 x).filter (Supported (fun p => p∈s)), (n : ℝ)^(-1:ℝ)) ≤
    (x : ℝ)^(-δ) * tiltedProduct s (-1+δ) := by
  classical
  let T := (Finset.Icc 1 x).filter (Supported (fun p => p∈s))
  let f : {n // n∈T} ↪ Nat.factoredNumbers s :=
    ⟨fun n => ⟨n.val, Nat.mem_factoredNumbers'.mpr (Finset.mem_filter.mp n.prop).2⟩,
      fun a b h => Subtype.ext (congrArg (fun u : Nat.factoredNumbers s => u.val) h)⟩
  let F := T.attach.map f
  let a (n : Nat.factoredNumbers s) := ((n : ℕ) : ℝ)^(-1:ℝ)
  let b (n : Nat.factoredNumbers s) := ((n : ℕ) : ℝ)^(-1+δ)
  have ha : HasSum a (tiltedProduct s (-1)) := finite_prime_series s hs (by norm_num)
  have hb : HasSum b (tiltedProduct s (-1+δ)) := finite_prime_series s hs (by linarith)
  have hs1 : (∑ n∈F,a n) = ∑ n∈T,(n:ℝ)^(-1:ℝ) := by
    change (∑ n∈T.attach.map f,a n) = _
    rw [Finset.sum_map]
    change (∑ n∈T.attach, ((n : ℕ):ℝ)^(-1:ℝ)) = _
    rw [Finset.sum_attach T (fun n : ℕ => (n:ℝ)^(-1:ℝ))]
  have he := ha.summable.sum_add_tsum_subtype_compl F
  rw [ha.tsum_eq,hs1] at he
  change tiltedProduct s (-1) - (∑ n∈T,(n:ℝ)^(-1:ℝ)) ≤ _
  rw [← he,add_sub_cancel_left]
  change (∑' n : {n : Nat.factoredNumbers s // n ∉ F},a n.val) ≤ _
  have hf {n : Nat.factoredNumbers s} (hn : n∉F) : x < n.val := by
    by_contra! h
    have hmem : n.val∈T := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨Nat.pos_of_ne_zero n.prop.1,h⟩,Nat.mem_factoredNumbers'.mp n.prop⟩
    exact hn (Finset.mem_map.mpr ⟨⟨n.val,hmem⟩,Finset.mem_attach _ _,Subtype.ext rfl⟩)
  have point (n : {n : Nat.factoredNumbers s // n ∉ F}) :
      a n.val ≤ (x:ℝ)^(-δ) * b n.val := by
    have hnpos : (0:ℝ)<(n.val.val : ℕ) := by exact_mod_cast Nat.pos_of_ne_zero n.val.prop.1
    have h1 : (n.val.val:ℝ)^(-δ) ≤ (x:ℝ)^(-δ) :=
      Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hx)
        (by exact_mod_cast (hf n.prop).le) (by linarith)
    dsimp [a,b]
    calc
      _ = (n.val.val:ℝ)^(-δ)*(n.val.val:ℝ)^(-1+δ) := by
        rw [← Real.rpow_add hnpos,show -δ+(-1+δ)=(-1:ℝ) by ring]
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 (by positivity)
  have hsa : Summable (fun n : {n : Nat.factoredNumbers s // n ∉ F} => a n.val) :=
    ha.summable.comp_injective Subtype.val_injective
  have hsb : Summable (fun n : {n : Nat.factoredNumbers s // n ∉ F} => b n.val) :=
    hb.summable.comp_injective Subtype.val_injective
  refine (hsa.tsum_le_tsum point (hsb.mul_left _)).trans ?_
  rw [hsb.tsum_mul_left,← hb.tsum_eq]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← hb.summable.sum_add_tsum_subtype_compl F]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun n _ => by dsimp [b]; positivity)

#print axioms smooth_harmonic_tail
end BalancedPrimeMass
