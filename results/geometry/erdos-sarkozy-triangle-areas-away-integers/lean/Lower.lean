import UpperBridge
import FiniteConstruct
import Invert
import PrimeChoice
namespace TriangleArea
open Set Filter Topology
noncomputable section
/-- Fixed prime version of the finite superlogarithmic lower bound, with no
    external theorem about triangle extremal functions assumed. -/
theorem lower_witness_fixed (p : ℕ) [Fact p.Prime] (hp:7≤p) (hp4:p%4=3)
    {e:ℝ} (he:0<e) (ht:e<((p:ℝ)-3)/(2*p)) :
    ∃ c:ℝ,0<c ∧ ∀ᶠ N:ℝ in atTop, ∃ n:ℕ,Witness e N n ∧
      c*(Real.log N/Real.log (Real.log N))^(Real.log p/Real.log (((p+1)/2:ℕ):ℝ))≤(n:ℝ) := by
  let s : ℕ := (p+1)/2
  have hp' : (7:ℝ)≤p := by exact_mod_cast hp
  have hsp : 1<s := by dsimp [s]; omega
  have hδ : 0<((p:ℝ)-3)/(2*p)-e := by linarith
  obtain ⟨L,hL,hgap⟩ := AreaScale.chooseL (p:ℝ) (((p:ℝ)-3)/(2*p)-e) hp' hδ
  obtain ⟨C,hC,hR⟩ := AreaScale.radiusB (p:ℝ) (L:ℝ) s hp' (by exact_mod_cast hL) hsp.le
  obtain ⟨c,hc,h⟩ := AreaScale.invert (p:=(p:ℝ)) (s:=(s:ℝ)) (C:=C) (by linarith)
    (by exact_mod_cast hsp) hC
  refine ⟨c,hc,?_⟩
  filter_upwards [h] with N hN
  obtain ⟨m,hm,hm0,hM,hsize⟩ := hN
  have HW := finite_at_radius p m L hp hp4 hm hL he ht hgap
  have R := hR m hm0
  have R' : (((p*(L*s^m+1):ℕ):ℝ)^(s^m))+4≤Real.exp (C*m*(s:ℝ)^m) := by
    push_cast
    exact R
  change Witness e ((((p*(L*s^m+1):ℕ):ℝ)^(s^m))+4) (p^m) at HW
  have M := witness_mono (R'.trans hM) HW
  exact ⟨p^m,M,by push_cast; exact hsize⟩
lemma gamma_gt_one {p:ℕ} (hp:7≤p) :
    1<Real.log (p:ℝ)/Real.log (((p+1)/2:ℕ):ℝ) := by
  have hs : 1<(p+1)/2 := by omega
  have hp' : (1:ℝ)<(((p+1)/2:ℕ):ℝ) := by exact_mod_cast hs
  have hsp : (p+1)/2<p := by omega
  have hsp' : (((p+1)/2:ℕ):ℝ)<(p:ℝ) := by exact_mod_cast hsp
  rw [lt_div_iff₀ (Real.log_pos hp'),one_mul]
  exact Real.log_lt_log (by linarith) hsp'
theorem superlog_witness {e:ℝ} (he:0<e) (ht:e<1/2) :
    ∃ γ c:ℝ,1<γ ∧ 0<c ∧ ∀ᶠ N:ℝ in atTop, ∃ n:ℕ,Witness e N n ∧
      c*(Real.log N/Real.log (Real.log N))^γ≤(n:ℝ) := by
  obtain ⟨p,hp,h7,h4,he'⟩ := AreaScale.choose_prime ht
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨c,hc,h⟩ := lower_witness_fixed p h7 h4 he he'
  exact ⟨_,c,gamma_gt_one h7,hc,h⟩
lemma gamma_seven_gt : (7/5:ℝ)<Real.log 7/Real.log 4 := by
  have H := Real.log_lt_log (by positivity : 0<(4:ℝ)^7) (show (4:ℝ)^7 < (7:ℝ)^5 by norm_num)
  rw [Real.log_pow,Real.log_pow] at H
  norm_num at H
  rw [lt_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<4))]
  linarith
theorem seven_witness {e:ℝ} (he:0<e) (ht:e<2/7) :
    ∃ c:ℝ,0<c ∧ ∀ᶠ N:ℝ in atTop, ∃ n:ℕ,Witness e N n ∧
      c*(Real.log N/Real.log (Real.log N))^(Real.log 7/Real.log 4)≤(n:ℝ) := by
  letI : Fact (Nat.Prime 7) := ⟨by decide⟩
  have ht' : e<((7:ℝ)-3)/(2*7) := by norm_num at *; linarith
  simpa using lower_witness_fixed 7 (by decide) (by decide) he ht'
end
end TriangleArea
