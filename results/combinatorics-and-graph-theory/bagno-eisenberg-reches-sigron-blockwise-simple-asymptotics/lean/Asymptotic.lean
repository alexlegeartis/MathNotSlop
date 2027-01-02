import Normalize
import ErrorBounds
import Shift
import WBridge
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
open Filter
open scoped Topology
namespace Blockwise
open BlockEval
noncomputable section
def c : ℝ := Real.exp (-2)
/-- AAK (2003), p2 simple counts and Theorem 5 p9. This states the
    asymptotic for actual simple permutations, not the blockwise class. -/
structure SimpleInput : Prop where
  s4 : sc 4=2
  s5 : sc 5=6
  s6 : sc 6=46
  asympt : ∃ C : ℝ, 0≤C ∧ ∃ N : ℕ, ∀ n : ℕ, N≤n →
    |sProb n-c*q (n:ℝ)| ≤ C*(1/(n:ℝ))^3
lemma norm_reduction (I : RootInput) (A : SimpleInput) (n : ℕ) (hn : 24≤n) :
    0≤rProb n-(sixCount n:ℝ)/n.factorial ∧
    rProb n-(sixCount n:ℝ)/n.factorial≤2500000000/(n:ℝ)^5 := by
  obtain ⟨hl,hu⟩ := reduction I (by omega : 20≤n) A.s4 A.s5 A.s6
  have P : (0:ℝ)<n.factorial := by exact_mod_cast Nat.factorial_pos n
  have H := error_bound n hn
  have h1 : (sixCount n:ℝ)/n.factorial≤rProb n :=
    div_le_div_of_nonneg_right (by exact_mod_cast hl) P.le
  have h2 : rProb n ≤ ((sixCount n:ℝ)+((errorSet n).card:ℝ))/n.factorial :=
    div_le_div_of_nonneg_right (by exact_mod_cast hu) P.le
  rw [add_div] at h2
  change rProb n ≤ (sixCount n:ℝ)/n.factorial+normCount n (errorSet n) at h2
  exact ⟨sub_nonneg.mpr h1,by linarith⟩
lemma r_nonneg (n : ℕ) : 0≤rProb n := by unfold rProb; positivity
lemma power_down {x : ℝ} (hx : 1≤x) :
    (1/x)^5≤(1/x)^2 :=
  pow_le_pow_of_le_one (by positivity) ((div_le_one (by linarith)).2 hx) (by decide)
lemma bootstrap (I : RootInput) (A : SimpleInput) (n : ℕ) (hn : 24≤n) :
    rProb n ≤ 2500003000/(n:ℝ)^2 := by
  have H := (norm_reduction I A n hn).2
  have J := (six_normalized n hn).2
  have N : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
  have q := power_down N
  simp only [one_div_pow] at q
  have E := mul_le_mul_of_nonneg_left q (by norm_num : (0:ℝ)≤2500000000)
  rw [mul_one_div,mul_one_div] at E
  simp only [div_eq_mul_inv] at H J E ⊢
  linarith
lemma shift_bound (f : ℕ→ℝ) (c0 A : ℝ) (n d p k : ℕ)
    (hn : 24≤n) (hd : d≤6) (hk : k≤3) (hkp : k≤p) (hA : 0≤A)
    (x : ℝ)
    (H : |f (n-d)-c0*q ((n-d:ℕ):ℝ)| ≤ A*(1/((n-d:ℕ):ℝ))^p)
    (Q : |qd d (1/(n:ℝ))-x|≤100*(1/(n:ℝ))^k) :
    |f (n-d)-c0*x| ≤ (8*A+100*|c0|)*(1/(n:ℝ))^k := by
  have N : (0:ℝ)<(n-d:ℕ) := by exact_mod_cast (show 0<n-d by omega)
  have N1 : (1:ℝ)≤(n-d:ℕ) := by exact_mod_cast (show 1≤n-d by omega)
  have L := H.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (by positivity) ((div_le_one N).mpr N1) hkp) hA)
  have L' := L.trans (mul_le_mul_of_nonneg_left (shift_error n d k (by omega) hd) hA)
  have K : (2:ℝ)^k≤8 := by
    exact (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hk).trans_eq (by norm_num)
  have L'' : |f (n-d)-c0*q ((n-d:ℕ):ℝ)|≤8*A*(1/(n:ℝ))^k :=
    L'.trans (by calc _ = (2^k*A)*(1/(n:ℝ))^k := by ring
                       _ ≤ _ := by gcongr)
  have eq := shifted_eq n d (by omega) hd
  calc
    _ = |(f (n-d)-c0*q ((n-d:ℕ):ℝ))+c0*(qd d (1/(n:ℝ))-x)| := by rw [←eq]; ring_nf
    _ ≤ |f (n-d)-c0*q ((n-d:ℕ):ℝ)|+|c0*(qd d (1/(n:ℝ))-x)| := abs_add_le _ _
    _ ≤ 8*A*(1/(n:ℝ))^k+|c0| * (100*(1/(n:ℝ))^k) := by
      rw [abs_mul]
      exact add_le_add L'' (mul_le_mul_of_nonneg_left Q (abs_nonneg _))
    _ = _ := by ring
lemma w_base (I : RootInput) (A : SimpleInput) (C : ℝ) (hC : 0≤C) (m : ℕ) (hm : 24≤m)
    (hs : |sProb m-c*q (m:ℝ)|≤C*(1/(m:ℝ))^3) :
    |wProb m-c*q (m:ℝ)| ≤ (C+2500003000)*(1/(m:ℝ))^2 := by
  have h1 := wc_error I m (by omega) (c*q (m:ℝ)) (C*(1/(m:ℝ))^3) (2500003000/(m:ℝ)^2) hs (bootstrap I A m hm)
  change |wProb m-c*q (m:ℝ)|≤C*(1/(m:ℝ))^3+2500003000/(m:ℝ)^2 at h1
  have N : (0:ℝ)<m := by exact_mod_cast (show 0<m by omega)
  have N1 : (1:ℝ)≤m := by exact_mod_cast (show 1≤m by omega)
  have T := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one
      (by positivity : 0≤1/(m:ℝ)) ((div_le_one N).mpr N1) (by decide : 2≤3)) hC
  refine h1.trans ?_
  rw [add_mul]
  simp only [div_eq_mul_inv,one_mul,←inv_pow] at T ⊢
  gcongr

theorem three_terms (I : RootInput) (A : SimpleInput) :
    ∃ C : ℝ, 0≤C ∧ ∃ N : ℕ, ∀ n : ℕ, N≤n →
      |rProb n-c*(2/(n:ℝ)^2+6/(n:ℝ)^3+34/(n:ℝ)^4)| ≤ C/(n:ℝ)^5 := by
  obtain ⟨C,hC,N,hA⟩ := A.asympt
  let D : ℝ := C+2500003000
  let E : ℝ := 8*D+100*|c|
  have hD : 0≤D := by dsimp [D]; linarith
  obtain ⟨K,hK⟩ := BlockEval.six c E
  refine ⟨max K 0+2500000000,by positivity,max (N+6) 30,?_⟩
  intro n hn
  have hn1 : N+6≤n := (le_max_left _ _).trans hn
  have hn2 : 30≤n := (le_max_right _ _).trans hn
  have Npos : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  let t : ℝ := 1/(n:ℝ)
  have ht : 0<t := by positivity
  have hu : t≤1/16 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (show 16≤n by omega))
  have hs (d : ℕ) (hd : d≤6) : |sProb (n-d)-c*q ((n-d:ℕ):ℝ)|≤D*(1/((n-d:ℕ):ℝ))^3 :=
    (hA _ (by omega)).trans (mul_le_mul_of_nonneg_right (by dsimp [D]; linarith) (by positivity))
  have hw (d : ℕ) (hd : d≤6) : |wProb (n-d)-c*q ((n-d:ℕ):ℝ)|≤D*(1/((n-d:ℕ):ℝ))^2 :=
    w_base I A C hC (n-d) (by omega) (hA _ (by omega))
  have e1 := shift_bound sProb c D n 3 3 3 (by omega) (by decide) (by decide) (by decide) hD
    (1-4*t-10*t^2) (hs 3 (by decide)) (shift3_3 t ht hu)
  have e2 := shift_bound sProb c D n 4 3 2 (by omega) (by decide) (by decide) (by decide) hD
    (1-4*t) (hs 4 (by decide)) (shift4_2 t ht hu)
  have e3 := shift_bound sProb c D n 5 3 1 (by omega) (by decide) (by decide) (by decide) hD
    1 (hs 5 (by decide)) (shift5_1 t ht hu)
  have e4 := shift_bound sProb c D n 6 3 1 (by omega) (by decide) (by decide) (by decide) hD
    1 (hs 6 (by decide)) (shift6_1 t ht hu)
  have e5 := shift_bound wProb c D n 3 2 2 (by omega) (by decide) (by decide) (by decide) hD
    (1-4*t) (hw 3 (by decide)) (shift3_2 t ht hu)
  have e6 := shift_bound wProb c D n 4 2 1 (by omega) (by decide) (by decide) (by decide) hD
    1 (hw 4 (by decide)) (shift4_1 t ht hu)
  have H := hK t (sProb (n-3)) (sProb (n-4)) (sProb (n-5)) (sProb (n-6))
     (wProb (n-3)) (wProb (n-4)) ht hu e1 e2 e3 e4 e5 e6
  have norm := (six_normalized n (by omega)).1
  change (sixCount n:ℝ)/n.factorial = a1 t*sProb (n-3)+a2 t*sProb (n-4)+a3 t*sProb (n-5)+a4 t*sProb (n-6)+a5 t*wProb (n-3)+a6 t*wProb (n-4) at norm
  rw [←norm] at H
  have red := norm_reduction I A n (by omega)
  have R : |rProb n-(sixCount n:ℝ)/n.factorial|≤2500000000/(n:ℝ)^5 := by
    rw [abs_of_nonneg red.1]
    exact red.2
  have F : c*(2*t^2+6*t^3+34*t^4)=c*(2/(n:ℝ)^2+6/(n:ℝ)^3+34/(n:ℝ)^4) := by
    simp only [t,div_eq_mul_inv,one_mul,←inv_pow]
  rw [F] at H
  have Hp : t^5=1/(n:ℝ)^5 := by simp [t,one_div_pow]
  rw [Hp,mul_one_div] at H
  calc
    _ = |(rProb n-(sixCount n:ℝ)/n.factorial)+((sixCount n:ℝ)/n.factorial-c*(2/(n:ℝ)^2+6/(n:ℝ)^3+34/(n:ℝ)^4))| := by ring_nf
    _ ≤ _ := abs_add_le _ _
    _ ≤ 2500000000/(n:ℝ)^5+K/(n:ℝ)^5 := add_le_add R H
    _ ≤ (max K 0+2500000000)/(n:ℝ)^5 := by
      rw [add_div,add_comm]
      exact add_le_add_left (div_le_div_of_nonneg_right (le_max_left K 0) (by positivity)) _

theorem conjecture_7_1 (I : RootInput) (A : SimpleInput) :
    Tendsto rProb atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => ((n:ℝ)⁻¹)) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have H : Tendsto (fun n : ℕ => (2500003000:ℝ)*((n:ℝ)⁻¹)^2) atTop (𝓝 (2500003000*(0:ℝ)^2)) :=
    tendsto_const_nhds.mul (h.pow 2)
  have bound : Tendsto (fun n : ℕ => 2500003000/(n:ℝ)^2) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv,←inv_pow] using
      (H : Tendsto (fun n : ℕ => (2500003000:ℝ)*((n:ℝ)⁻¹)^2) atTop (𝓝 (2500003000*(0:ℝ)^2)))
  exact squeeze_zero' (Eventually.of_forall r_nonneg)
    (eventually_atTop.mpr ⟨24,fun n hn=>bootstrap I A n hn⟩) bound
end
end Blockwise
