import LLT
open scoped BigOperators ENNReal NNReal Topology
open Filter Set Function Finset
namespace Janson
noncomputable section

def GoodRec {P : ℕ→DLaw ℕ} {K : ℝ} (hK : 0<K) (g B : ℕ) (e : ℕ→ℝ) (n : ℕ) : Set (Fin n→ℕ) :=
  {z | revealedCount z≤B ∧ (revealedSum z:ℝ)≤e n*Real.sqrt n ∧ g∣revealedSum z}

theorem count_le_n {n : ℕ} (z : Fin n→ℕ) : revealedCount z≤n := by have H := counts_add z; omega

theorem rec_lattice {P : ℕ→DLaw ℕ} {p : DLaw ℕ} {g : ℕ} (R : RegularRows P p g)
    {K : ℝ} (hK : 0<K) (n : ℕ) (z : Fin n→ℕ) (hz : recRows P K hK n z≠0) :
    g∣revealedSum z := by
  let s := splitRows P K hK n
  unfold revealedSum
  apply Finset.dvd_sum
  intro i hi
  cases hzi : z i with
  | zero => simp
  | succ k =>
    rw [Nat.succ_sub_one]
    apply R.row_lattice n k
    intro hp0
    have H := revelation_high_le s k
    rw [hp0] at H
    have H0 : ae K n*s.high k=0 := le_zero_iff.mp H
    apply hz
    change iidMass (recLaw (ae K n) (ae_lt_one hK n).le s.high) z=0
    unfold iidMass
    rw [← prod_erase_mul _ _ (Finset.mem_univ i),hzi]
    change (∏ i' ∈ univ.erase i,recLaw (ae K n) (ae_lt_one hK n).le s.high (z i'))*(ae K n*s.high k)=0
    rw [H0,mul_zero]

theorem good_prob_bound {P : ℕ→DLaw ℕ} {p : DLaw ℕ} {g : ℕ} (R : RegularRows P p g)
    {K : ℝ} (hK : 0<K) (n B : ℕ) (e : ℕ→ℝ) :
    (recRows P K hK n).prob (GoodRec (P:=P) hK g B e n)ᶜ≤
      ENNReal.ofReal (K/(B+1))+badW (P:=P) hK n (e n) := by
  let Q := recRows P K hK n
  let bad1 := {z : Fin n→ℕ|B<revealedCount z}
  let bad2 := {z : Fin n→ℕ|e n*Real.sqrt n<(revealedSum z:ℝ)}
  let bad3 := {z : Fin n→ℕ|¬g∣revealedSum z}
  have H0 : Q.prob bad3=0 := prob_zero_of_point_zero _ _ (fun z hz=>by
    by_contra hn
    exact hz (rec_lattice R hK n z hn))
  have E : (GoodRec (P:=P) hK g B e n)ᶜ=bad1∪(bad2∪bad3) := by
    ext z
    unfold GoodRec bad1 bad2 bad3
    simp only [Set.mem_compl_iff,Set.mem_setOf_eq,Set.mem_union]
    by_cases h1 : revealedCount z≤B <;> by_cases h2 : (revealedSum z:ℝ)≤e n*Real.sqrt n <;> by_cases h3:g∣revealedSum z <;> simp [h1,h2,h3,lt_of_not_ge]
  rw [E]
  apply le_trans (prob_union Q _ _)
  have H := (prob_union Q bad2 bad3).trans (by rw [H0,add_zero])
  exact add_le_add (badL_bound P hK n B) H

theorem sqrt_le_nat {n : ℕ} (hn : 0<n) : Real.sqrt n≤(n:ℝ) := by
  have Hn : (1:ℝ)≤n := by exact_mod_cast hn
  have H := Real.sq_sqrt (show (0:ℝ)≤n by positivity)
  have H' := Real.sqrt_nonneg (n:ℝ)
  nlinarith [mul_le_mul_of_nonneg_right Hn (show (0:ℝ)≤n by positivity)]

theorem good_sum_le {P : ℕ→DLaw ℕ} {K : ℝ} (hK : 0<K) (g B : ℕ)
    (e : ℕ→ℝ) (he : Tendsto e atTop (𝓝 0)) (m : ℕ→ℕ)
    {den : ℝ} (hd : 0<den) (hm : Tendsto (fun n=>(m n:ℝ)/(n:ℝ)) atTop (𝓝 den)) :
    ∀ᶠ n in atTop,∀ z∈GoodRec (P:=P) hK g B e n,revealedSum z≤m n := by
  filter_upwards [hm.eventually (lt_mem_nhds (half_lt_self hd)),he.eventually (gt_mem_nhds (half_pos hd)),
    eventually_gt_atTop (0:ℕ)] with n hm' he' hn
  intro z hz
  have Hn : (0:ℝ)<n := by exact_mod_cast hn
  have Hm : den/2*(n:ℝ)<m n := (lt_div_iff₀ Hn).mp hm'
  have H := hz.2.1
  have Hb := mul_le_mul_of_nonneg_right he'.le (Real.sqrt_nonneg (n:ℝ))
  have Hb' := mul_le_mul_of_nonneg_left (sqrt_le_nat hn) (half_pos hd).le
  exact_mod_cast (show (revealedSum z:ℝ)≤m n from H.trans (Hb.trans (Hb'.trans Hm.le)))

def winRec (P : ℕ→DLaw ℕ) (K : ℝ) (hK : 0<K) (m : ℕ→ℕ) (B : ℕ) (e : ℕ→ℝ) (n : ℕ) : ℝ :=
  |centralOffset (lowRows P K hK) m n|+(B:ℝ)*meanR (lowRows P K hK n)/Real.sqrt n+e n

theorem winRec_zero {P : ℕ→DLaw ℕ} {p : DLaw ℕ} {g : ℕ} (R : RegularRows P p g)
    {K : ℝ} (hK : 0<K) (m : ℕ→ℕ) (hc : Tendsto (centralOffset P m) atTop (𝓝 0))
    (B : ℕ) (e : ℕ→ℝ) (he : Tendsto e atTop (𝓝 0)) :
    Tendsto (winRec P K hK m B e) atTop (𝓝 0) := by
  have H := (continuous_abs.tendsto (0:ℝ)).comp (low_baseline_central R hK m hc)
  have H' := H.add (low_scaled_bound R hK B)
  unfold winRec
  simpa [Function.comp_def] using H'.add he

theorem good_offset_bound {P : ℕ→DLaw ℕ} {K : ℝ} (hK : 0<K) (g B : ℕ) (e : ℕ→ℝ) (m : ℕ→ℕ)
    (n : ℕ) (hn : 0<n) (z : Fin n→ℕ) (hz : z∈GoodRec (P:=P) hK g B e n)
    (hw : revealedSum z≤m n) :
    |recOffset P K hK n (revealedCount z) (m n-revealedSum z)|≤winRec P K hK m B e n := by
  let μ := meanR (lowRows P K hK n)
  have μ0 : 0≤μ := ENNReal.toReal_nonneg
  have hs : 0<Real.sqrt (n:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have hL : revealedCount z≤n := count_le_n z
  have E : recOffset P K hK n (revealedCount z) (m n-revealedSum z)=
    centralOffset (lowRows P K hK) m n+(((revealedCount z:ℝ)*μ-(revealedSum z:ℝ))/Real.sqrt n) := by
      unfold recOffset centralOffset
      rw [Nat.cast_sub hw,Nat.cast_sub hL]
      dsimp [μ]
      ring
  have Hb : ((revealedCount z:ℝ)*μ-(revealedSum z:ℝ))/Real.sqrt n≤(B:ℝ)*μ/Real.sqrt n+e n := by
    have H : (revealedCount z:ℝ)≤B := by exact_mod_cast hz.1
    have E' : (revealedCount z:ℝ)*μ≤(B:ℝ)*μ := mul_le_mul_of_nonneg_right H μ0
    have H0 : 0≤(revealedSum z:ℝ) := by positivity
    have H1 : 0≤e n := by
      have Hn := H0.trans hz.2.1
      rw [mul_comm] at Hn
      exact nonneg_of_mul_nonneg_right Hn hs
    apply (div_le_iff₀ hs).mpr
    rw [add_mul,div_mul_cancel₀ _ hs.ne']
    nlinarith [mul_nonneg H1 hs.le]
  have Hb' : -((B:ℝ)*μ/Real.sqrt n+e n)≤((revealedCount z:ℝ)*μ-(revealedSum z:ℝ))/Real.sqrt n := by
    apply (le_div_iff₀ hs).mpr
    rw [neg_mul,add_mul,div_mul_cancel₀ _ hs.ne']
    have H0 : 0≤(revealedCount z:ℝ)*μ := mul_nonneg (by positivity) μ0
    have H1 : 0≤(B:ℝ)*μ := mul_nonneg (by positivity) μ0
    linarith [hz.2.1]
  rw [E]
  calc
    _ ≤ |centralOffset (lowRows P K hK) m n|+|((revealedCount z:ℝ)*μ-(revealedSum z:ℝ))/Real.sqrt n| := abs_add_le _ _
    _ ≤ |centralOffset (lowRows P K hK) m n|+((B:ℝ)*μ/Real.sqrt n+e n) :=
      add_le_add_right (abs_le.mpr ⟨Hb',Hb⟩) _
    _ = _ := by unfold winRec μ; ring

end
end Janson

