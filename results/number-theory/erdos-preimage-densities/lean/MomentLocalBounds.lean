import MomentLocalSeries

open scoped BigOperators
namespace ErdosMultiplicity
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1500000

theorem range_localWeight (m : ℕ) :
    (∑ c∈Finset.range m, (localMomentWeight (fromChoice c):ℝ)) = (m:ℝ)^2 := by
  rw [←Fin.sum_univ_eq_sum_range]
  exact_mod_cast sum_localMomentWeight m

theorem eulerFactor_nonneg (L u p k : ℕ) : 0≤eulerFactor L u p k := by
  unfold eulerFactor
  split <;> positivity

theorem local_sum_unrestricted (L u p m : ℕ) (hp : 2≤p) (hm : 1≤m)
    (hb : L.factorization p=0) :
    (∑ c : Fin m, eulerFactor L u p (fromChoice c.1)) ≤ 1+12/(p:ℝ)^2 := by
  let f (c : ℕ) := eulerFactor L u p (fromChoice c)
  have he (c : ℕ) : f c = (localMomentWeight (fromChoice c):ℝ)/(p:ℝ)^(fromChoice c) := by
    simp [f,eulerFactor,hb]
  have h0 : f 0=1 := by rw [he]; norm_num [fromChoice,localMomentWeight]
  have ht (t : ℕ) : f (1+t) = (2*((t:ℝ)+2)-1)/(p:ℝ)^(t+2) := by
    rw [he]
    simp only [fromChoice,show 1+t≠0 by omega,if_false,localMomentWeight,
      Nat.add_one_ne_zero]
    rw [Nat.cast_sub (by omega : 1≤2*(1+t+1))]
    push_cast
    rw [show 1+t+1=t+2 by omega]
    ring
  change (∑ c : Fin m, f c.1)≤_
  rw [Fin.sum_univ_eq_sum_range]
  nth_rw 1 [show m=1+(m-1) by omega]
  rw [Finset.sum_range_add]
  simp only [Finset.sum_range_one,h0,ht,add_le_add_iff_left]
  exact unrestricted_local_tail_le (m-1) p (by exact_mod_cast hp)

theorem local_sum_conditioned (L u p m : ℕ) (hp : 2≤p)
    (hb : 1≤L.factorization p) (hm : L.factorization p≤m) :
    (∑ c : Fin m, eulerFactor L u p (fromChoice c.1)) ≤
      (L.factorization p:ℝ)^2+4*(2*(L.factorization p:ℝ)+1)/(p:ℝ) := by
  let b := L.factorization p
  let f (c : ℕ) := eulerFactor L u p (fromChoice c)
  have hs : (∑ c∈Finset.range b, f c) ≤ (b:ℝ)^2 := by
    rw [←range_localWeight b]
    apply Finset.sum_le_sum
    intro c hc
    have H : c<b := Finset.mem_range.mp hc
    have H' : fromChoice c≤b := by unfold fromChoice; split <;> omega
    unfold f eulerFactor
    change (if _ then (localMomentWeight (fromChoice c):ℝ)/(p:ℝ)^(fromChoice c-b) else 0)≤_
    rw [Nat.sub_eq_zero_of_le H',pow_zero,div_one]
    split
    · exact le_rfl
    · positivity
  have ht (t : ℕ) : f (b+t) ≤ (2*((b:ℝ)+(t:ℝ)+1)-1)/(p:ℝ)^(t+1) := by
    have hb' : 1≤b := hb
    have hbt : fromChoice (b+t)=b+t+1 := by simp only [fromChoice, if_neg (show b+t≠0 by omega)]
    unfold f eulerFactor
    change (if _ then (localMomentWeight (fromChoice (b+t)):ℝ)/(p:ℝ)^(fromChoice (b+t)-b) else 0)≤_
    rw [hbt,show b+t+1-b=t+1 by omega]
    simp only [localMomentWeight,Nat.add_one_ne_zero,if_false]
    rw [Nat.cast_sub (by omega : 1≤2*(b+t+1))]
    push_cast
    split
    · exact le_rfl
    · have hbn : (1:ℝ)≤b := by exact_mod_cast hb'
      have htn : (0:ℝ)≤t := by positivity
      exact div_nonneg (by linarith) (by positivity)
  have hst : (∑ t∈Finset.range (m-b), f (b+t)) ≤ 4*(2*(b:ℝ)+1)/(p:ℝ) :=
    (Finset.sum_le_sum (fun t _ => ht t)).trans
      (conditional_local_tail_le (m-b) b p (by exact_mod_cast hp) hb)
  change (∑ c : Fin m, f c.1)≤_
  rw [Fin.sum_univ_eq_sum_range]
  nth_rw 1 [show m=b+(m-b) by
    have : b≤m := hm
    omega]
  rw [Finset.sum_range_add]
  exact add_le_add hs hst

theorem local_sum_residue_small (L u p m : ℕ) (hu : 0<u)
    (hb : u.factorization p<L.factorization p) (hm : L.factorization p≤m) :
    (∑ c : Fin m, eulerFactor L u p (fromChoice c.1)) =
      ((max 1 (u.factorization p):ℕ):ℝ)^2 := by
  let v := u.factorization p
  let b := L.factorization p
  let s := max 1 v
  let f (c : ℕ) := eulerFactor L u p (fromChoice c)
  have he (c : ℕ) : f c = if c<s then (localMomentWeight (fromChoice c):ℝ) else 0 := by
    have H₁ : min b (fromChoice c)≤v ↔ fromChoice c≤v := by
      constructor
      · intro H
        rcases min_choice b (fromChoice c) with H'|H'
        · rw [H'] at H
          exact (not_le_of_gt hb H).elim
        · rwa [H'] at H
      · exact fun H => (min_le_right _ _).trans H
    have H₂ : fromChoice c≤v ↔ c<s := by
      by_cases hc : c=0
      · simp [hc,s,fromChoice]
      · simp only [s,fromChoice,if_neg hc]
        omega
    unfold f eulerFactor
    simp only [hu.ne',false_or]
    change (if min b (fromChoice c)≤v then
      (localMomentWeight (fromChoice c):ℝ)/(p:ℝ)^(fromChoice c-b) else 0)=_
    simp only [H₁,H₂]
    by_cases h : c<s
    · have h₀ : fromChoice c≤b := (H₂.mpr h).trans (Nat.le_of_lt hb)
      simp [h,Nat.sub_eq_zero_of_le h₀]
    · simp [h]
  change (∑ c : Fin m, f c.1)=(s:ℝ)^2
  rw [Fin.sum_univ_eq_sum_range]
  have hsm : s≤m := by
    have h₁ : v<b := hb
    have h₂ : b≤m := hm
    dsimp [s];omega
  nth_rw 1 [show m=s+(m-s) by omega]
  rw [Finset.sum_range_add]
  have hTail : (∑ t∈Finset.range (m-s), f (s+t))=0 := by
    apply Finset.sum_eq_zero
    intro t _
    rw [he,if_neg (by omega)]
  rw [hTail,add_zero,←range_localWeight s]
  apply Finset.sum_congr rfl
  intro t ht
  rw [he,if_pos (Finset.mem_range.mp ht)]

theorem eulerFactor_small_forced (L a j p k : ℕ) (hp : p.Prime)
    (ha : p^(L.factorization p)∣a) :
    eulerFactor L (a-j+(j-a)) p k = eulerFactor L j p k := by
  let e := min (L.factorization p) k
  have E (u : ℕ) : (u=0 ∨ e≤u.factorization p) ↔ p^e∣u := by
    by_cases hz : u=0
    · simp [hz]
    · simpa only [hz,false_or] using (hp.pow_dvd_iff_le_factorization hz (k:=e)).symm
  have had : p^e∣a := (pow_dvd_pow p (min_le_left _ _)).trans ha
  have ham := Nat.modEq_zero_iff_dvd.mpr had
  have he : p^e∣a-j+(j-a) ↔ p^e∣j := by
    rw [←modEq_iff_dvd_gap,←Nat.modEq_zero_iff_dvd]
    exact ⟨fun h=>h.symm.trans ham,fun h=>ham.trans h.symm⟩
  unfold eulerFactor
  change (if a-j+(j-a)=0 ∨ e≤(a-j+(j-a)).factorization p then _ else _) =
    (if j=0 ∨ e≤j.factorization p then _ else _)
  simp only [E,he]

theorem local_sum_small_forced (L a j p m : ℕ) (hp : p.Prime) (hj : 0<j)
    (hb : 1≤L.factorization p) (hm : L.factorization p≤m)
    (ha : p^(L.factorization p)∣a) :
    (∑ c : Fin m, eulerFactor L (a-j+(j-a)) p (fromChoice c.1)) ≤
      ((max 1 (j.factorization p):ℕ):ℝ)^2 *
        (if p∣j then (1:ℝ)+12/p else 1) := by
  simp_rw [eulerFactor_small_forced L a j p _ hp ha]
  let b := L.factorization p
  let v := j.factorization p
  have hp0 : (0:ℝ)<p := by exact_mod_cast hp.pos
  rcases lt_or_ge v b with H | H
  · rw [local_sum_residue_small L j p m hj H hm]
    apply le_mul_of_one_le_right (by positivity)
    split <;> (try exact le_rfl)
    simp only [le_add_iff_nonneg_right]
    positivity
  · have hv : 1≤v := hb.trans H
    have hpd : p∣j := by
      exact (pow_one p ▸ (hp.pow_dvd_iff_le_factorization hj.ne').mpr hv)
    rw [if_pos hpd,max_eq_right hv]
    have K := local_sum_conditioned L j p m hp.two_le hb hm
    have H' : (b:ℝ)≤v := by exact_mod_cast H
    have hb' : (1:ℝ)≤b := by exact_mod_cast hb
    have hv' : (1:ℝ)≤v := by exact_mod_cast hv
    apply K.trans
    have h₁ : (b:ℝ)^2 ≤ (v:ℝ)^2 := by nlinarith
    have h₂ : 4*(2*(b:ℝ)+1)≤12*(v:ℝ)^2 := by nlinarith
    calc
      _ ≤ (v:ℝ)^2+(12*(v:ℝ)^2)/(p:ℝ) :=
        add_le_add h₁ (div_le_div_of_nonneg_right h₂ hp0.le)
      _ = _ := by ring

#print axioms local_sum_unrestricted
#print axioms local_sum_conditioned
#print axioms local_sum_residue_small
#print axioms local_sum_small_forced
end ErdosMultiplicity
