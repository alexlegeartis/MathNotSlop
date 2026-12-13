import PositiveCutFinal
import PositiveTransfer

open scoped BigOperators
open Filter Topology
namespace ErdosMultiplicity
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1500000

theorem eventual_positive_cut (k : ℕ) (hk : 0<k) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ D : ℕ in atTop, c ≤ cutDensity D k := by
  classical
  obtain ⟨u,huc,hu⟩ := finite_primes_above 1 (k-1)
  let f (j : ℕ) : ℝ := ((j:ℝ)+1)^2+4*((j:ℝ)+1)+2
  let C := Real.exp 12 * (112:ℝ)^64 * ∏ j∈u, f j
  have hC : 0≤C := by
    unfold C
    apply mul_nonneg (by positivity)
    exact Finset.prod_nonneg (fun _ _ => by unfold f; positivity)
  obtain ⟨H₀,hH₀⟩ := exists_nat_gt ((4*C)^2)
  let H := max (max 1 H₀) (u.sup id)
  have hH : 0<H := by dsimp [H]; omega
  have huH (j : ℕ) (hj : j∈u) : j≤H := by
    exact (Finset.le_sup (f:=id) hj).trans (le_max_right _ _)
  have hSH : 4*C≤Real.sqrt H := by
    apply Real.le_sqrt_of_sq_le
    exact hH₀.le.trans (by exact_mod_cast (show H₀≤H by dsimp [H]; omega))
  let P := 4*H
  have hP : 0<P := by dsimp [P]; omega
  have hPH : H≤P := by dsimp [P]; omega
  obtain ⟨s,h,hsp,hinj,himg⟩ := large_auxiliary_encoding P u
  let small := (Finset.range (P+1)).filter Nat.Prime
  let S := small ∪ s
  let e (p : ℕ) := if p≤P then H+1 else h p+1
  let b (p : ℕ) := if p≤P then 0 else h p+p^h p
  have hSmall (p : ℕ) : p∈small ↔ p.Prime ∧ p≤P := by
    simp [small, and_comm]
  have hSP : ∀ p∈S, p.Prime := by
    intro p hp
    rcases Finset.mem_union.mp hp with hi|hi
    · exact (hSmall p).mp hi |>.1
    · exact (hsp p hi).1
  obtain ⟨L,a,hL,_,hLS,hLe,hAb⟩ := finite_prime_power_crt S e b hSP (by intro p hp; unfold e; split <;> omega)
  have hPower (p : ℕ) (hp : p∈S) : p^e p∣L := by
    rw [←hLe p hp]
    exact Nat.ordProj_dvd L p
  have hs : ∀ p∈s, p.Prime ∧ P<p ∧ (h p).Prime ∧ h p≤H := by
    intro p hp
    have Hmem : h p∈u := by rw [←himg]; exact Finset.mem_image_of_mem h hp
    exact ⟨(hsp p hp).1,(hsp p hp).2,(hu _ Hmem).1,huH _ Hmem⟩
  have hsc : k = s.card+1 := by
    have Hcard := Finset.card_image_of_injOn hinj
    rw [himg,huc] at Hcard
    omega
  have haux : ∀ p∈s, p^(h p+1)∣L ∧ a ≡ h p + p^h p [MOD p^(h p+1)] := by
    intro p hp
    have Hs := Finset.mem_union_right small hp
    have hn : ¬ p≤P := (hsp p hp).2.not_ge
    exact ⟨by simpa [e,hn] using hPower p Hs,by simpa [b,e,hn] using hAb p Hs⟩
  have hsmall : ∀ p, p.Prime → p≤P → p^(H+1)∣L ∧ p^(H+1)∣a := by
    intro p hp hpP
    have Hs := Finset.mem_union_left s ((hSmall p).mpr ⟨hp,hpP⟩)
    exact ⟨by simpa [e,hpP] using hPower p Hs,Nat.modEq_zero_iff_dvd.mp (by simpa [e,b,hpP] using hAb p Hs)⟩
  have hLsup : ∀ p : ℕ, p.Prime → P < p → p ∉ s → ¬ p ∣ L := by
    intro p hpr hp hps hd
    have hpm := Nat.mem_primeFactors.mpr ⟨hpr,hd,hL.ne'⟩
    rw [hLS] at hpm
    rcases Finset.mem_union.mp hpm with hi|hi
    · exact hp.not_ge ((hSmall p).mp hi).2
    · exact hps hi
  have ha : ∀ p∈L.primeFactors, p≤P → p^(L.factorization p)∣a := by
    intro p hp hpP
    have hF := hLe p (hLS ▸ hp)
    rw [hF]
    simpa [e,hpP] using (hsmall p (Nat.prime_of_mem_primeFactors hp) hpP).2
  have hfilter : L.primeFactors.filter (fun p=>P<p)=s := by
    rw [hLS]
    ext p
    simp only [S,Finset.mem_filter,Finset.mem_union]
    constructor
    · rintro ⟨hi|hi,hp⟩
      · exact False.elim (hp.not_ge ((hSmall p).mp hi).2)
      · exact hi
    · intro hp
      exact ⟨Or.inr hp,(hsp p hp).2⟩
  have hCC : fullMomentConstant L P=C := by
    unfold fullMomentConstant auxMomentConstant C
    rw [hfilter,←himg,Finset.prod_image hinj]
    congr 1
    apply Finset.prod_congr rfl
    intro p hp
    rw [hLe p (Finset.mem_union_right small hp)]
    simp [e,(hsp p hp).2.not_ge,f]
  have hsize : (H:ℝ)/P+fullMomentConstant L P*(2/Real.sqrt H)≤3/4 := by
    rw [hCC]
    have hHs : (0:ℝ)<H := by exact_mod_cast hH
    have hA : (H:ℝ)/P=1/4 := by dsimp [P]; push_cast; field_simp
    have hB : C*(2/Real.sqrt H)≤1/2 := by
      rw [←mul_div_assoc]
      apply (div_le_iff₀ (Real.sqrt_pos.2 hHs)).mpr
      linarith
    linarith
  refine ⟨1/(4*(L:ℝ)),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (max 3 (max L (H*L)))] with D hD
  have h₁ : 3≤D := le_trans (le_max_left _ _) hD
  have h₂ : L≤D := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hD)
  have h₃ : H*L≤D := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hD)
  have h₄ : H≤D := (Nat.le_mul_of_pos_right H hL).trans h₃
  exact uniform_cut_from_crt D L a P H k s h (Nat.dvd_factorial hL h₂) hL h₃
    (h₄.trans_lt (Nat.lt_factorial_self h₁)) hH hP hPH hs hinj hsc haux hsmall
    hLsup ha hsize

theorem original_density_and_all_positive :
    ∃ β : ℕ→ℝ, (∀ k, Tendsto (originalFraction k) atTop (𝓝 (β k))) ∧
      (∀ k, 0<β k) ∧ HasSum β 1 ∧ HasSum (fun k : ℕ => (k:ℝ)*β k) 1 ∧ 1/16≤β 0 := by
  obtain ⟨β,hβ,_,hSum,hMean,h0⟩ := original_density_and_missing
  refine ⟨β,hβ,?_,hSum,hMean,h0⟩
  intro k
  by_cases hk:k=0
  · subst k
    linarith
  · obtain ⟨c,hc,hcut⟩ := eventual_positive_cut k (Nat.pos_of_ne_zero hk)
    have hh : Tendsto (targetFraction k) atTop (𝓝 (β k)) := by
      apply (hβ k).congr
      intro N
      unfold originalFraction targetFraction levelCount
      congr 2
      apply congrArg Finset.card
      apply Finset.filter_congr
      intro y hy
      rw [preimages_card_fibre (show y+1≤N by have := Finset.mem_range.mp hy; omega)]
    exact hc.trans_le (positive_from_uniform_cuts k _ _ hh hcut)

#print axioms eventual_positive_cut
#print axioms original_density_and_all_positive
end ErdosMultiplicity
