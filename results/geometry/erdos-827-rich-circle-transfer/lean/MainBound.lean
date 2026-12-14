import Endpoint
import ActualBudget

namespace OSP.Erdos827
noncomputable section

def circleGain {n : ℕ} (p : Fin n → Point) :=
  min ((n:ℝ)^((1:ℝ)/40)) ((n:ℝ)^5/(1+(disjointCollisionPairs p).card))

def RadiusDistinct {n : ℕ} (p : Fin n → Point) (I : Finset (Fin n)) :=
  ∀ A B : Finset (Fin n), A.card=3 → B.card=3 → A≠B →
    A ⊆ I → B ⊆ I → actualRadiusSq p A≠actualRadiusSq p B

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem erdos827_main_bound (ak : AKPSS) :
    ∃ c : ℝ, 0<c ∧
      ∀ (n : ℕ) (hn : 3≤n) (p : Fin n → Point),
        Function.Injective p →
        (∀ i j k, i≠j → i≠k → j≠k → detTriangle (p i) (p j) (p k) ≠0) →
        (∀ (c₀ : Point) (r : ℝ),
          (Finset.univ.filter (fun z : Fin n => squareDist c₀ (p z) = r)).card≤3) →
        ∃ I : Finset (Fin n), RadiusDistinct p I ∧
          c*(((n:ℝ)*circleGain p*Real.log n)^((1:ℝ)/5))≤(I.card:ℝ) := by
  obtain ⟨c,T₀,hc,hT₀,main⟩ := erdos827_for_large ak
  let B := max T₀ 112000000
  have hB : 1≤B := hT₀.trans (le_max_left _ _)
  have hB0 : 0<B := by linarith
  let C := ((B^200)*B^5*Real.log (B^200))^((1:ℝ)/5)
  have hcpos : 0<1+C := by
    have h : 0≤C := Real.rpow_nonneg (mul_nonneg (by positivity) (Real.log_nonneg (one_le_pow₀ hB))) _
    linarith
  refine ⟨min c (1/(1+C)),lt_min hc (by positivity),?_⟩
  intro n hn p inj noncol noFour
  let t := (n:ℝ)^((1:ℝ)/200)
  have hn' : 0<n := by omega
  have hn0 : 0<(n:ℝ) := by exact_mod_cast hn'
  have hnt : (n:ℝ)=t^200 := by
    dsimp [t]; rw [←Real.rpow_natCast,←Real.rpow_mul hn0.le]; norm_num
  have ht : 1≤t := Real.one_le_rpow (by exact_mod_cast (show 1≤n by omega)) (by norm_num)
  have ht0 : 0<t := by linarith
  have heq : gain t p=circleGain p := by
    unfold gain circleGain
    congr 1
    dsimp [t]
    rw [←Real.rpow_natCast,←Real.rpow_mul hn0.le]
    norm_num
  by_cases hlarge : B≤t
  · have ht2 : 4*(28000000:ℝ)≤t^2 := by
      have h1 : (112000000:ℝ)≤t := (le_max_right T₀ _).trans hlarge
      nlinarith only [h1,show t≤t*t by nlinarith only [mul_nonneg ht0.le (sub_nonneg.mpr ht)]]
    obtain ⟨I,hI,hR⟩ := main p ((le_max_left _ _).trans hlarge)
      (gain_positive p ht0 hn') (min_le_left _ _) (by norm_num) ht2 hnt
      (combined_budget p inj noncol noFour ht hn' hnt) (gain_budget p ht0 hn' hnt)
    rw [heq] at hI
    refine ⟨I,hR,?_⟩
    have hz : 0≤circleGain p := heq ▸ (gain_positive p ht0 hn').le
    have hlog : 0≤Real.log n := Real.log_nonneg (by exact_mod_cast (show 1≤n by omega))
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans hI
  · have htb := le_of_not_ge hlarge
    let i : Fin n := ⟨0,hn'⟩
    refine ⟨{i},?_,?_⟩
    · intro A B hA hB hne hAi hBi
      have h := Finset.card_le_card hAi
      rw [hA,Finset.card_singleton] at h
      omega
    · have hnB : (n:ℝ)≤B^200 := by rw [hnt]; exact pow_le_pow_left₀ ht0.le htb 200
      have hGB : circleGain p≤B^5 := by rw [←heq]; exact (min_le_left _ _).trans (pow_le_pow_left₀ ht0.le htb 5)
      have hz : 0≤circleGain p := heq ▸ (gain_positive p ht0 hn').le
      have hl : 0≤Real.log n := Real.log_nonneg (by exact_mod_cast (show 1≤n by omega))
      have hlB := Real.log_le_log hn0 hnB
      have hR : ((n:ℝ)*circleGain p*Real.log n)^((1:ℝ)/5)≤C := by
        unfold C
        apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
        gcongr
      simp only [Finset.card_singleton,Nat.cast_one]
      calc
        _ ≤ (1/(1+C))*(((n:ℝ)*circleGain p*Real.log n)^((1:ℝ)/5)) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
        _ ≤ (1/(1+C))*C := mul_le_mul_of_nonneg_left hR (div_nonneg zero_le_one hcpos.le)
        _ = C/(1+C) := by rw [mul_comm, mul_one_div]
        _ ≤ 1 := (div_le_one hcpos).2 (show C ≤ 1+C by exact le_add_of_nonneg_left (show (0:ℝ) ≤ 1 from zero_le_one))

#print axioms erdos827_main_bound
end
end OSP.Erdos827
