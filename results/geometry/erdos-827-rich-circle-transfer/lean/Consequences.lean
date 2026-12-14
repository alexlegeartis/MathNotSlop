import PowerSaving
import Multiplicities

namespace OSP.Erdos827
noncomputable section

theorem erdos827_many_heavy (ak : AKPSS) :
    ∀ K : ℝ, 0<K → ∃ a b N : ℝ, 0<a ∧ 0<b ∧
      ∀ n : ℕ, 3≤n → N≤(n:ℝ) →
      ∀ p : Fin n → Point, Function.Injective p →
      (∀ i j l, i≠j → i≠l → j≠l → detTriangle (p i) (p j) (p l) ≠0) →
      (∀ c r, (Finset.univ.filter (fun z => squareDist c (p z)=r)).card≤3) →
      (∀ I : Finset (Fin n), RadiusDistinct p I → (I.card:ℝ)≤K*(((n:ℝ)*Real.log n)^((1:ℝ)/5))) →
      a*(n:ℝ)≤((heavy (radii p) (fun r=>((triplesOf p r).card:ℝ)) b n).card:ℝ) := by
  obtain ⟨c,hc,hmain⟩:=erdos827_main_bound ak
  intro K hK
  let J := K^5/c^5
  have hJ : 0<J := by positivity
  let B := max 2 (2*J+1)
  have hB : 1≤B := (by norm_num : (1:ℝ)≤2).trans (le_max_left _ _)
  have hBJ : 2*J+1≤B := le_max_right _ _
  let κ := 1/(2*J)
  have hk : 0<κ := by positivity
  refine ⟨κ/8,κ/2,B^40,by positivity,by positivity,?_⟩
  intro n hn hnN p inj g noFour hUpper
  have hn' : 0<n := by omega
  have hn0 : 0<(n:ℝ) := by exact_mod_cast hn'
  have hcap : B≤(n:ℝ)^((1:ℝ)/40) := by
    apply le_of_pow_le_pow_left₀ (by decide : (40:ℕ)≠0) (Real.rpow_nonneg hn0.le _)
    have eq : ((n:ℝ)^((1:ℝ)/40))^40=(n:ℝ) := by
      rw [←Real.rpow_natCast,←Real.rpow_mul hn0.le]
      norm_num
    rwa [eq]
  have hn2J : 2*J≤(n:ℝ)^5 := by
    have hBB : B≤B^40 := by simpa using pow_le_pow_right₀ hB (show (1:ℕ)≤40 by decide)
    have hBN : B≤(n:ℝ) := hBB.trans hnN
    exact (show 2*J≤B by linarith).trans (hBN.trans (by
      have h : 1≤(n:ℝ) := by exact_mod_cast (show 1≤n by omega)
      simpa using pow_le_pow_right₀ h (show (1:ℕ)≤5 by decide)))
  obtain ⟨I,hI,hlo⟩:=hmain n hn p inj g noFour
  have ht := hUpper I hI
  have hlog : 0<Real.log n := Real.log_pos (by exact_mod_cast (show 1<n by omega))
  have hG : 0≤circleGain p := by unfold circleGain; positivity
  have hLo : c^5*((n:ℝ)*Real.log n)*circleGain p ≤ (I.card:ℝ)^5 := by
    have h := pow_le_pow_left₀ (by positivity : 0≤c*(((n:ℝ)*circleGain p*Real.log n)^((1:ℝ)/5))) hlo 5
    rw [mul_pow,root5_pow (by positivity)] at h
    have heq : c^5*((n:ℝ)*Real.log n)*circleGain p = c^5*((n:ℝ)*circleGain p*Real.log n) := by ring
    rw [heq]; exact h
  have hUp : (I.card:ℝ)^5≤K^5*((n:ℝ)*Real.log n) := by
    have h := pow_le_pow_left₀ (Nat.cast_nonneg _) ht 5
    rwa [mul_pow,root5_pow (by positivity)] at h
  have he : (n:ℝ)^5/(2*J) ≤ (disjointCollisionPairs p).card := by
    apply quantitative_energy_forcing hn0 hlog (pow_pos hc _) (pow_pos hK _) (Nat.cast_nonneg _)
    · exact (show J < B by linarith).trans_le hcap
    · exact hLo
    · exact hUp
    · exact hn2J
  apply radii_heavy_actual p hn' inj g noFour hk.le
  simpa [κ,div_eq_mul_inv,mul_comm] using he

theorem erdos827_power_transfer (n : ℕ) (hn : 0<n) (u : ℕ) (hu : 0<u)
    (units : UnitBound n u) (C : ℝ) (hc : 0<C)
    (huC : (u:ℝ)≤C*(n:ℝ)^((7:ℝ)/4)) :
    ∀ p : Fin n → Point, Function.Injective p →
      (∀ i j l, i≠j → i≠l → j≠l → detTriangle (p i) (p j) (p l) ≠0) →
      (∀ c r, (Finset.univ.filter (fun z => squareDist c (p z)=r)).card≤3) →
      ∃ I : Finset (Fin n), RadiusDistinct p I ∧
        (min 1 ((1/C)^((1:ℝ)/5)))/16*(n:ℝ)^((1:ℝ)/4)≤(I.card:ℝ) := by
  intro p inj g nf
  have hn0 : 0<(n:ℝ) := by exact_mod_cast hn
  have hu0 : 0<(u:ℝ) := by exact_mod_cast hu
  obtain ⟨I,hI,hlo⟩ := power_saving p hn u hu inj g nf
    (fun r => radius_multiplicity_bound p r units inj g nf)
  refine ⟨I,hI,?_⟩
  let w := (n:ℝ)^((1:ℝ)/4)
  let s := (1/C)^((1:ℝ)/5)
  have hw : 0≤w := Real.rpow_nonneg hn0.le _
  have hs : 0≤s := Real.rpow_nonneg (by positivity) _
  have hW : (s*w)^5≤(n:ℝ)^3/u := by
    rw [mul_pow,root5_pow (by positivity : 0≤1/C)]
    apply (le_div_iff₀ hu0).2
    have h := mul_le_mul_of_nonneg_right huC (by positivity : 0≤(1/C)*w^5)
    calc
      _ ≤ C*(n:ℝ)^((7:ℝ)/4)*((1/C)*w^5) := by nlinarith only [h]
      _ = _ := by
        have he : C*(1/C)=1 := by field_simp
        calc
          _ = C*(1/C)*((n:ℝ)^((7:ℝ)/4)*w^5) := by ring
          _ = _ := by
            rw [he,one_mul]
            dsimp [w]
            rw [←Real.rpow_natCast,←Real.rpow_mul hn0.le,←Real.rpow_add hn0]
            norm_num
  have hR : s*w≤(((n:ℝ)^3/u)^((1:ℝ)/5)) := by
    have h0 : 0≤(n:ℝ)^3/u := by positivity
    apply le_of_pow_le_pow_left₀ (by decide : (5:ℕ)≠0) (Real.rpow_nonneg h0 _)
    rwa [root5_pow h0]
  apply le_trans _ hlo
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  change min 1 s * w ≤ min w _
  apply le_min
  · simpa only [one_mul] using mul_le_mul_of_nonneg_right (min_le_left (1:ℝ) s) hw
  · exact (mul_le_mul_of_nonneg_right (min_le_right 1 s) hw).trans hR

#print axioms erdos827_many_heavy
#print axioms erdos827_power_transfer
end
end OSP.Erdos827
