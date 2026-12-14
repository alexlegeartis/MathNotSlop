import PowerSaving

namespace OSP.Erdos827
noncomputable section

def Guarantee (n k : ℕ) :=
  ∀ p : Fin n → Point, Function.Injective p →
    (∀ i j l, i≠j → i≠l → j≠l → detTriangle (p i) (p j) (p l) ≠0) →
    (∀ c r, (Finset.univ.filter (fun z => squareDist c (p z)=r)).card≤3) →
    ∃ I : Finset (Fin n), RadiusDistinct p I ∧ k≤I.card

def UnitLittleO : Prop :=
  ∃ U : ℕ → ℕ, (∀ n, UnitBound n (U n)) ∧
    ∀ ε : ℝ, 0<ε → ∃ n₀ : ℕ, ∀ n≥n₀, (U n : ℝ)≤ε*(n:ℝ)^2

theorem inverse_scale (ε B c : ℝ) (hε : 0<ε) (hB : 1≤B) (hc : 0<c)
    (hlarge : 2≤c^5*ε*B) (n₀ : ℕ) :
    ∃ K₀ : ℕ, ∀ k≥K₀, ∃ n : ℕ, n₀≤n ∧ 3≤n ∧
      (n:ℝ)*Real.log k≤ε*(k:ℝ)^5 ∧
      B≤(n:ℝ)^((1:ℝ)/40) ∧ 2*B≤(n:ℝ)^5 ∧
      (k:ℝ)≤c*(((n:ℝ)*B*Real.log n)^((1:ℝ)/5)) := by
  let H : ℝ := max (n₀:ℝ) (max 3 (max (B^40) (2*B)))
  let Q : ℝ := max H (max 3 (2/ε))
  obtain ⟨K₀,hK⟩:=exists_nat_ge Q
  refine ⟨K₀,?_⟩
  intro k hk
  have hQ : Q≤(k:ℝ) := hK.trans (by exact_mod_cast hk)
  have hH : H≤(k:ℝ) := (le_max_left _ _).trans hQ
  have hk3 : 3≤(k:ℝ) := (le_max_left (3:ℝ) _).trans ((le_max_right H _).trans hQ)
  have hk0 : 0<(k:ℝ) := by linarith
  have hk1 : 1≤(k:ℝ) := by linarith
  have L0 : 0<Real.log k := Real.log_pos (by linarith)
  have Lk : Real.log k≤(k:ℝ) := (Real.log_le_sub_one_of_pos hk0).trans (by linarith)
  have hεk : 2/ε≤(k:ℝ) := (le_max_right (3:ℝ) _).trans ((le_max_right H _).trans hQ)
  have hεk' : 2≤(k:ℝ)*ε := (div_le_iff₀ hε).mp hεk
  let X : ℝ := ε*(k:ℝ)^5/(2*Real.log k)
  let n := ⌈X⌉₊
  have hX : (k:ℝ)≤X := by
    apply (le_div_iff₀ (by positivity)).2
    have hk2 : (k:ℝ)^2≤(k:ℝ)^4 := pow_le_pow_right₀ hk1 (by decide)
    have h := mul_le_mul_of_nonneg_right hεk' (show 0≤(k:ℝ)^4 by positivity)
    nlinarith only [h,hk2,mul_le_mul_of_nonneg_left Lk hk0.le]
  have hnK : (k:ℝ)≤(n:ℝ) := hX.trans (Nat.le_ceil X)
  have hn0 : 0<(n:ℝ) := hk0.trans_le hnK
  have hn1 : 1≤(n:ℝ) := hk1.trans hnK
  have hLn : Real.log k≤Real.log n := Real.log_le_log hk0 hnK
  have hL0 : 0≤Real.log n := L0.le.trans hLn
  have hn3 : 3≤n := by exact_mod_cast hk3.trans hnK
  have h1X : 1≤X := hk1.trans hX
  have hXn : (n:ℝ)≤2*X := (Nat.ceil_lt_add_one (by linarith : 0≤X)).le.trans (by linarith)
  have heX : 2*X*Real.log k= ε*(k:ℝ)^5 := by dsimp [X]; field_simp
  refine ⟨n,?_,hn3,?_,?_,?_,?_⟩
  · have h : (n₀:ℝ)≤(n:ℝ) := (le_max_left _ _).trans (hH.trans hnK)
    exact_mod_cast h
  · exact (mul_le_mul_of_nonneg_right hXn L0.le).trans_eq heX
  · have hP : B^40≤(n:ℝ) := (le_max_left (B^40) (2*B)).trans ((le_max_right 3 _).trans ((le_max_right (n₀:ℝ) _).trans (hH.trans hnK)))
    apply le_of_pow_le_pow_left₀ (by decide : (40:ℕ)≠0) (Real.rpow_nonneg hn0.le _)
    have eq : ((n:ℝ)^((1:ℝ)/40))^40=(n:ℝ) := by
      rw [←Real.rpow_natCast,←Real.rpow_mul hn0.le]
      norm_num
    rwa [eq]
  · exact ((le_max_right (B^40) (2*B)).trans ((le_max_right (3:ℝ) _).trans ((le_max_right (n₀:ℝ) _).trans (hH.trans hnK)))).trans (by
      simpa using pow_le_pow_right₀ hn1 (by decide : (1:ℕ)≤5))
  · have hf : (k:ℝ)^5≤c^5*((n:ℝ)*B*Real.log n) := by
      have hNq : ε*(k:ℝ)^5/2≤(n:ℝ)*Real.log k := by
        have h := mul_le_mul_of_nonneg_right (Nat.le_ceil X) L0.le
        have hx : X*Real.log k=ε*(k:ℝ)^5/2 := by dsimp [X]; field_simp
        rwa [hx] at h
      calc
        _ ≤ (c^5*ε*B)*(k:ℝ)^5/2 := by
          nlinarith only [mul_le_mul_of_nonneg_right hlarge (show 0≤(k:ℝ)^5 by positivity)]
        _ ≤ c^5*((n:ℝ)*B*Real.log k) := by
          have h := mul_le_mul_of_nonneg_left hNq (show 0≤c^5*B by positivity)
          nlinarith only [h]
        _ ≤ _ := by gcongr
    have hL : 0≤(n:ℝ)*B*Real.log n := by positivity
    apply le_of_pow_le_pow_left₀ (by decide : (5:ℕ)≠0) (by positivity)
    rwa [mul_pow,root5_pow hL]

theorem erdos104_implies_827_improvement (ak : AKPSS) (rich : UnitLittleO) :
    ∀ ε : ℝ, 0<ε → ∃ K₀ : ℕ, ∀ k≥K₀, ∃ n, Guarantee n k ∧
      (n:ℝ)*Real.log k≤ε*(k:ℝ)^5 := by
  obtain ⟨c,hc,hmain⟩:=erdos827_main_bound ak
  obtain ⟨U,hU,rate⟩:=rich
  intro ε hε
  let B := max 1 (2/(c^5*ε))
  have B1 : 1≤B := le_max_left _ _
  have B0 : 0<B := by linarith
  have hlarge : 2≤c^5*ε*B := by
    have h := (div_le_iff₀ (by positivity : 0<c^5*ε)).mp (le_max_right 1 (2/(c^5*ε)))
    simpa [B,mul_comm] using h
  obtain ⟨n₀,hu⟩ := rate (1/(2*B)) (by positivity)
  obtain ⟨K₀,hK⟩:= inverse_scale ε B c hε B1 hc hlarge n₀
  refine ⟨K₀,fun k hk => ?_⟩
  obtain ⟨n,hn₀,hn3,hl,hcap,hn5,hk⟩:=hK k hk
  refine ⟨n,?_,hl⟩
  intro p inj g nf
  have mult := fun r => radius_multiplicity_bound p r (hU n) inj g nf
  have hsmall : 2*B*(U n:ℝ)≤(n:ℝ)^2 := by
    have he := mul_le_mul_of_nonneg_left (hu n hn₀) (by positivity : 0≤2*B)
    have hs : 2*B*(1/(2*B)*((n:ℝ)^2))=(n:ℝ)^2 := by field_simp
    rwa [hs] at he
  have hG := large_gain_from_unit p (U n) B B0 mult hcap hsmall hn5
  obtain ⟨I,hI,hlo⟩:=hmain n hn3 p inj g nf
  refine ⟨I,hI,?_⟩
  have hf : (k:ℝ)≤(I.card:ℝ) := hk.trans ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by
    have hL : 0≤Real.log n := Real.log_nonneg (by exact_mod_cast (show 1≤n by omega))
    positivity) (by
    have hL : 0≤Real.log n := Real.log_nonneg (by exact_mod_cast (show 1≤n by omega))
    gcongr) (by norm_num)) hc.le).trans hlo)
  exact_mod_cast hf

#print axioms erdos104_implies_827_improvement
end
end OSP.Erdos827
