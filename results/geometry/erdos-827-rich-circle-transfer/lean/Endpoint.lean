import CleanSample
import CountAll

open scoped BigOperators
namespace OSP.Erdos827
noncomputable section

/-- Ajtai–Komlós–Pintz–Spencer–Szemerédi, 1982, p. 335, k=5.
    The arbitrary positive population version is the disjoint-copies form of their
    sufficiently large N result; all hypergraphs are ordinary six-uniform finite set systems. -/
def AKPSS : Prop :=
  ∃ c T₀ : ℝ, 0<c ∧ 1≤T₀ ∧
  ∀ (n : ℕ) (U : Finset (Fin n)) (E : Edges (Fin n)) (T : ℝ),
    T₀≤T → (∀ e ∈ E, e.card=6 ∧ e ⊆ U) → Clean E →
    (E.card:ℝ)≤(U.card:ℝ)*T^5 →
    ∃ I ⊆ U, (∀ S ∈ E, ¬S ⊆ I) ∧
      c*((U.card:ℝ)/T * (Real.log T)^((1:ℝ)/5))≤(I.card:ℝ)

theorem root5_pow {u : ℝ} (hu : 0≤u) : (u^((1:ℝ)/5))^5=u := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hu]
  norm_num

theorem analytic_finish {t G U : ℝ} (ht : 1≤t) (hG : 0<G) (hcap : G≤t^5)
    (hU : t^42/2≤U) :
    let T := (4*t^10/G)^((1:ℝ)/5)
    t≤T ∧
    ((t^200*G*Real.log (t^200))^((1:ℝ)/5))/32 ≤
      U/T * (Real.log T)^((1:ℝ)/5) := by
  dsimp
  let T := (4*t^10/G)^((1:ℝ)/5)
  change t≤T ∧ _ ≤ U/T*(Real.log T)^((1:ℝ)/5)
  have ht0 : 0<t := by linarith
  have hD : 0<4*t^10/G := by positivity
  have hT : 0<T := Real.rpow_pos_of_pos hD _
  have hTp : T^5=4*t^10/G := root5_pow hD.le
  have htl : t≤T := by
    apply le_of_pow_le_pow_left₀ (by decide : (5:ℕ) ≠ 0) hT.le
    rw [hTp,le_div_iff₀ hG]
    calc
      t^5*G ≤ t^5*t^5 := mul_le_mul_of_nonneg_left hcap (by positivity)
      _ = t^10 := by ring
      _ ≤ _ := by nlinarith only [show 0≤t^10 by positivity]
  refine ⟨htl,?_⟩
  have hl := Real.log_le_log ht0 htl
  have hlt : 0≤Real.log t := Real.log_nonneg ht
  have hLT : 0≤Real.log T := hlt.trans hl
  have hU0 : 0≤U := (by positivity : 0≤t^42/2).trans hU
  have hN : 0≤t^200*G*Real.log (t^200) := by
    rw [Real.log_pow]; positivity
  apply le_of_pow_le_pow_left₀ (by decide : (5:ℕ) ≠ 0) (by positivity : 0≤U/T*(Real.log T)^((1:ℝ)/5))
  rw [div_pow,root5_pow hN,mul_pow,div_pow,hTp,root5_pow hLT,Real.log_pow]
  have hP : (t^42/2)^5≤U^5 := pow_le_pow_left₀ (by positivity) hU _
  calc
    _ ≤ t^200*G*Real.log t / 128 := by
      have h0 : 0≤t^200*G*Real.log t := by positivity
      norm_num
      linarith only [h0]
    _ = (t^42/2)^5/(4*t^10/G)*Real.log t := by
      field_simp
      ring
    _ ≤ U^5/(4*t^10/G)*Real.log T := by gcongr

theorem erdos827_for_large
    (ak : AKPSS) :
    ∃ c T₀ : ℝ, 0<c ∧ 1≤T₀ ∧
    ∀ {n : ℕ} (p : Fin n → Point) {t G C : ℝ},
      T₀≤t → 0<G → G≤t^5 → 0≤C → 4*C≤t^2 → (n:ℝ)=t^200 →
      mass ((t⁻¹)^158) (combined p) ≤ C*t^40 →
      mass ((t⁻¹)^158) (sixEdges p) ≤ t^52/G →
      ∃ I : Finset (Fin n),
        c*(((n:ℝ)*G*Real.log n)^((1:ℝ)/5))≤(I.card:ℝ) ∧
        ∀ A B : Finset (Fin n), A.card=3 → B.card=3 → A≠B →
          A ⊆ I → B ⊆ I → actualRadiusSq p A≠actualRadiusSq p B := by
  obtain ⟨c,T₀,hc,hT₀,ext⟩ := ak
  refine ⟨c/32,T₀,by positivity,hT₀,?_⟩
  intro n p t G C ht' hG hg hC hTC hnt hb hs
  have ht := hT₀.trans ht'
  obtain ⟨U,hU,hbad,hclean,hD⟩ := select_clean p ht hG hC hTC hnt hb hs
  have hD0 : 0≤4*t^10/G := by positivity
  obtain ⟨htle,hfinish⟩ := analytic_finish ht hG hg hU
  let T := (4*t^10/G)^((1:ℝ)/5)
  change t≤T at htle
  have hTp : T^5=4*t^10/G := root5_pow hD0
  obtain ⟨I,hIU,hI,hgain⟩ := ext n U (restrict (sixEdges p) U) T (ht'.trans htle)
    (fun e he => ⟨sixEdges_card p e (Finset.mem_filter.mp he).1,(Finset.mem_filter.mp he).2⟩)
    hclean (by rwa [hTp])
  refine ⟨I,?_,avoided_collisions p I (fun S hS hSI => hbad S hS (hSI.trans hIU)) ?_⟩
  · have h := mul_le_mul_of_nonneg_left hfinish hc.le
    calc
      _ = c * ( (t^200*G*Real.log (t^200))^((1:ℝ)/5)/32) := by rw [hnt]; ring
      _ ≤ _ := h.trans hgain
  · intro S hS hSI
    exact hI S (Finset.mem_filter.mpr ⟨hS,hSI.trans hIU⟩) hSI

#print axioms analytic_finish
#print axioms erdos827_for_large
end
end OSP.Erdos827
