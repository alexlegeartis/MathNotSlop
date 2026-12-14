import Mass

open scoped BigOperators
namespace OSP.Erdos827
noncomputable section
variable {n : ℕ}

def Clean {V : Type*} [DecidableEq V] (E : Edges V) := Linear E ∧ ¬HasTri E ∧ ¬HasQuad E

theorem select_clean (p : Fin n → Point) {t G C : ℝ} (ht : 1≤t) (hG : 0<G)
    (hC : 0≤C) (hTC : 4*C≤t^2) (hnt : (n:ℝ)=t^200)
    (hbad : mass ((t⁻¹)^158) (combined p) ≤ C*t^40)
    (hstock : mass ((t⁻¹)^158) (sixEdges p) ≤ t^52/G) :
    ∃ U : Finset (Fin n), t^42/2 ≤ (U.card:ℝ) ∧
      (∀ S ∈ combined p, ¬S ⊆ U) ∧ Clean (restrict (sixEdges p) U) ∧
      ((restrict (sixEdges p) U).card:ℝ) ≤ (U.card:ℝ)*(4*t^10/G) := by
  let q := (t⁻¹)^158
  have htp : 0<t := by linarith
  have hq0 : 0≤q := by dsimp [q]; positivity
  have hq1 : q≤1 := by
    have hi := inv_le_one_of_one_le₀ ht
    simpa [q] using pow_le_pow_left₀ (inv_nonneg.mpr htp.le) hi 158
  have hlam : 0<G/(4*t^10) := by positivity
  have hL : 0≤t^42/2 := by positivity
  have hbudget := stock_score_budget ht hG hC hTC hbad hstock
  rw [← hnt] at hbudget
  obtain ⟨U,hu,hclean,hbound⟩ := one_score_thinning q (G/(4*t^10)) (t^42/2)
    hq0 hq1 hlam.le hL (combined p) id (sixEdges p) id (combined_nonempty p) (by
      simpa only [Fintype.card_fin,id_eq,q,mass] using hbudget)
  refine ⟨U,hu,hclean,avoided_cycles p U hclean,?_⟩
  have h1 : G/(4*t^10)*((restrict (sixEdges p) U).card:ℝ)≤(U.card:ℝ) := by
    change G/(4*t^10)*((restrict (sixEdges p) U).card:ℝ)≤(U.card:ℝ)-t^42/2 at hbound
    linarith
  have h2 := (le_div_iff₀ hlam).2 (by rwa [mul_comm] : ((restrict (sixEdges p) U).card:ℝ) *
    (G/(4*t^10)) ≤ (U.card:ℝ))
  simpa [div_div_eq_mul_div,mul_div_assoc] using h2

#print axioms select_clean
end
end OSP.Erdos827
