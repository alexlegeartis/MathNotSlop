import GeometryInputs
open scoped BigOperators
namespace Winter
noncomputable section

/-- Stiemke 1915 (Math. Ann. 76, p.340, alternative I), sign-reversed
    row-space condition. No convex geometry assumed in this external input. -/
def StiemkeInput : Prop :=
  ∀ {V : Type} [Fintype V] [Nonempty V] {d : ℕ} (p : V → Pt d),
    (∀ a : Pt d, (∀ i, ip a (p i) ≤ 0) → ∀ i, ip a (p i)=0) →
    ∃ w : V → ℝ, (∀ i, 0 < w i) ∧ combo p w=0

theorem relint_from_stiemke (st : StiemkeInput) : RelIntInput := by
  intro V _ _ d p hp ha
  let : Nonempty V := hp.1
  obtain ⟨w,hw,hc⟩ := st p ha
  have hs : 0 < ∑ i, w i := by
    obtain ⟨i⟩ := hp.1
    exact (hw i).trans_le (Finset.single_le_sum (fun j _ => (hw j).le) (Finset.mem_univ _))
  let t := ∑ i, w i
  refine ⟨fun i => w i/t,fun i _ => div_pos (hw i) hs,by simp,?_ ,?_⟩
  · rw [← Finset.sum_div]
    exact div_self hs.ne'
  · intro k
    have hh := congrFun hc k
    change (∑ i, w i*p i k) = 0 at hh
    simp_rw [div_eq_mul_inv, mul_right_comm (w _) t⁻¹]
    rw [← Finset.sum_mul,hh,zero_mul]
end
end Winter
