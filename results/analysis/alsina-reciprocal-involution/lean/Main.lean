import FTC
open Set
namespace Alsina
lemma Sol.congr_pos {f g : ℝ→ℝ} (S : Sol g) (E : EqOn f g (Ioi 0)) : Sol f := by
  have P (x : ℝ) (hx : 0<x) : 0<f x := by rw [E hx]; exact S.pos x hx
  refine ⟨P,?_,?_,S.cont.congr E,?_⟩
  · intro x y hx hxy
    rw [E hx,E (hx.trans_le hxy)]
    exact S.anti x y hx hxy
  · intro x hx
    rw [E (P x hx),E hx,S.inv x hx]
  · intro x y hx hy
    -- First replace the outer function at each positive composite argument;
    -- every inner positive argument is handled separately.
    rw [E (add_pos hx hy), E (add_pos (P x hx) (P y hy)),
      E (add_pos (P _ (add_pos hx (P y hy))) (P _ (add_pos (P x hx) hy)))]
    rw [E (add_pos hx (P y hy)),E (add_pos (P x hx) hy),E hx,E hy]
    exact S.eqn x y hx hy

-- Exact original theorem, with no external mathematical premises.
theorem alsina_reciprocal {f : ℝ→ℝ} (S : Sol f) :
    ∃ c : ℝ, 0<c ∧ ∀ x, 0<x → f x=c/x :=
  alsina_given_ftc convexFTC_proof continuousFTC_proof S

theorem alsina_iff (f : ℝ→ℝ) :
    Sol f ↔ ∃ c : ℝ, 0<c ∧ ∀ x, 0<x → f x=c/x := by
  constructor
  · exact alsina_reciprocal
  · rintro ⟨c,hc,H⟩
    exact (reciprocal_sol c hc).congr_pos (fun x hx => H x hx)

#print axioms Alsina.Sol.key
#print axioms Alsina.Sol.lattice
#print axioms Alsina.Sol.locLip
#print axioms Alsina.Sol.deriv_order
#print axioms Alsina.convexFTC_proof
#print axioms Alsina.Sol.smallD
#print axioms Alsina.Sol.no_corner
#print axioms Alsina.Sol.hasDeriv
#print axioms Alsina.Sol.bigD
#print axioms Alsina.Sol.deriv_locLip
#print axioms Alsina.Sol.T_step_limit
#print axioms Alsina.Sol.T_linear_error
#print axioms Alsina.Sol.mixed_error
#print axioms Alsina.Sol.Rerr_limit
#print axioms Alsina.Sol.T_limit
#print axioms Alsina.Sol.second_at_diff
#print axioms Alsina.continuousFTC_proof
#print axioms Alsina.Sol.k_eq_one
#print axioms Alsina.Sol.propagate_product
#print axioms Alsina.reciprocal_sol
#print axioms Alsina.alsina_reciprocal
#print axioms Alsina.alsina_iff
end Alsina
