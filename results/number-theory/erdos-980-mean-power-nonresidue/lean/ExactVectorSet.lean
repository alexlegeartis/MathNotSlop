import CycloSetup

namespace Erd980

open Finset
open scoped BigOperators

variable {j d : ℕ}

/-- The paper's V_M, with the classical discriminant criterion made explicit. -/
def AllowedBinary (M : ℕ) (q : Fin j → ℕ) (b : Binary j) : Prop := discr (squarefreeProduct q b) ∣ M

noncomputable def relationCount (M d : ℕ) (q : Fin j → ℕ) : ℕ :=
  if Odd d then 1 else Nat.card {b : Binary j // AllowedBinary M q b}

/-- Exact finite constraints (1) of the pinned note. No field or observed prime
appears in this finite arithmetic definition. -/
def AcceptVector (M a d : ℕ) (q : Fin j → ℕ) (t : Fin j → ZMod d) : Prop :=
  Odd d ∨ ∀ b : Binary j, AllowedBinary M q b →
    (-1:ℤ)^(∑ i : Fin j,(b i).val*(t i).val) = quadChar (discr (squarefreeProduct q b)) a

lemma sign_mod_two (n : ℕ) : (-1:ℤ)^n = (-1:ℤ)^(n%2) := by
  apply pow_eq_pow_of_modEq _ (show (-1:ℤ)^2=1 by decide)
  change n%2 = (n%2)%2
  exact (Nat.mod_mod _ _).symm

lemma sign_injective_binary (a b : ZMod 2) (h : (-1:ℤ)^a.val = (-1:ℤ)^b.val) : a=b := by
  have h' : ∀ a b : ZMod 2, (-1:ℤ)^a.val = (-1:ℤ)^b.val → a=b := by decide
  exact h' a b h

lemma general_ann_is_ann (F : IntermediateField ℚ ℂ) (d : ℕ) (q : Fin j → ℕ)
    (t : Fin j → ZMod d) : GeneralAnn F (fun i => (q i:ℚ)) d t ↔ Ann F q d t := Iff.rfl

lemma even_accept_iff_constraint (hC : QuadraticConductorPrior) (hQ : QuadraticActionPrior)
    {M a : ℕ} (hM : 0<M) (ha : Reduced M a) {ξ : ℂ} (hξ : IsPrimitiveRoot ξ M)
    {q : Fin j → ℕ} (hq : ∀ i,(q i).Prime) (hinj : Function.Injective q) {e : ℕ} (he : e≠0) [NeZero (2*e)]
    {ζ : cyclo ξ} (hζ : IsPrimitiveRoot ζ (2*e)) {τ : cyclo ξ ≃ₐ[ℚ] cyclo ξ}
    (hτ : τ ⟨ξ,cyclo_root_mem ξ⟩ = ⟨ξ,cyclo_root_mem ξ⟩^a)
    {σ0 : radField (cyclo ξ) (2*e) (fun i => (q i:ℚ)) ≃ₐ[ℚ] radField (cyclo ξ) (2*e) (fun i => (q i:ℚ))}
    (hσ0 : IsLift (cyclo ξ) (2*e) (fun i => (q i:ℚ)) τ σ0) {t0 : Fin j → ZMod (2*e)}
    (ht0 : ActsBy (cyclo ξ) (2*e) (fun i => (q i:ℚ)) ζ σ0 t0) (t : Fin j → ZMod (2*e)) :
    AcceptVector M a (2*e) q t ↔ constraintMap e (squareSpace (cyclo ξ) hq) t =
      constraintMap e (squareSpace (cyclo ξ) hq) t0 := by
  have hn : ¬Odd (2*e) := by rintro ⟨x,hx⟩; omega
  rw [AcceptVector, or_iff_right hn]
  constructor
  · intro h
    ext b
    apply sign_injective_binary
    rw [parity_shift_character hQ hM ha hξ hq hinj he hζ hτ hσ0 ht0 b, parity_dot_val, ← sign_mod_two]
    exact h b.val ((conductor_space_iff hC hM hξ hq hinj _).mp b.property)
  · intro h b hb
    let b' : squareSpace (cyclo ξ) hq := ⟨b,(conductor_space_iff hC hM hξ hq hinj b).mpr hb⟩
    have heq := DFunLike.congr_fun h b'
    have hsign := parity_shift_character hQ hM ha hξ hq hinj he hζ hτ hσ0 ht0 b'
    rw [← heq, parity_dot_val, ← sign_mod_two] at hsign
    exact hsign

/-- Exact count of explicit admissible parity vectors, derived rather than assumed. -/
theorem even_accept_card (hC : QuadraticConductorPrior) (hQ : QuadraticActionPrior)
    {M a : ℕ} (hM : 0<M) (ha : Reduced M a) {ξ : ℂ} (hξ : IsPrimitiveRoot ξ M)
    {q : Fin j → ℕ} (hq : ∀ i,(q i).Prime) (hinj : Function.Injective q) {e : ℕ} (he : e≠0) [NeZero (2*e)]
    {ζ : cyclo ξ} (hζ : IsPrimitiveRoot ζ (2*e)) {τ : cyclo ξ ≃ₐ[ℚ] cyclo ξ}
    (hτ : τ ⟨ξ,cyclo_root_mem ξ⟩ = ⟨ξ,cyclo_root_mem ξ⟩^a)
    {σ0 : radField (cyclo ξ) (2*e) (fun i => (q i:ℚ)) ≃ₐ[ℚ] radField (cyclo ξ) (2*e) (fun i => (q i:ℚ))}
    (hσ0 : IsLift (cyclo ξ) (2*e) (fun i => (q i:ℚ)) τ σ0) {t0 : Fin j → ZMod (2*e)}
    (ht0 : ActsBy (cyclo ξ) (2*e) (fun i => (q i:ℚ)) ζ σ0 t0) :
    Nat.card {t : Fin j → ZMod (2*e) // AcceptVector M a (2*e) q t} * relationCount M (2*e) q = (2*e)^j := by
  have hn : ¬Odd (2*e) := by rintro ⟨x,hx⟩; omega
  rw [relationCount,if_neg hn]
  have heq := Nat.card_congr (Equiv.subtypeEquivRight (conductor_space_iff hC hM hξ hq hinj))
  unfold AllowedBinary
  rw [← heq]
  rw [Nat.card_congr (Equiv.subtypeEquivRight (even_accept_iff_constraint hC hQ hM ha hξ hq hinj he hζ hτ hσ0 ht0))]
  exact constraint_card e _ _

lemma odd_accept_card {M a d : ℕ} [NeZero d] {q : Fin j → ℕ} (hd : Odd d) :
    Nat.card {t : Fin j → ZMod d // AcceptVector M a d q t} * relationCount M d q = d^j := by
  rw [relationCount,if_pos hd,mul_one]
  have heq : ∀ t : Fin j → ZMod d, AcceptVector M a d q t ↔ True := by simp [AcceptVector,hd]
  rw [Nat.card_congr (Equiv.subtypeEquivRight heq), Nat.card_congr (Equiv.subtypeUnivEquiv (fun _ => trivial))]
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin,ZMod.card]

end Erd980
