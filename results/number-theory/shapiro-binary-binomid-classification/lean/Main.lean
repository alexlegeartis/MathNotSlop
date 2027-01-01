import Classification
import Example
import Unity
import Binet

namespace SB
/-- Exact classical input from Morgan Ward, Prime divisors of second order
    recurring sequences, Duke Math J 21 (1954), 607–614.
    Cf. the explicit statement in C. L. Stewart, On divisors of terms of
    linear recurrence sequences, J. Reine Angew. Math. 333 (1982),
    pp.12 (definition) and 14 (Ward theorem). Infinitely many prime
    divisors of nonzero terms means a prime outside the divisors of
    every fixed nonzero integer M. No binomid or coefficient-class
    conclusion appears in this input. -/
def WardTheorem : Prop :=
  ∀ (P Q:ℤ) (F:Seq), Rec P Q F →
  ∀ a b u v:ℂ, a+b=(P:ℂ) → a*b=(Q:ℂ) →
    a≠b → a≠0 → b≠0 → u≠0 → v≠0 →
    (∀ n:ℕ,(F n:ℂ)=u*a^n+v*b^n) →
    (∀ r:ℕ,0<r→(a/b)^r≠1) →
    ∀ M:ℤ,M≠0→∃ p n:ℕ,p.Prime ∧ F n≠0 ∧ (p:ℤ)∣F n ∧ ¬(p:ℤ)∣M

/-- All applicability details for Ward's theorem are formalized. -/
theorem ward_input_of (W:WardTheorem) : WardInput := by
  intro P Q F R hQ hd hH hf M hM hSupp
  obtain ⟨a,b,hS,hP,ha,hb,hab⟩:=quadratic_roots P Q hQ hd
  obtain ⟨u,v,hu,hv,he⟩:=binet_representation R hH hS hP hab
  by_contra ht
  have H:∀ r:ℕ,0<r→(a/b)^r≠1 := by
    intro r hr hr'
    exact ht (unity_to_coeffs hS hP ha hb hab hr hr')
  obtain ⟨p,n,hp,hn,hdvd,hndvd⟩:=W P Q F R a b u v hS hP hab ha hb hu hv he H M hM
  exact hndvd (hSupp p hp n hdvd)

/-- The literal root-based case of the original classification, with
    no implicit assumption that roots have been supplied. -/
def RootTorsionCase (P Q:ℤ) (r:ℕ) (C:ℤ) : Prop :=
  ∃ a b:ℂ,a+b=(P:ℂ) ∧ a*b=(Q:ℂ) ∧ a≠b ∧ a≠0 ∧ b≠0 ∧
    SmallOrder r ∧ PrimitiveRatio r (a/b) ∧ a^r=(C:ℂ) ∧ b^r=(C:ℂ)

theorem torsion_iff_root_case {P Q C:ℤ} {r:ℕ} :
    TorsionCase P Q r C ↔ RootTorsionCase P Q r C := by
  constructor
  · intro h
    have hd:P^2≠4*Q:=by
      intro H
      rcases h.2 with J|J|J|J
      · have hp:=J.2.1
        rw [hp,zero_pow (by decide : (2:ℕ)≠0)] at H
        exact h.1 (by omega)
      · have hp:=J.2.1
        exact h.1 (by omega)
      · have hp:=J.2.1
        exact h.1 (by omega)
      · have hp:=J.2.1
        exact h.1 (by omega)
    obtain ⟨a,b,ha,hb,haz,hbz,hab⟩:=quadratic_roots P Q h.1 hd
    exact ⟨a,b,ha,hb,hab,haz,hbz,(torsion_case_root_iff ha hb haz hbz).mp h⟩
  · rintro ⟨a,b,ha,hb,hab,haz,hbz,H⟩
    exact (torsion_case_root_iff ha hb haz hbz).mpr H

/-- Complete original OQ29(1), under its stated restriction Q≠0 and
    positive-index recurrence (3) n≥1; also every-level classification. -/
theorem original_classification (W:WardTheorem) (L:LucasInput) {P Q:ℤ} {f:Seq}
    (R:Rec P Q f) (hn:Nonzero f) (hQ:Q≠0) :
    (Binomid f ↔ P*f 0=f 1 ∨ Geometric f ∨
      ∃ r C,RootTorsionCase P Q r C ∧ FiniteBlock f r) ∧
    (AllLevel f ↔ P*f 0=f 1 ∨ Geometric f ∨
      ∃ r C,RootTorsionCase P Q r C ∧ FiniteRect f r) := by
  constructor
  · have H := literal_binomid (ward_input_of W) L R hn
    simp only [LiteralBinClass,if_neg hQ] at H
    simpa only [torsion_iff_root_case] using H
  · have H := literal_alllevel (ward_input_of W) L R hn
    simp only [LiteralLevelClass,if_neg hQ] at H
    simpa only [torsion_iff_root_case] using H

/-- Complete broadened convention in the original note, corrected at the
    Q=0 tail. Literal recurrence with arbitrary initial two terms. -/
theorem classification_all_Q (W:WardTheorem) (L:LucasInput) {P Q:ℤ} {f:Seq}
    (R:Rec P Q f) (hn:Nonzero f) :
    (Binomid f ↔ LiteralBinClass P Q f) ∧
    (AllLevel f ↔ LiteralLevelClass P Q f) :=
  ⟨literal_binomid (ward_input_of W) L R hn,literal_alllevel (ward_input_of W) L R hn⟩

/-- Full result under the intended integral n=0 initialization. -/
theorem classification_initialized (W:WardTheorem) (L:LucasInput) {P Q:ℤ} {F:Seq}
    (R:Rec P Q F) (hn:Nonzero (pos F)) :
    (Binomid (pos F) ↔ InitBinClass P Q F) ∧
    (AllLevel (pos F) ↔ InitLevelClass P Q F) :=
  ⟨initialized_binomid (ward_input_of W) L R hn,initialized_alllevel (ward_input_of W) L R hn⟩

/-- Both implication questions have negative answers in genuine order two,
    QF(0)≠0, with all positive-index terms nonzero. -/
theorem source_counterexample :
    ∃ (P Q:ℤ) (F:Seq), Rec P Q F ∧ Q*F 0≠0 ∧ Nonzero (pos F) ∧
      ¬RationalGeometric (pos F) ∧ Binomid (pos F) ∧
      AllLevel (pos F) ∧ ¬Divisible (pos F) :=
  ⟨2,4,counterExt,counter_ext_rec,by norm_num [counterExt],counter_nonzero,
    counter_genuine_two,counter_alllevel.1,counter_alllevel,counter_not_divisible⟩

/-- Positive companion has exact rational recurrence order three. -/
theorem positive_companion :
    ∃ g:Seq, (∀ n,0<g n) ∧ (∀ n,g (n+3)=8*g n) ∧ AllLevel g ∧
      ¬Divisible g ∧ ¬RationalGeometric g ∧ (∀ P Q:ℚ,¬RationalRec P Q g) :=
  ⟨positiveCounter,positive_counter_positive,positive_counter_drift,
    positive_counter_alllevel,positive_counter_not_divisible,
    positive_counter_not_order_one,positive_counter_not_order_two⟩

/-- The broader manuscript's unconditional Q=0 assertion needs correction,
    even before asking about every-level integrality. -/
theorem index_regression :
    Rec 1 0 literalBad ∧ Nonzero literalBad ∧ ¬Binomid literalBad ∧
    ¬AllLevel literalBad ∧ ¬∃ F:Seq,Rec 1 0 F ∧ pos F=literalBad :=
  ⟨literal_bad_rec,literal_bad_nonzero,literal_bad_not_binomid,
    fun h=>literal_bad_not_binomid h.1,literal_bad_no_extension⟩
end SB

#print axioms SB.original_classification
#print axioms SB.classification_all_Q
#print axioms SB.classification_initialized
#print axioms SB.source_counterexample
#print axioms SB.positive_companion
#print axioms SB.index_regression
#print axioms SB.finite_test_term_bound
#print axioms SB.torsion_iff_root_case
#print axioms SB.torsion_drift
#print axioms SB.first_zero_gap
#print axioms SB.prime_obstruction
#print axioms SB.alllevel_iff_rect
#print axioms SB.ward_input_of
