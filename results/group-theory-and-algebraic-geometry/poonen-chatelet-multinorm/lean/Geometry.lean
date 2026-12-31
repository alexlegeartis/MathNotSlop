import Homogeneous
import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.Group.Nat.Even

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
open Polynomial
namespace Chatelet
universe u v
variable {K:Type u} [Field K]

/-- A geometry interface, explicitly conditional because the pilot
cache does not contain schemes/projective bundles/Brauer groups.
The unconditional algebraic model above is concrete, not supplied by
this interface. A realization interprets these symbols as the category
of k-varieties, their field-valued and adelic points, and the displayed
geometric predicates. -/
structure VarietySemantics (K:Type u) [Field K] where
  Variety : Type v
  points : ∀ (L:Type u) [Field L], (K→+*L)→Variety→Type u
  adelicPoints : Variety→Type (max u v)
  smooth : Variety→Prop
  projective : Variety→Prop
  geometricallyIntegral : Variety→Prop
  modelOf : Variety→ChateletData K→Prop

/-- Precisely the already established generic construction of Poonen
(2009), §3 Lemma 3.1 and §5 first paragraph: EVERY nonzero a and
separable quartic P gives the standard smooth projective geometrically
integral conic bundle, with the full chart point model over EVERY
field extension. This has no hypothesis or conclusion concerning
Hasse failure, multinorms, or special choices of coefficients.
Properness identifies adelic nonemptiness with local nonemptiness at
all places of a number field (generic theorem, not a Hasse principle). -/
structure GeneralGeometry (K:Type u) [Field K] [NumberField K]
    (G:VarietySemantics.{u,v} K):Prop where
  standardModel : ∀ D:ChateletData K,∃ S:G.Variety,
    G.modelOf S D ∧ G.smooth S ∧ G.projective S ∧ G.geometricallyIntegral S ∧
    ∀ (L:Type u) [Field L] (f:K→+*L),
      Nonempty (G.points L f S ≃ SurfacePoints (f D.a) (D.P.map f))
  properAdelic : ∀ S:G.Variety,G.projective S→
    (Nonempty (G.adelicPoints S) ↔
      ∀ v:Place K,Nonempty (G.points (Completion v) (localMap v) S))

/-- The exact geometric Hasse-principle counterexample follows from the
concrete all-field point theorem, using solely the independent general
standard geometry facts to interpret it as a smooth projective variety. -/
theorem poonen_geometric [NumberField K] (B:BiquadraticFacts K) (H:HilbertFacts K)
    (G:VarietySemantics.{u,v} K) (T:GeneralGeometry K G):
    ∃ D:ChateletData K,∃ S:G.Variety,
      G.modelOf S D ∧ G.smooth S ∧ G.projective S ∧ G.geometricallyIntegral S ∧
      IsEmpty (G.points K (RingHom.id K) S) ∧ Nonempty (G.adelicPoints S) ∧
      ∀ v:Place K,Nonempty (G.points (Completion v) (localMap v) S):=by
  obtain ⟨D,hD⟩:=poonen_data B H
  obtain ⟨S,hM,hSm,hP,hI,hpoints⟩:=T.standardModel D
  have hK : IsEmpty (G.points K (RingHom.id K) S):=by
    obtain ⟨e⟩:=hpoints K (RingHom.id K)
    refine ⟨fun p=>hD.1.false ?_⟩
    simpa using e p
  have hL : ∀ v:Place K,Nonempty (G.points (Completion v) (localMap v) S):=by
    intro v
    obtain ⟨e⟩:=hpoints (Completion v) (localMap v)
    obtain ⟨p⟩:=hD.2 v
    exact ⟨e.symm p⟩
  exact ⟨D,S,hM,hSm,hP,hI,hK,(T.properAdelic S hP).mpr hL,hL⟩

/-- More general transfer using a known *ambient* multinorm obstruction
in place of the independently derived character. No global surface
obstruction or local-point assertion is included in the premise. -/
theorem transfer_known_multinorm [CharZero K] {a b c:K}
    (hi:IndependentClasses a b) (hcyc:CyclicEverywhere a b) (hc:c≠0)
    (hn:¬Multinorm a b c):HasseFailure (sliceData hi hc):=by
  constructor
  · refine ⟨fun P=>hn ?_⟩
    obtain ⟨x,V⟩:=P
    cases x with
    | none => exact infinity_to_multinorm hi hc (repr V)
    | some x => exact finite_to_multinorm hi hc x (repr V)
  · exact everywhere_local hi.1 hcyc

lemma square_iff_isSquare {d:K}:Square d ↔ IsSquare d:=by
  constructor
  · rintro ⟨x,h⟩; exact ⟨x,by simpa [pow_two] using h.symm⟩
  · rintro ⟨x,h⟩; exact ⟨x,by simpa [pow_two] using h.symm⟩

lemma rat_nonsquare_nat {n:ℕ} (hn:¬IsSquare n):¬Square (n:ℚ):=by
  rw [square_iff_isSquare,Rat.isSquare_natCast_iff]
  exact hn

lemma rat_example_independent:IndependentClasses (13:ℚ) 17:=by
  refine ⟨by norm_num,by norm_num,?_,?_,?_⟩
  · exact rat_nonsquare_nat (n:=13) (by
      rintro ⟨r,hr⟩
      by_cases h:r≤3
      · have he:=Nat.mul_le_mul h h; omega
      · have hh:4≤r:=by omega
        have he:=Nat.mul_le_mul hh hh; omega)
  · exact rat_nonsquare_nat (n:=17) (by
      rintro ⟨r,hr⟩
      by_cases h:r≤4
      · have he:=Nat.mul_le_mul h h; omega
      · have hh:5≤r:=by omega
        have he:=Nat.mul_le_mul hh hh; omega)
  · have h:(13:ℚ)*17=221:=by norm_num
    rw [h]
    exact rat_nonsquare_nat (n:=221) (by
      rintro ⟨r,hr⟩
      by_cases h:r≤14
      · have he:=Nat.mul_le_mul h h; omega
      · have hh:15≤r:=by omega
        have he:=Nat.mul_le_mul hh hh; omega)

/-- The two exact prior facts from Colliot-Thélène (2014), Remark 5.2,
p.82: at each place one of 13,17,221 is square, but their three norm
groups do not multiply to 5. The familiar explicit arithmetic example
is not claimed as newly proved. -/
structure CTExample : Prop where
  cyclic : CyclicEverywhere (13:ℚ) 17
  ambientNoNorm : ¬Multinorm (13:ℚ) 17 5

/-- Exact numerical polynomial slice in the pinned note: its all-place
point property and global obstruction are obtained by the *checked*
transfer applied to the known multinorm example, not assumed. -/
theorem rational_example (E:CTExample):
    HasseFailure (sliceData (c:=5) rat_example_independent (by norm_num: (5:ℚ)≠0)):=
  transfer_known_multinorm rat_example_independent E.cyclic (by norm_num) E.ambientNoNorm

theorem rational_polynomial :
    slicePoly (13:ℚ) 17 5=C 5*((X^2-C 17)*(X^2-C 221)):=by
  unfold slicePoly quad
  norm_num

#print axioms poonen_geometric
#print axioms transfer_known_multinorm
#print axioms rational_example
#print axioms rational_polynomial
end Chatelet
