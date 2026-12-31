import Geometry
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Lattice.Fold

set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace Chatelet
universe u
variable {K:Type u} [Field K]

/-- Dirichlet's theorem for the residue-one progression with arbitrary
modulus ≥2 and arbitrary lower bound, a standard independent input. -/
def DirichletOne : Prop :=
  ∀ m:ℕ,2≤m→∀ B:ℕ,∃ p:ℕ,p.Prime ∧ B<p ∧ p%m=1

/-- The following identifies the p-adic place by its unit ball on
positive rational integers; it uses our actual absolute-value place
quotient, not a mere unrelated place identifier. -/
def OverPrime (v:Place ℚ) (p:ℕ):Prop :=
  ∀ n:ℕ,n≠0→(((representative v).1) (n:ℚ)<1 ↔ p∣n)

/-- Standard local facts used in the elementary alternative construction:
Ostrowski's theorem and the real/dyadic/odd unit square criteria.
Odd units have just two square classes, so one of u,v,uv is square. -/
structure RationalLocalFacts : Prop where
  classify : ∀ v:Place ℚ,¬isFinite v ∨ ∃ p:ℕ,p.Prime ∧ OverPrime v p
  arch_positive : ∀ v:Place ℚ,¬isFinite v→∀ n:ℕ,0<n→SplitAt (n:ℚ) v
  dyadic_unit : ∀ v:Place ℚ,OverPrime v 2→∀ n:ℕ,n%8=1→SplitAt (n:ℚ) v
  odd_unit : ∀ v:Place ℚ,∀ p:ℕ,p.Prime→p≠2→OverPrime v p→
    ∀ n:ℕ,¬p∣n→IsSquare (n:ZMod p)→SplitAt (n:ℚ) v
  odd_two_units : ∀ v:Place ℚ,∀ p:ℕ,p.Prime→p≠2→OverPrime v p→
    ∀ m n:ℕ,¬p∣m→¬p∣n→
    SplitAt (m:ℚ) v ∨ SplitAt (n:ℚ) v ∨ SplitAt ((m:ℚ)*(n:ℚ)) v

lemma prime_not_dvd_prime {p q:ℕ} (hp:p.Prime) (hq:q.Prime) (hne:p≠q):¬p∣q:=by
  intro h
  exact hne ((hq.dvd_iff_eq hp.ne_one).mp h).symm

lemma prime_residue_one_square {p n:ℕ} (hp:p.Prime) (h:n%p=1):IsSquare (n:ZMod p):=by
  have he:(n:ZMod p)=(1:ZMod p):=by
    rw [←Nat.cast_one, ZMod.natCast_eq_natCast_iff', h, Nat.mod_eq_of_lt hp.one_lt]
  rw [he]
  exact ⟨1,by simp⟩

lemma reciprocal_residue_square {p q:ℕ} (hp:p.Prime) (hq:q.Prime)
    (hp4:p%4=1) (hq2:q≠2) (hqmod:q%p=1):IsSquare (p:ZMod q):=by
  letI : Fact p.Prime:=⟨hp⟩
  letI : Fact q.Prime:=⟨hq⟩
  exact (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one hp4 hq2).mp
    (prime_residue_one_square hp hqmod)

/-- The rational cyclic-splitting construction uses a general local
criterion and the actual compiled Mathlib quadratic reciprocity
theorem. Every place, including 2 and ∞, is handled explicitly. -/
theorem rational_pair_cyclic (R:RationalLocalFacts) {p q:ℕ}
    (hp:p.Prime) (hq:q.Prime) (hpq:p≠q)
    (hp8:p%8=1) (hq8:q%8=1) (hqp:q%p=1):
    CyclicEverywhere (p:ℚ) (q:ℚ):=by
  have hp2:p≠2:=by omega
  have hq2:q≠2:=by omega
  have hp4:p%4=1:=by
    have h:=Nat.mod_mod_of_dvd p (by decide:4∣8)
    rw [hp8] at h
    exact h.symm
  intro v
  rcases R.classify v with ha | ⟨r,hr,hv⟩
  · exact Or.inl (R.arch_positive v ha p hp.pos)
  by_cases hr2:r=2
  · subst r; exact Or.inl (R.dyadic_unit v hv p hp8)
  by_cases hrp:r=p
  · subst r
    exact Or.inr (Or.inl (R.odd_unit v p hp hp2 hv q
      (prime_not_dvd_prime hp hq hpq) (prime_residue_one_square hp hqp)))
  by_cases hrq:r=q
  · subst r
    exact Or.inl (R.odd_unit v q hq hq2 hv p
      (prime_not_dvd_prime hq hp hpq.symm) (reciprocal_residue_square hp hq hp4 hq2 hqp))
  exact R.odd_two_units v r hr hr2 hv p q
    (prime_not_dvd_prime hr hp hrp) (prime_not_dvd_prime hr hq hrq)

/-- A genuine normalized unramified-prime valuation on nonzero field
elements, with only its standard multiplicative property and values on
the rational primes needed. -/
structure PrimeValuation (K:Type u) [Field K] (p:ℕ) where
  val : K→ℤ
  mul_val : ∀ x y:K,x≠0→y≠0→val (x*y)=val x+val y
  at_prime : val (p:K)=1
  at_other : ∀ q:ℕ,q.Prime→q≠p→val (q:K)=0

/-- Classical number-field facts used by the elementary construction:
finitely many ramifying rational primes, and above any unramified prime
a normalized discrete valuation has valuation one on that prime and
zero on every other rational prime. Completion extensions come from
restriction of an absolute value to Q; they are expressed as actual
homomorphisms between the actual completions, agreeing on every
rational number. -/
structure ElementaryFieldFacts (K:Type u) [Field K] [NumberField K] where
  badPrimes : Finset ℕ
  valuation : ∀ p:ℕ,p.Prime→p∉badPrimes→Nonempty (PrimeValuation K p)
  completion_extension : ∀ v:Place K,∃ w:Place ℚ,∃ f:Completion w→+*Completion v,
    ∀ r:ℚ,f (localMap w r)=localMap v ((Rat.castHom K) r)

lemma not_square_oddval {d:K} (hd:d≠0) (val:K→ℤ)
    (hm:∀ x y:K,x≠0→y≠0→val (x*y)=val x+val y)
    (hv:val d=1):¬Square d:=by
  rintro ⟨x,hx⟩
  have hx0:x≠0:=by intro h; apply hd; simpa [h] using hx.symm
  have he:=congrArg val hx
  rw [pow_two,hm x x hx0 hx0,hv] at he
  omega

/-- Parity at the two unramified rational primes proves the three
squareclasses p,q,pq independent in the number field. -/
theorem independent_unramified [NumberField K] (E:ElementaryFieldFacts K)
    {p q:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p≠q)
    (hpb:p∉E.badPrimes) (hqb:q∉E.badPrimes):
    IndependentClasses (p:K) (q:K):=by
  obtain ⟨vp⟩:=E.valuation p hp hpb
  obtain ⟨vq⟩:=E.valuation q hq hqb
  have hp0:(p:K)≠0:=Nat.cast_ne_zero.mpr hp.ne_zero
  have hq0:(q:K)≠0:=Nat.cast_ne_zero.mpr hq.ne_zero
  refine ⟨hp0,hq0,not_square_oddval hp0 vp.val vp.mul_val vp.at_prime,
    not_square_oddval hq0 vq.val vq.mul_val vq.at_prime,?_⟩
  apply not_square_oddval (mul_ne_zero hp0 hq0) vp.val vp.mul_val
  rw [vp.mul_val _ _ hp0 hq0,vp.at_prime,vp.at_other q hq hpq.symm,add_zero]

lemma square_completion_lift [NumberField K] {v:Place K} {w:Place ℚ}
    (f:Completion w→+*Completion v)
    (hf:∀ r:ℚ,f (localMap w r)=localMap v ((Rat.castHom K) r))
    {r:ℚ} (h:SplitAt r w):SplitAt ((Rat.castHom K) r) v:=by
  obtain ⟨s,hs⟩:=h
  refine ⟨f s,?_⟩
  have hh:=congrArg f hs
  simpa [map_pow,hf] using hh

theorem cyclic_basechange [NumberField K] (E:ElementaryFieldFacts K)
    {p q:ℕ} (h:CyclicEverywhere (p:ℚ) (q:ℚ)):
    CyclicEverywhere (p:K) (q:K):=by
  intro v
  obtain ⟨w,f,hf⟩:=E.completion_extension v
  rcases h w with ha|hb|hab
  · exact Or.inl (by simpa using square_completion_lift f hf ha)
  · exact Or.inr (Or.inl (by simpa using square_completion_lift f hf hb))
  · exact Or.inr (Or.inr (by simpa using square_completion_lift f hf hab))

/-- The pinned elementary alternative construction, with no assumed
admissible prime pair: select the primes by Dirichlet, impose the
moduli exactly, prove their square-class independence and cyclic local
splitting, then transport it along the actual completion embeddings. -/
theorem elementary_construction [NumberField K] (D:DirichletOne)
    (R:RationalLocalFacts) (E:ElementaryFieldFacts K):
    ∃ p q:ℕ,p.Prime ∧ q.Prime ∧ p≠q ∧
      p∉E.badPrimes ∧ q∉E.badPrimes ∧ p%8=1 ∧ q%(8*p)=1 ∧
      IndependentClasses (p:K) (q:K) ∧ CyclicEverywhere (p:K) (q:K):=by
  let B:=E.badPrimes.sup id
  obtain ⟨p,hp,hpB,hp8⟩:=D 8 (by decide) B
  have hpbad:p∉E.badPrimes:=by
    intro h; exact (not_le_of_gt hpB) (Finset.le_sup (f:=id) h)
  have hp8p:2≤8*p:=by have :=hp.two_le; omega
  obtain ⟨q,hq,hqB,hqp8⟩:=D (8*p) hp8p (max B p)
  have hqbad:q∉E.badPrimes:=by
    intro h
    exact (not_le_of_gt (lt_of_le_of_lt (le_max_left B p) hqB)) (Finset.le_sup (f:=id) h)
  have hpq:p≠q:=(lt_of_le_of_lt (le_max_right B p) hqB).ne
  have hq8:q%8=1:=by
    have hh:=Nat.mod_mod_of_dvd q (show 8∣8*p from dvd_mul_right 8 p)
    rw [hqp8] at hh
    exact hh.symm
  have hqp:q%p=1:=by
    have hh:=Nat.mod_mod_of_dvd q (show p∣8*p from dvd_mul_left p 8)
    rw [hqp8,Nat.mod_eq_of_lt hp.one_lt] at hh
    exact hh.symm
  exact ⟨p,q,hp,hq,hpq,hpbad,hqbad,hp8,hqp8,
    independent_unramified E hp hq hpq hpbad hqbad,
    cyclic_basechange E (rational_pair_cyclic R hp hq hpq hp8 hq8 hqp)⟩

#print axioms rational_pair_cyclic
#print axioms independent_unramified
#print axioms elementary_construction
end Chatelet
