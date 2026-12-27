import Jordan.NormCounts
import Jordan.Schedule
import Jordan.Uniform

/-! J. H. Jordan, Covering classes of residues (1967), p. 517, Question 2.
The absolute-value condition is expressed using the squared modulus. -/
namespace Jordan
open Finset UniqueFactorizationMonoid
open scoped Classical

private theorem avoid_factored {I P : Type} [Fintype I] [Fintype P]
    (a m : I → G) (A : P → J) (e : I → P → ℕ)
    (hA : Function.Injective A) (hp : ∀ p, Prime (A p))
    (ho : ∀ p, ¬delta ∣ gen (A p))
    (hprod : ∀ i, (∏ p, A p ^ e i p) = principal (m i))
    (hu : ∀ i, ¬IsUnit (m i)) (hd : Pairwise fun i j => ¬Associated (m i) (m j)) :
    ∃ z : G, ∀ i, ¬ m i ∣ z - a i := by
  let L := fun p => univ.sup (fun i => e i p)
  have hL (i p) : e i p ≤ L p := le_sup (f := fun j => e j p) (mem_univ i)
  have hn (p) := norm_index (hp p) (ho p)
  let B : Boxes I P G := {
    n := fun p => Ideal.absNorm (A p) / 4
    pos := fun p => (hn p).1
    e := e
    inj := by
      intro i j he
      by_contra h
      apply hd h
      apply Ideal.span_singleton_eq_span_singleton.mp
      change principal (m i) = principal (m j)
      rw [← hprod i, ← hprod j, he]
    proper := by
      intro i
      by_contra! h
      have he (p) : e i p = 0 := Nat.eq_zero_of_le_zero (h p)
      apply hu i
      apply Ideal.span_singleton_eq_top.mp
      change principal (m i) = ⊤
      rw [← hprod i]
      simp [he,Ideal.one_eq_top]
    test := fun i p x => x - a i ∈ A p ^ e i p
    trivial := by
      intro i p x h
      rw [h,pow_zero,Ideal.one_eq_top]
      exact Submodule.mem_top
    uniform := by
      intro p
      obtain ⟨u,h⟩ := residues (hn p).2 (L p)
      exact ⟨u,fun i hi => h _ (hL i p) hi _⟩ }
  have hc : B.Counts := by
    intro n _
    apply norm_count A hA hp
    intro p h
    rw [← norm_gen, (hn p).2, show Ideal.absNorm (A p) / 4 = n from (mem_filter.mp h).2]
  obtain ⟨y,hy⟩ := Boxes.uncovered hc
  have hpair : Pairwise fun p q => IsCoprime (A p ^ L p) (A q ^ L q) := by
    intro p q h
    haveI : (A p).IsMaximal := (Ideal.isPrime_of_prime (hp p)).isMaximal (hp p).ne_zero
    haveI : (A q).IsMaximal := (Ideal.isPrime_of_prime (hp q)).isMaximal (hp q).ne_zero
    exact (Ideal.isCoprime_of_isMaximal (fun eq => h (hA eq))).pow
  obtain ⟨z,hz⟩ := Ideal.exists_forall_sub_mem_ideal (I := fun p => A p ^ L p) hpair y
  refine ⟨z,fun i h => hy i (fun p => ?_)⟩
  have hle : principal (m i) ≤ A p ^ e i p := by
    rw [← hprod i]
    exact Ideal.dvd_iff_le.mp (dvd_prod_of_mem (fun q => A q ^ e i q) (mem_univ p))
  have h1 : z - a i ∈ A p ^ e i p := hle (Ideal.mem_span_singleton.mpr h)
  have h2 : z - y p ∈ A p ^ e i p :=
    (Ideal.dvd_iff_le.mp (pow_dvd_pow (A p) (hL i p))) (hz p)
  change y p - a i ∈ A p ^ e i p
  convert (A p ^ e i p).sub_mem h1 h2 using 1
  abel

/-- Every finite system of odd nonunit Gaussian moduli, pairwise distinct up
to units, leaves a Gaussian integer uncovered, for arbitrary centers. -/
theorem avoiding {I : Type} [Finite I] (a m : I → GaussianInt)
    (hodd : ∀ i, ¬ (⟨1,1⟩ : GaussianInt) ∣ m i)
    (hu : ∀ i, ¬IsUnit (m i))
    (hd : Pairwise fun i j => ¬Associated (m i) (m j)) :
    ∃ z : GaussianInt, ∀ i, ¬ m i ∣ z - a i := by
  letI := Fintype.ofFinite I
  have hz (i) : principal (m i) ≠ 0 := by
    intro h
    obtain he := Ideal.span_singleton_eq_bot.mp h
    exact hodd i (he.symm ▸ dvd_zero _)
  let f := fun i => normalizedFactors (principal (m i))
  let s := univ.biUnion fun i => (f i).toFinset
  have hsub (i) : (f i).toFinset ⊆ s :=
    fun _ h => mem_biUnion.mpr ⟨i,mem_univ _,h⟩
  have hmem (p : s) : ∃ i, p.val ∈ f i := by
    obtain ⟨i,_,h⟩ := mem_biUnion.mp p.property
    exact ⟨i,Multiset.mem_toFinset.mp h⟩
  refine avoid_factored a m (fun p : s => p.val) (fun i p => (f i).count p.val)
    Subtype.val_injective ?_ ?_ ?_ hu hd
  · intro p
    obtain ⟨i,hi⟩ := hmem p
    exact prime_of_normalized_factor _ hi
  · intro p h
    obtain ⟨i,hi⟩ := hmem p
    have hle : principal (m i) ≤ principal (gen p.val) := by
      rw [span_gen]
      exact Ideal.dvd_iff_le.mp (dvd_of_mem_normalizedFactors hi)
    have hdiv : gen p.val ∣ m i :=
      Ideal.mem_span_singleton.mp ((Ideal.span_singleton_le_iff_mem _).mp hle)
    exact hodd i (h.trans hdiv)
  · intro i
    rw [prod_coe_sort s (fun p => p ^ (f i).count p),
      ← prod_multiset_count_of_subset _ _ (hsub i)]
    exact associated_iff_eq.mp (prod_normalizedFactors (hz i))

/-- Negative answer to Jordan's Question 2. The norm is |m|². -/
theorem jordan_question_two {I : Type} [Finite I] (a m : I → GaussianInt)
    (hsize : ∀ i, 1 < (m i).norm)
    (hd : Pairwise fun i j => ¬Associated (m i) (m j))
    (hodd : ∀ i, ¬ (⟨1,1⟩ : GaussianInt) ∣ m i) :
    ¬ ∀ z : GaussianInt, ∃ i, m i ∣ z - a i := by
  have hu (i) : ¬IsUnit (m i) :=
    fun h => (hsize i).ne' ((Zsqrtd.norm_eq_one_iff' (by decide) _).mpr h)
  obtain ⟨z,hz⟩ := avoiding a m hodd hu hd
  intro h
  obtain ⟨i,hi⟩ := h z
  exact hz i hi

#print axioms avoiding
#print axioms jordan_question_two

end Jordan
