import Mathlib.NumberTheory.Zsqrtd.QuadraticReciprocity
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

namespace Jordan
open Module GaussianInt
noncomputable section
abbrev G := GaussianInt
abbrev J := Ideal G

def delta : G := ⟨1,1⟩
def N (z : G) := z.norm.natAbs
def principal (z : G) : J := Ideal.span {z}
def gen (A : J) : G := Submodule.IsPrincipal.generator A

lemma span_gen (A : J) : principal (gen A) = A :=
  Submodule.IsPrincipal.span_singleton_generator A

lemma prime_gen {A : J} (h : Prime A) : Prime (gen A) := by
  have hz : gen A ≠ 0 := by
    intro he
    have := span_gen A
    rw [he, principal, Ideal.span_singleton_eq_bot.mpr rfl] at this
    exact h.ne_zero this.symm
  rw [← Ideal.span_singleton_prime hz]
  exact show (principal (gen A)).IsPrime by rw [span_gen]; exact Ideal.isPrime_of_prime h

def coords : G ≃+ (Fin 2 → ℤ) where
  toFun z := ![z.re,z.im]
  invFun f := ⟨f 0, f 1⟩
  left_inv _ := rfl
  right_inv f := by funext i; fin_cases i <;> rfl
  map_add' x y := by funext i; fin_cases i <;> rfl

def basis : Basis (Fin 2) ℤ G := Basis.ofEquivFun coords.toIntLinearEquiv
scoped instance : Free ℤ G := Free.of_basis basis
scoped instance : Module.Finite ℤ G := Module.Finite.of_basis basis

lemma re_repr (z : G) : basis.repr z 0 = z.re := by
  rw [basis, Basis.ofEquivFun_repr_apply]
  rfl
lemma im_repr (z : G) : basis.repr z 1 = z.im := by
  rw [basis, Basis.ofEquivFun_repr_apply]
  rfl

/-- Multiplication by a+bi in the standard integral basis. -/
lemma norm_principal (z : G) : Ideal.absNorm (principal z) = N z := by
  have a : basis 0 = (⟨1,0⟩ : G) := by
    apply Zsqrtd.ext
    · rw [← re_repr, Basis.repr_self]; simp
    · rw [← im_repr, Basis.repr_self]; simp
  have b : basis 1 = (⟨0,1⟩ : G) := by
    apply Zsqrtd.ext
    · rw [← re_repr, Basis.repr_self]; simp
    · rw [← im_repr, Basis.repr_self]; simp
  rw [principal, Ideal.absNorm_span_singleton, Algebra.norm_eq_matrix_det basis, Matrix.det_fin_two]
  simp only [Algebra.leftMulMatrix_eq_repr_mul, re_repr, im_repr, a, b,
    Zsqrtd.re_mul, Zsqrtd.im_mul, N, Zsqrtd.norm_def]
  simp

lemma norm_gen (A : J) : Ideal.absNorm A = N (gen A) := by
  rw [← norm_principal, span_gen]

lemma norm_cast (z : G) : (N z : G) = z * star z := by
  rw [N, natCast_natAbs_norm, Zsqrtd.norm_eq_mul_conj]

lemma norm_pos {z : G} (h : z ≠ 0) : 0 < N z := by
  rw [N,Nat.pos_iff_ne_zero, Ne, Int.natAbs_eq_zero, GaussianInt.norm_eq_zero]
  exact h

lemma norm_nat (r : ℕ) : N (r : G) = r^2 := by
  simp [N, Zsqrtd.norm_natCast, Int.natAbs_mul, pow_two]

lemma assoc_norm {z u : G} (hz : z ≠ 0) (h : z ∣ u) (he : N z = N u) : Associated z u := by
  obtain ⟨a,rfl⟩ := h
  have he' : N z * N a = N z * 1 := by
    rw [mul_one]
    simpa [N, Zsqrtd.norm_mul, Int.natAbs_mul] using he.symm
  have hu := Zsqrtd.norm_eq_one_iff.mp (Nat.eq_of_mul_eq_mul_left (norm_pos hz) he')
  exact ⟨hu.unit, rfl⟩

lemma equal_norm {z u : G} (hz : Prime z) (h : N z = N u) :
    Associated z u ∨ Associated z (star u) := by
  have hd : z ∣ u * star u := by rw [← norm_cast, ← h, norm_cast]; exact dvd_mul_right _ _
  rcases hz.dvd_or_dvd hd with a|a
  · exact Or.inl (assoc_norm hz.ne_zero a h)
  · exact Or.inr (assoc_norm hz.ne_zero a (by rw [h, N, N, Zsqrtd.norm_conj]))

lemma sq_mod (x : ℤ) : (x*x)%4 = x%2 := by
  rw [Int.mul_emod]
  have h : 0 ≤ x%4 := by omega
  have h' : x%4 < 4 := by omega
  rw [← Int.emod_emod_of_dvd x (by decide : (2:ℤ) ∣ 4)]
  interval_cases x%4 <;> norm_num

lemma odd_norm {z : G} (h : ¬ delta ∣ z) : N z = 4*(N z / 4)+1 := by
  have hd : z.re%2 ≠ z.im%2 := by
    intro he
    apply h
    refine ⟨⟨(z.re+z.im)/2, (z.im-z.re)/2⟩, ?_⟩
    apply Zsqrtd.ext <;> simp [delta, Zsqrtd.re_mul,Zsqrtd.im_mul] <;> omega
  have hm : z.norm % 4 = 1 := by
    rw [Zsqrtd.norm_def]
    simp only [one_mul,neg_mul,sub_neg_eq_add]
    rw [Int.add_emod, sq_mod, sq_mod]
    omega
  have hc : (N z : ℤ) = z.norm := abs_natCast_norm _
  omega

/-- A Gaussian prime divides a rational prime. Index divides the square
of that prime, with equality only for a rational generator up to a unit. -/
lemma prime_shape {z : G} (hz : Prime z) :
    (N z).Prime ∨ ∃ p : ℕ, p.Prime ∧ p%4 = 3 ∧ N z = p^2 := by
  let l := (N z).primeFactorsList
  have hd : z ∣ (l.map (fun n : ℕ => (n:G))).prod := by
    rw [← Nat.cast_list_prod, Nat.prod_primeFactorsList (norm_pos hz.ne_zero).ne', norm_cast]
    exact dvd_mul_right _ _
  obtain ⟨y,hy,hzy⟩ := hz.dvd_prod_iff.mp hd
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hy
  have hpr := Nat.prime_of_mem_primeFactorsList hp
  have hdiv : N z ∣ p^2 := by
    rw [← norm_nat]
    obtain ⟨w,hw⟩ := hzy
    rw [hw]
    exact ⟨N w, by simp [N, Zsqrtd.norm_mul, Int.natAbs_mul]⟩
  obtain ⟨k,hk,hk'⟩ := (Nat.dvd_prime_pow hpr).mp hdiv
  interval_cases k
  · exact (hz.not_unit (Zsqrtd.norm_eq_one_iff.mp (hk'.trans (pow_zero _)))).elim
  · exact Or.inl (by rwa [hk', pow_one])
  · have h : Associated z (p:G) := assoc_norm hz.ne_zero hzy (by rw [norm_nat, hk'])
    haveI : Fact p.Prime := ⟨hpr⟩
    exact Or.inr ⟨p,hpr, (prime_iff_mod_four_eq_three_of_nat_prime p).mp (h.prime hz),hk'⟩

end
end Jordan
