import PorodRosenthal.OddUpper
import PorodRosenthal.Lower
import PorodRosenthal.Prize

/-! # Lower bounds on the positive half-lattice

On this side all the terms in the pole expansion have the same sign.
A block of R poles suffices for separated bands, a single pole for the far node.
-/

noncomputable section
open Finset Real
namespace PorodRosenthal.Half

variable {ι : Type*} [DecidableEq ι] {x : ι → ℤ} {s : Finset ι}
variable {m n d R p : ℕ} {u : ℝ}

def factors (m r : ℕ) := ∏ h ∈ range m, (A h + A r)

def divisor (x : ι → ℤ) (s : Finset ι) (r : ℕ) := ∏ i ∈ s, (A r + (x i : ℝ))

omit [DecidableEq ι] in
lemma divisor_pos (h : ∀ i ∈ s, 0 ≤ x i) (r : ℕ) : 0 < divisor x s r :=
  prod_pos fun i hi => add_pos_of_pos_of_nonneg (A_pos _) (by exact_mod_cast h i hi)

private lemma pole_formula (hx : Function.Injective x) (h : ∀ i ∈ s, 0 ≤ x i)
    (hc : m+1 < s.card) (r : ℕ) :
    dd x s (fun z => poly m z * piece r z) =
      (-1 : ℝ)^s.card * factors m r / divisor x s r := by
  induction m generalizing s with
  | zero =>
    have hp : (fun z => poly 0 z * piece r z) = piece r := by funext z; simp [poly]
    have hh (i : ι) (hi : i ∈ s) : |(x i : ℝ)| = 1 * x i := by
      rw [one_mul, abs_of_nonneg (by exact_mod_cast h i hi : (0 : ℝ) ≤ x i)]
    have hg : (∏ i ∈ s, (A r + |(x i : ℝ)|)) = divisor x s r :=
      prod_congr rfl fun i hi => by rw [hh i hi, one_mul]
    rw [hp, piece_side hx hc r hh, hg, show factors 0 r = 1 by simp [factors], mul_one]
    have he : (-1 : ℝ)^s.card = (-1 : ℝ)^(s.card-1)*(-1) := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    rw [he]
    ring
  | succ m ih =>
    obtain ⟨j,hj⟩ := card_pos.mp (show 0 < s.card by omega)
    have h₁ := ih h (by omega)
    have h₂ := ih (s := s.erase j) (fun i hi => h i (mem_of_mem_erase hi))
      (by rw [card_erase_of_mem hj]; omega)
    have hp : (fun z => poly (m+1) z * piece r z) =
        (fun z : ℤ => (A m - (z : ℝ)) * (poly m z * piece r z)) := by
      funext z
      simp only [poly, prod_range_succ]
      ring
    have hf : factors (m+1) r = factors m r * (A m + A r) := prod_range_succ _ _
    have hg : divisor x s r = (A r + (x j : ℝ)) * divisor x (s.erase j) r :=
      (mul_prod_erase _ (fun i => A r + (x i : ℝ)) hj).symm
    have hpos : 0 < A r + (x j : ℝ) :=
      add_pos_of_pos_of_nonneg (A_pos _) (by exact_mod_cast h j hj)
    have hpos' := divisor_pos (s := s.erase j) (x := x)
      (fun i hi => h i (mem_of_mem_erase hi)) r
    rw [hp, dd_affine hx hj, h₁, h₂, hf, hg, ← card_erase_add_one hj, pow_succ]
    field_simp
    ring

theorem positive_expansion (y : Tuple n) (h : ∀ i, 0 ≤ y.val i) (hc : m+1 < n) :
    HasSum (fun r => factors m r / divisor y.val univ r)
      ((-1 : ℝ)^n * dd y.val univ (oddKernel (m+1))) := by
  have he : (fun r => (-1 : ℝ)^n * dd y.val univ (fun z => poly m z * piece r z)) =
      (fun r => factors m r / divisor y.val univ r) := by
    funext r
    rw [pole_formula y.property.injective (fun i _ => h i) (by simpa using hc),
      card_univ, Fintype.card_fin, ← mul_div_assoc, ← mul_assoc, ← pow_add,
      (show Even (n+n) from ⟨n,rfl⟩).neg_one_pow, one_mul]
  rw [← he]
  exact (hasSum_dd univ y.val m).mul_left _

private lemma block_lower (y : Tuple n) (h : ∀ i, 0 ≤ y.val i) (hc : m+1 < n)
    (S : Finset ℕ) {L : ℝ} (hl : ∀ r ∈ S, L ≤ factors m r / divisor y.val univ r) :
    (S.card : ℝ) * L ≤ |dd y.val univ (oddKernel (m+1))| := by
  have hs := positive_expansion y h hc
  have hp (r : ℕ) : 0 ≤ factors m r / divisor y.val univ r :=
    div_nonneg (prod_nonneg fun _ _ => (add_pos (A_pos _) (A_pos _)).le)
      (divisor_pos (fun i _ => h i) r).le
  calc
    _ = ∑ _r ∈ S, L := by simp [nsmul_eq_mul]
    _ ≤ ∑ r ∈ S, factors m r / divisor y.val univ r := sum_le_sum hl
    _ ≤ ∑' r, factors m r / divisor y.val univ r :=
        hs.summable.sum_le_tsum S (fun i _ => hp i)
    _ = (-1 : ℝ)^n * dd y.val univ (oddKernel (m+1)) := hs.tsum_eq
    _ ≤ _ := (le_abs_self _).trans (by rw [abs_mul, abs_pow]; simp)

private lemma factors_lower (m r : ℕ) : (r+1 : ℝ)^m ≤ factors m r := by
  have hh := prod_le_prod (s := range m) (f := fun _ => (r+1 : ℝ)) (g := fun h => A h + A r)
    (fun _ _ => by positivity) (fun h _ => by unfold A; linarith [Nat.cast_nonneg (α := ℝ) h])
  simpa only [factors, prod_const, card_range] using hh

private def positiveMap (n R : ℕ) (hR : 1 ≤ R) : (Fin n → Fin R) ↪ Tuple n :=
  (bandMap n R hR).trans (center (2*R+1)).symm.toEmbedding

private lemma positiveMap_val (hR : 1 ≤ R) (f : Fin n → Fin R) (i : Fin n) :
    (positiveMap n R hR f).val i = (i.val : ℤ) * (3*R) + (f i).val + 1 := by
  change band R f i + ((2*R+1 : ℕ) : ℤ) = _
  unfold band
  push_cast
  ring

private lemma positiveMap_weight (hR : 1 ≤ R) (f : Fin n → Fin R) :
    (R : ℝ)^((n-1)*n) ≤ weight (positiveMap n R hR f).val := by
  have he : center (2*R+1) (positiveMap n R hR f) = bandMap n R hR f :=
    (center _).apply_symm_apply _
  have hw := center_weight (2*R+1) (positiveMap n R hR f)
  rw [he] at hw
  have hw' := center_weight 0 (positiveMap n R hR f)
  have h0 : center 0 (positiveMap n R hR f) = positiveMap n R hR f :=
    Subtype.ext (funext fun _ => by change _ - ((0 : ℕ) : ℤ) = _; simp)
  rw [h0, ← hw] at hw'
  rw [hw']
  exact band_weight f


private lemma band_coefficient (hR : 1 ≤ R) (f : Fin n → Fin R)
    (hp : 0 < p) (hd : p + (m+1) = n) :
    1 / (3*(n : ℝ)+5)^n ≤
      |dd (positiveMap n R hR f).val univ (oddKernel (m+1))| * (R : ℝ)^p := by
  let y := positiveMap n R hR f
  have hy (i : Fin n) : 0 ≤ y.val i := by
    unfold y
    rw [positiveMap_val]
    positivity
  let S := Ico R (R+R)
  have hcard : S.card = R := by simp [S]
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hR0 := zero_lt_one.trans_le hR'
  have hgap (r : ℕ) (hr : r ∈ S) (i : Fin n) :
      A r + y.val i ≤ (3*(n : ℝ)+5)*R := by
    have ht : (r : ℝ) < (R : ℝ) + R := by exact_mod_cast (mem_Ico.mp hr).2
    have hi : (i.val : ℝ) ≤ n := by exact_mod_cast i.isLt.le
    have hf : ((f i).val : ℝ) ≤ R := by exact_mod_cast (f i).isLt.le
    unfold y A
    rw [positiveMap_val]
    push_cast
    linarith [mul_le_mul_of_nonneg_right hi hR0.le]
  have hdv (r : ℕ) (hr : r ∈ S) : divisor y.val univ r ≤ ((3*(n : ℝ)+5)*R)^n := by
    have hh := prod_le_prod (s := univ) (f := fun i => A r + (y.val i : ℝ))
      (fun i _ => (add_pos_of_pos_of_nonneg (A_pos r) (by exact_mod_cast hy i)).le)
      (fun i _ => hgap r hr i)
    simpa only [divisor, prod_const, card_univ, Fintype.card_fin] using hh
  have h := block_lower y hy (m := m) (by omega) S (L := (R : ℝ)^m / ((3*(n : ℝ)+5)*R)^n)
    (fun r hr => by
      have hr' : (R : ℝ) ≤ r := by exact_mod_cast (mem_Ico.mp hr).1
      exact div_le_div₀ (le_trans (by positivity) (factors_lower m r))
        (le_trans (pow_le_pow_left₀ hR0.le (by linarith : (R : ℝ) ≤ r+1) _)
          (factors_lower m r)) (divisor_pos (fun i _ => hy i) r) (hdv r hr))
  rw [hcard] at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (pow_nonneg hR0.le p))
  rw [mul_pow]
  have he : (R : ℝ)^n = (R : ℝ)^p * ((R : ℝ)^m * R) := by
    rw [← hd, pow_add, pow_succ]
  rw [he]
  apply le_of_eq
  field_simp

theorem odd_bands_diverge (hn : 2 ≤ n) (hp : 0 < p) (hd : p + (m+1) = n)
    (hu : 0 ≤ u) (h : u*p ≤ (n : ℝ)^2) : ¬Summable (oddTerm (n := n) (m+1) u) := by
  let j : Fin n := ⟨n-1,by omega⟩
  have hc : 0 < 1 / (3*(n : ℝ)+5)^n := by positivity
  apply blocks (l := n) j (rpow_pos_of_pos hc u)
  intro R hR
  refine ⟨univ.map (positiveMap n R hR), by simp, ?_⟩
  intro x hx
  obtain ⟨f,_,rfl⟩ := mem_map.mp hx
  refine ⟨?_, ?_⟩
  · rw [positiveMap_val]
    have h₁ := mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ j.val by
      change (1 : ℤ) ≤ ((n-1 : ℕ) : ℤ); omega) (show (0 : ℤ) ≤ 3*R by positivity)
    rw [one_mul] at h₁
    omega
  · apply scaled_lower (x := positiveMap n R hR f) hR hu hc (band_coefficient hR f hp hd)
      (positiveMap_weight hR f)
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    linarith

private lemma far_coefficient (j : Fin n) (hmax : ∀ i, i ≤ j) (t : Fin R) (hd : d < n) :
    1 / (((n : ℝ)+3)*((n : ℝ)+1)^(n-1)) ≤
      |dd (far j t) univ (oddKernel d)| * (R : ℝ)^1 := by
  let y := farMap j hmax R t
  have hy (i : Fin n) : 0 ≤ y.val i := by
    change 0 ≤ far j t i
    unfold far
    split <;> positivity
  have hR : (1 : ℝ) ≤ R := by exact_mod_cast (show 1 ≤ R from (Nat.zero_le _).trans_lt t.isLt)
  have hdv : divisor y.val univ 0 ≤ ((n : ℝ)+3)*((n : ℝ)+1)^(n-1)*R := by
    have hj : A 0 + y.val j ≤ ((n : ℝ)+3)*R := by
      change A 0 + (far j t j : ℝ) ≤ _
      rw [far, if_pos rfl]
      unfold A
      push_cast
      have hjn : (j.val : ℝ) ≤ n := by exact_mod_cast j.isLt.le
      have ht : (t.val : ℝ) ≤ R := by exact_mod_cast t.isLt.le
      linarith [mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg (α := ℝ) n)]
    have hi (i : Fin n) (h : i ∈ univ.erase j) : A 0 + y.val i ≤ (n : ℝ)+1 := by
      change A 0 + (far j t i : ℝ) ≤ _
      rw [far, if_neg (mem_erase.mp h).1, add_zero]
      unfold A
      push_cast
      have hin : (i.val : ℝ) ≤ n := by exact_mod_cast i.isLt.le
      linarith
    have hnn (i : Fin n) : 0 ≤ A 0 + y.val i :=
      (add_pos_of_pos_of_nonneg (A_pos 0) (by exact_mod_cast hy i)).le
    have h := prod_le_prod (fun i _ => hnn i) hi
    rw [prod_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at h
    rw [divisor, ← mul_prod_erase _ (fun i => A 0 + (y.val i : ℝ)) (mem_univ j),
      mul_right_comm ((n : ℝ)+3)]
    exact mul_le_mul hj h (prod_nonneg fun i _ => hnn i) (by positivity)
  have hpos := divisor_pos (s := univ) (fun i _ => hy i) 0
  have h₁ : 1 / divisor y.val univ 0 ≤ |dd y.val univ (oddKernel d)| := by
    cases d with
    | zero =>
      have hp := dd_pole (s := univ) y.property.injective (by simp; omega) (1/2) 1
        (fun i _ => by
          rw [one_mul]
          exact (add_pos_of_pos_of_nonneg (by norm_num : (0 : ℝ) < 1/2)
            (by exact_mod_cast hy i : (0 : ℝ) ≤ y.val i)).ne')
      simp only [one_mul] at hp
      have he : A 0 = 1/2 := by norm_num [A]
      rw [show oddKernel 0 = (fun z : ℤ => 1 / (1/2 + (z : ℝ))) by rfl, hp,
        abs_div, abs_pow, abs_neg, abs_one, one_pow, ← he, ← divisor, abs_of_pos hpos]
    | succ m =>
      have hl := block_lower y hy hd {0} (L := 1 / divisor y.val univ 0)
        (fun r hr => by
          rw [mem_singleton.mp hr]
          exact div_le_div_of_nonneg_right (by simpa using factors_lower m 0) hpos.le)
      simpa using hl
  rw [pow_one]
  apply le_trans _ (mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg _))
  apply le_trans _ (mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hpos hdv)
    (Nat.cast_nonneg _))
  have hr := zero_lt_one.trans_le hR
  exact le_of_eq (by field_simp)

theorem odd_far_diverge (hn : 2 ≤ n) (hd : d < n) (hu : 0 ≤ u) (h : u ≤ 2*(n : ℝ)-1) :
    ¬Summable (oddTerm (n := n) d u) := by
  let j : Fin n := ⟨n-1,by omega⟩
  have hmax (i : Fin n) : i ≤ j := by change i.val ≤ n-1; omega
  have hc : 0 < 1 / (((n : ℝ)+3)*((n : ℝ)+1)^(n-1)) := by positivity
  apply blocks (l := 1) j (rpow_pos_of_pos hc u)
  intro R hR
  refine ⟨univ.map (farMap j hmax R), by simp, ?_⟩
  intro x hx
  obtain ⟨t,_,rfl⟩ := mem_map.mp hx
  refine ⟨show (R : ℤ) ≤ far j t j by rw [far, if_pos rfl]; omega, ?_⟩
  apply scaled_lower (x := farMap j hmax R t) hR hu hc (far_coefficient j hmax t hd)
    (far_weight j hmax t)
  rw [Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  linarith

theorem odd_iff (hn : 2 ≤ n) (hp : 0 < p) (hd : p + d = n) (hu : 0 ≤ u) :
    Summable (oddTerm (n := n) d u) ↔ (n : ℝ)^2 < u*p ∧ 2*(n : ℝ)-1 < u := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  constructor
  · intro hs
    have h₂ := lt_of_not_ge (fun h => odd_far_diverge hn (by omega : d < n) hu h hs)
    refine ⟨?_,h₂⟩
    cases d with
    | zero =>
      have hp' : p = n := by omega
      rw [hp', sq]
      exact mul_lt_mul_of_pos_right (by linarith) (by linarith)
    | succ m => exact lt_of_not_ge (fun h => odd_bands_diverge hn hp hd hu h hs)
  · rintro ⟨h₁,h₂⟩
    exact odd_converges hp hd (by linarith) h₁ h₂

end PorodRosenthal.Half
