import Jordan.Geometric
import Jordan.Distort
import Mathlib.Data.Fintype.Basic

namespace Jordan
open Finset
open scoped Classical
noncomputable section

variable {I P X : Type} [Fintype I]

/-- One box per exponent vector, with a sampling law in each coordinate. -/
structure Boxes (I P X : Type) where
  n : P → ℕ
  pos : ∀ p, 0 < n p
  e : I → P → ℕ
  inj : Function.Injective e
  proper : ∀ i, ∃ p, 0 < e i p
  test : I → P → X → Prop
  trivial : ∀ i p x, e i p = 0 → test i p x
  uniform : ∀ p, ∃ u : Law X, ∀ i, 0 < e i p →
    u.ev (fun x => hit (test i p x)) ≤ 3/4 * tail (n p) (e i p)

def charge (n : ℕ) (v : Law ℕ) : ℚ :=
  4/3 * v.ev (fun w => loss (1/4) ((w:ℚ) * (1/(4*n))))

lemma charge_nn (n v) : 0 ≤ charge n v :=
  mul_nonneg (by norm_num) (v.nonneg fun _ => le_max_right _ _)

namespace Boxes
variable (B : Boxes I P X)

def ok (s : Finset P) (i : I) (y : P → X) := ∀ p ∈ s, B.test i p (y p)
def doneAt (s : Finset P) (i : I) := ∀ p, p ∉ s → B.e i p = 0
def covered (s : Finset P) (y : P → X) := ∃ i, B.doneAt s i ∧ B.ok s i y
def same (s : Finset P) (a : P → ℕ) (i : I) := ∀ p ∈ s, B.e i p = a p
def capacity (s : Finset P) (w : I → ℚ) (b : ℚ) :=
  ∀ a, (∑ i, w i * hit (B.same s a i)) ≤ b
def load (s : Finset P) (w : I → ℚ) (y : P → X) :=
  ∑ i, w i * hit (B.ok s i y)

/-- The two bounds maintained together. Group weights by the already exposed
exponents. Any bound b on the weight of one group is inflated by at most W
in stop-loss order. -/
def Safe (s : Finset P) (v : Law ℕ) (c : ℚ) :=
  ∃ μ : Law (P → X), μ.ev (fun y => hit (B.covered s y)) ≤ c ∧
    ∀ (w : I → ℚ) (b t : ℚ), (∀ i, 0 ≤ w i) → 0 ≤ b → B.capacity s w b →
      μ.ev (fun y => loss t (B.load s w y)) ≤ v.ev (fun W => loss t ((W:ℚ)*b))

lemma init [Nonempty X] : B.Safe ∅ (Law.point 1) 0 := by
  refine ⟨Law.point (fun _ => Classical.arbitrary X), ?_, ?_⟩
  · change hit _ ≤ 0
    apply le_of_eq
    apply hit_no
    rintro ⟨i,h,_⟩
    obtain ⟨p,hp⟩ := B.proper i
    exact hp.ne' (h p (by simp))
  · intro w b t _ _ h
    change loss t _ ≤ loss t _
    apply loss_mono
    simpa [load, same, ok] using h (fun _ => 0)

variable {B} {s : Finset P} {p : P} {v : Law ℕ} {c : ℚ}

lemma Safe.weaken (h : B.Safe s v c) {c' : ℚ} (hc : c ≤ c') : B.Safe s v c' := by
  obtain ⟨μ, hμ, h⟩ := h
  exact ⟨μ,hμ.trans hc,h⟩

lemma Safe.skip (h : B.Safe s v c) {n : ℕ} (hn : 0 < n) (L : ℕ) :
    B.Safe s (advance hn L v) (c + charge n v) := by
  obtain ⟨μ,hμ,h⟩ := h
  refine ⟨μ,hμ.trans (le_add_of_nonneg_right (charge_nn _ _)), ?_⟩
  intro w b t hw hb hcap
  refine (h w b t hw hb hcap).trans ?_
  rw [advance_ev]
  apply le_trans ((Law.const (geom hn L) _).symm.le)
  apply Law.mono
  intro k
  apply v.mono
  intro W
  apply loss_mono
  apply mul_le_mul_of_nonneg_right _ hb
  exact_mod_cast Nat.le_mul_of_pos_right W (Nat.succ_pos k)

lemma finish [Fintype P] (h : B.Safe univ v c) (hc : c < 1) :
    ∃ y : P → X, ∀ i, ¬∀ p, B.test i p (y p) := by
  obtain ⟨μ,hm,_⟩ := h
  by_contra! hh
  have hcov (y : P → X) : B.covered univ y := by
    obtain ⟨i,hi⟩ := hh y
    exact ⟨i,fun p hp => (hp (mem_univ _)).elim,fun p _ => hi p⟩
  have h1 : (fun y => hit (B.covered univ y)) = fun _ => 1 := funext fun y => hit_yes (hcov y)
  rw [h1, μ.const] at hm
  exact hc.not_ge hm

/-- Split one old group at the new coordinate. At most k+1 pieces survive. -/
lemma split_cap (hp : p ∉ s) (w : I → ℚ) {b : ℚ} (h : B.capacity (insert p s) w b)
    (k : ℕ) : B.capacity s (fun i => w i * hit (B.e i p ≤ k)) (((k:ℚ)+1)*b) := by
  intro a
  have he (i : I) : w i * hit (B.e i p ≤ k) * hit (B.same s a i) =
      ∑ j ∈ range (k+1), w i * hit (B.same (insert p s) (Function.update a p j) i) := by
    have hh (j : ℕ) : B.same (insert p s) (Function.update a p j) i ↔
        B.e i p = j ∧ B.same s a i := by
      simp only [same, forall_mem_insert, Function.update_self]
      have eq (q) (hq : q ∈ s) : Function.update a p j q = a q :=
        Function.update_of_ne (by rintro rfl; contradiction) _ _
      exact and_congr_right fun _ => forall_congr' fun q => forall_congr' fun hq => by rw [eq q hq]
    simp only [hh, hit_and, ← mul_assoc]
    by_cases he : B.e i p ≤ k
    · rw [sum_eq_single_of_mem (B.e i p) (mem_range.mpr (Nat.lt_succ_of_le he))]
      · simp [he]
      intro j _ hj
      simp [Ne.symm hj]
    · rw [hit_no he, mul_zero, zero_mul]
      symm
      apply sum_eq_zero
      intro j hj
      have hne : B.e i p ≠ j := by have := mem_range.mp hj; omega
      simp [hne]
  simp only [he]
  rw [sum_comm]
  calc
    _ ≤ ∑ _j ∈ range (k+1), b := sum_le_sum fun j _ => h (Function.update a p j)
    _ = _ := by simp [nsmul_eq_mul]

variable (B)
def fresh (s : Finset P) (p : P) (i : I) :=
  B.doneAt (insert p s) i ∧ 0 < B.e i p

def price (s : Finset P) (p : P) (i : I) : ℚ :=
  if B.fresh s p i then 3/4 * tail (B.n p) (B.e i p) else 0

omit [Fintype I] in
lemma price_nn (i) : 0 ≤ B.price s p i := by
  unfold price
  split
  · exact mul_nonneg (by norm_num) (tail_nn _ _)
  · exact le_rfl

/-- Distinct full vectors allow only one new box at each positive exponent
in a group whose earlier exponents have been fixed. -/
lemma price_cap (B : Boxes I P X) (s : Finset P) (p : P) :
    B.capacity s (B.price s p) (1/(4*(B.n p:ℚ))) := by
  intro a
  let r := univ.filter fun i => B.fresh s p i ∧ B.same s a i
  let e := fun i => B.e i p - 1
  have hinj : Set.InjOn e (r : Set I) := by
    intro i hi j hj hij
    rcases (mem_filter.mp hi).2 with ⟨⟨di,pi⟩,si⟩
    rcases (mem_filter.mp hj).2 with ⟨⟨dj,pj⟩,sj⟩
    apply B.inj
    funext q
    by_cases hq : q = p
    · subst q; unfold e at hij; omega
    by_cases hm : q ∈ s
    · rw [si q hm, sj q hm]
    have hh : q ∉ insert p s := by simp [hq,hm]
    rw [di q hh,dj q hh]
  let L := r.sup e + 1
  have hsub : r.image e ⊆ range L := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (Nat.lt_succ_of_le (le_sup hi))
  have heq : (∑ i, B.price s p i * hit (B.same s a i)) =
      3/4 * ∑ j ∈ r.image e, tail (B.n p) (j+1) := by
    rw [sum_image hinj, mul_sum]
    unfold r
    rw [sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases h : B.fresh s p i
    · have eq : e i + 1 = B.e i p := Nat.sub_add_cancel h.2
      by_cases h' : B.same s a i <;> simp [price,h,h',eq]
    · simp [price,h]
  rw [heq]
  refine le_trans (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => tail_nn (B.n p) (j+1)))
    (by norm_num : (0:ℚ) ≤ 3/4)) ?_
  have hn : (0:ℚ) < B.n p := by exact_mod_cast B.pos p
  rw [le_div_iff₀ (by positivity)]
  linarith [geometric_sum (B.n p) L,
    mul_nonneg (tail_nn (B.n p) (L+1)) (Qpos (B.n p)).le]

end Boxes
end
end Jordan
