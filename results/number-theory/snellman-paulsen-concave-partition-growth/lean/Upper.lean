import Bands
import Partition
import BandHolder
import UpperScale
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Powerset
open scoped BigOperators
namespace SP
noncomputable section

def vecsets (a b : ℕ) : Finset (Finset V) :=
  (((Finset.Icc 1 a).product (Finset.Icc 1 b)).powerset).filter
    (fun S=>sumA S≤a ∧ sumB S≤b)

lemma mem_vecsets {S : Finset V} (h : ∀ v∈S, positive v) {a b : ℕ}
    (ha : sumA S≤a) (hb : sumB S≤b) : S∈vecsets a b := by
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_powerset.mpr ?_,ha,hb⟩
  intro v hv
  have ha' : v.1≤sumA S := Finset.single_le_sum (fun _ _=>Nat.zero_le _) hv
  have hb' : v.2≤sumB S := Finset.single_le_sum (fun _ _=>Nat.zero_le _) hv
  exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨(h v hv).1,ha'.trans ha⟩,
    Finset.mem_Icc.mpr ⟨(h v hv).2,hb'.trans hb⟩⟩

/-- Bárány–Pach 1992, Theorem 2, the positive-integer-vector set count
with independently prescribed coordinate budgets. -/
def BaryPrior : Prop := ∃ C : ℝ, 0<C ∧ ∀ a b : ℕ, 0<a → 0<b →
  ((vecsets a b).card:ℝ) ≤ Real.exp (C*((a:ℝ)*b)^(1/3:ℝ))

lemma vecsets_bound {C : ℝ} (hC : 0<C) (h : ∀ a b : ℕ, 0<a → 0<b →
    ((vecsets a b).card:ℝ) ≤ Real.exp (C*((a:ℝ)*b)^(1/3:ℝ))) (a b : ℕ) :
    ((vecsets a b).card:ℝ) ≤ Real.exp (C*((a:ℝ)*b)^(1/3:ℝ)) := by
  rcases Nat.eq_zero_or_pos a with rfl|ha
  · simp [vecsets,sumA,sumB]
    exact (Finset.card_filter_le _ _).trans (by simp)
  rcases Nat.eq_zero_or_pos b with rfl|hb
  · simp [vecsets,sumA,sumB]
    exact (Finset.card_filter_le _ _).trans (by simp)
  exact h a b ha hb

abbrev Key (n : ℕ) := ↥(keys n)
lemma card_keys (n : ℕ) : (keys n).card=SPScale.bands n := by
  unfold keys K SPScale.bands
  rw [Int.card_Icc]
  omega

abbrev Totals (n : ℕ) :=
  {t : Key n → Fin (n+1)×Fin (n+1) // ∑ k : Key n,(t k).1.val*(t k).2.val ≤ 3*n}
abbrev Code (n : ℕ) :=
  Σ t : Totals n, ∀ k : Key n, ↥(vecsets (t.val k).1.val (t.val k).2.val)

def totals {n : ℕ} (S : Finset V) (h : Valid S) (hm : mass S=n) : Totals n := by
  have hA (k : Key n) : sumA (slice S k.val) ≤ n := (sumA_slice_le S _).trans (hm ▸ sumA_le_mass h)
  have hB (k : Key n) : sumB (slice S k.val) ≤ n := (sumB_slice_le S _).trans (hm ▸ sumB_le_mass h)
  refine ⟨fun k=> (⟨sumA (slice S k.val),by have:=hA k; omega⟩,⟨sumB (slice S k.val),by have:=hB k; omega⟩),?_⟩
  change (∑ k : Key n,sumA (slice S k.val)*sumB (slice S k.val))≤3*n
  rw [Finset.sum_coe_sort (keys n) (fun k : ℤ=>sumA (slice S k)*sumB (slice S k))]
  simpa [hm] using band_cost h (keys n)
def scode {n : ℕ} (S : Finset V) (h : Valid S) (hm : mass S=n) : Code n :=
  ⟨totals S h hm,fun k=>⟨slice S k.val,mem_vecsets (slice_valid h k.val).1 (by unfold totals; exact le_rfl) (by unfold totals; exact le_rfl)⟩⟩
def encoding (c : ChainPrior) (n : ℕ) (p : Parts n) : Code n := by
  let S := c.e.symm p.val
  have hm : mass S.val=n := by rw [← size_encoding c S]; simp [S,p.property]
  exact scode S.val S.property hm
lemma encoding_inj (c : ChainPrior) (n : ℕ) : Function.Injective (encoding c n) := by
  intro p q eq
  let S := c.e.symm p.val
  let T := c.e.symm q.val
  have hs : mass S.val=n := by rw [← size_encoding c S]; simp [S,p.property]
  have ht : mass T.val=n := by rw [← size_encoding c T]; simp [T,q.property]
  have he : S.val=T.val := slices_inj S.property T.property hs ht (by
    intro k hk
    have H := congrArg (fun x : Code n => (x.2 ⟨k,hk⟩).val) eq
    simpa [encoding,scode,S,T] using H)
  apply Subtype.ext
  exact c.e.symm.injective (Subtype.ext he)

lemma totals_card (n : ℕ) [Fintype (Totals n)] :
    Fintype.card (Totals n) ≤ (n+1)^(2*SPScale.bands n) := by
  have H := Fintype.card_le_of_injective (fun t : Totals n=>t.val) Subtype.val_injective
  rw [Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,card_keys] at H
  rw [show (n+1)*(n+1)=(n+1)^2 by ring,← pow_mul] at H
  exact H

lemma product_bound {C : ℝ} (hC : 0<C) (h : ∀ a b : ℕ, 0<a → 0<b →
    ((vecsets a b).card:ℝ) ≤ Real.exp (C*((a:ℝ)*b)^(1/3:ℝ))) {n : ℕ} (t : Totals n) :
    (∏ k : Key n,((vecsets (t.val k).1.val (t.val k).2.val).card:ℝ)) ≤
      Real.exp (C*(SPScale.bands n:ℝ)^(2/3:ℝ)*(3*(n:ℝ))^(1/3:ℝ)) := by
  let w (k : Key n) : ℝ := ((t.val k).1.val:ℝ)*(t.val k).2.val
  have hw : ∀ k∈(Finset.univ : Finset (Key n)),0≤w k := by intro k hk; positivity
  have hsum : ∑ k : Key n,w k ≤ 3*(n:ℝ) := by unfold w; exact_mod_cast t.property
  have H := BandHolder.cubeSum Finset.univ w hw hsum
  rw [Finset.card_univ,Fintype.card_coe,card_keys] at H
  calc
    _ ≤ ∏ k : Key n,Real.exp (C*(w k)^(1/3:ℝ)) :=
      Finset.prod_le_prod (fun _ _=>by positivity) (fun k _=>vecsets_bound hC h (t.val k).1.val (t.val k).2.val)
    _ = Real.exp (C*∑ k : Key n,(w k)^(1/3:ℝ)) := by
      rw [← Real.exp_sum,Finset.mul_sum]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      exact (mul_le_mul_of_nonneg_left H hC.le).trans_eq (by ring)

lemma upper_log (c : ChainPrior) {C : ℝ} (hC : 0<C) (h : ∀ a b : ℕ, 0<a → 0<b →
    ((vecsets a b).card:ℝ) ≤ Real.exp (C*((a:ℝ)*b)^(1/3:ℝ))) (n : ℕ) :
    Real.log (pc n) ≤ 2*(SPScale.bands n:ℝ)*Real.log ((n:ℝ)+1) +
      C*(SPScale.bands n:ℝ)^(2/3:ℝ)*(3*(n:ℝ))^(1/3:ℝ) := by
  classical
  letI : Fintype (Totals n) := Fintype.ofFinite _
  letI : Fintype (Parts n) := Fintype.ofFinite _
  let E := Real.exp (C*(SPScale.bands n:ℝ)^(2/3:ℝ)*(3*(n:ℝ))^(1/3:ℝ))
  have H := Fintype.card_le_of_injective (encoding c n) (encoding_inj c n)
  have H' : (pc n:ℝ) ≤ ∑ t : Totals n,∏ k : Key n,
      ((vecsets (t.val k).1.val (t.val k).2.val).card:ℝ) := by
    unfold pc
    rw [Nat.card_eq_fintype_card]
    rw [Fintype.card_sigma] at H
    simp_rw [Fintype.card_pi,Fintype.card_coe] at H
    exact_mod_cast H
  have H'' : (pc n:ℝ) ≤ ((n:ℝ)+1)^(2*SPScale.bands n)*E := by
    calc
      _ ≤ _ := H'
      _ ≤ ∑ _t : Totals n,E := Finset.sum_le_sum (fun t _=>product_bound hC h t)
      _ = (Fintype.card (Totals n):ℝ)*E := by simp
      _ ≤ _ := by gcongr; exact_mod_cast totals_card n
  have Hlog := Real.log_le_log (by exact_mod_cast pc_pos n) H''
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow] at Hlog
  simp only [E,Real.log_exp,Nat.cast_mul,Nat.cast_ofNat] at Hlog
  exact Hlog

end
end SP
