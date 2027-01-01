import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace SB
open Finset
open scoped BigOperators

/-- A positive-index sequence is indexed from zero internally:
    f i is the source's f(i+1). -/
abbrev Seq := ℕ → ℤ
def Nonzero (f:Seq) : Prop := ∀ n,f n≠0
def Rec (P Q:ℤ) (f:Seq) : Prop := ∀ n:ℕ,f (n+2)=P*f (n+1)-Q*f n
def pos (F:Seq) : Seq := fun n=>F (n+1)

def block {R:Type*} [CommMonoid R] (f:ℕ→R) (s h:ℕ) : R :=
  ∏ i∈range h, f (s+i)

def rectangle (f:Seq) (c s h:ℕ) : ℤ := block (fun n=>block f n c) s h

def Binomid (f:Seq) : Prop := ∀ s h:ℕ, block f 0 h ∣ block f s h
def RectBinomid (f:Seq) : Prop := ∀ c s h:ℕ, rectangle f c 0 h ∣ rectangle f c s h

def column (f:Seq) (c:ℕ) : Seq := fun n=>block f n c / block f 0 c

/-- Shapiro Corollary 10: the original pyramid property is equivalent to
    binomid and every column of the binomid triangle being binomid. -/
def AllLevel (f:Seq) : Prop := Binomid f ∧ ∀ c:ℕ,Binomid (column f c)

def Divisible (f:Seq) : Prop := ∀ m n:ℕ,(m+1)∣(n+1) → f m∣f n

@[simp] theorem block_zero {R:Type*} [CommMonoid R] (f:ℕ→R) (s:ℕ) :
    block f s 0=1 := by simp [block]
@[simp] theorem block_one {R:Type*} [CommMonoid R] (f:ℕ→R) (s:ℕ) :
    block f s 1=f s := by simp [block]
theorem block_succ {R:Type*} [CommMonoid R] (f:ℕ→R) (s h:ℕ) :
    block f s (h+1)=block f s h*f (s+h) := by simp [block,Finset.prod_range_succ]
theorem block_first {R:Type*} [CommMonoid R] (f:ℕ→R) (s h:ℕ) :
    block f s (h+1)=f s*block f (s+1) h := by
  unfold block
  rw [Finset.prod_range_succ']
  simp [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,mul_comm]
theorem block_append {R:Type*} [CommMonoid R] (f:ℕ→R) (s h k:ℕ) :
    block f s (h+k)=block f s h*block f (s+h) k := by
  unfold block
  rw [Finset.prod_range_add]
  simp [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
theorem block_mul {R:Type*} [CommMonoid R] (f g:ℕ→R) (s h:ℕ) :
    block (fun n=>f n*g n) s h=block f s h*block g s h := by
  unfold block; rw [Finset.prod_mul_distrib]
theorem block_scale {R:Type*} [CommMonoid R] (C:R) (f:ℕ→R) (s h:ℕ) :
    block (fun n=>C*f n) s h=C^h*block f s h := by
  rw [block_mul]
  simp [block]
theorem block_nonzero (f:Seq) (hf:Nonzero f) (s h:ℕ) : block f s h≠0 := by
  exact Finset.prod_ne_zero_iff.mpr (fun i _=>hf _)

theorem rectangle_one (f:Seq) (s h:ℕ) : rectangle f 1 s h=block f s h := by
  simp [rectangle]
theorem rectangle_height_one (f:Seq) (c s:ℕ) :
    rectangle f c s 1=block f s c := by simp [rectangle]
theorem rectangle_width_zero (f:Seq) (s h:ℕ) : rectangle f 0 s h=1 := by simp [rectangle,block]
theorem rectangle_scale (C:ℤ) (f:Seq) (c s h:ℕ) :
    rectangle (fun n=>C*f n) c s h=(C^c)^h*rectangle f c s h := by
  unfold rectangle
  simp_rw [block_scale]

lemma binomid_scale (f:Seq) (C:ℤ) (hC:C≠0) :
    Binomid (fun n=>C*f n) ↔ Binomid f := by
  unfold Binomid
  simp_rw [block_scale,mul_dvd_mul_iff_left (pow_ne_zero _ hC)]
lemma rect_scale (f:Seq) (C:ℤ) (hC:C≠0) :
    RectBinomid (fun n=>C*f n) ↔ RectBinomid f := by
  unfold RectBinomid
  simp_rw [rectangle_scale,mul_dvd_mul_iff_left (pow_ne_zero _ (pow_ne_zero _ hC))]

lemma column_identity (f:Seq) (h:Binomid f) (c n:ℕ) :
    block f n c = block f 0 c * column f c n := by
  unfold column
  rw [mul_comm,Int.ediv_mul_cancel (h n c)]
lemma column_block_identity (f:Seq) (h:Binomid f) (c s k:ℕ) :
    rectangle f c s k=(block f 0 c)^k * block (column f c) s k := by
  unfold rectangle
  have H : (fun n=>block f n c)=(fun n=>block f 0 c * column f c n) :=
    funext (column_identity f h c)
  rw [H,block_scale]

/-- Every-level integrality is exactly rectangular divisibility under the
    nonzero assumption. This cancellation is valid for negative factors too. -/
theorem alllevel_iff_rect (f:Seq) (hf:Nonzero f) : AllLevel f ↔ RectBinomid f := by
  constructor
  · rintro ⟨hb,hc⟩ c s k
    rw [column_block_identity f hb,column_block_identity f hb]
    exact mul_dvd_mul_left _ (hc c s k)
  · intro h
    have hb : Binomid f := by
      intro s k
      simpa only [rectangle_one] using h 1 s k
    refine ⟨hb,?_⟩
    intro c s k
    have H:=h c s k
    rw [column_block_identity f hb,column_block_identity f hb] at H
    exact (mul_dvd_mul_iff_left (pow_ne_zero _ (block_nonzero f hf _ _))).mp H

lemma alllevel_scale (f:Seq) (hf:Nonzero f) (C:ℤ) (hC:C≠0) :
    AllLevel (fun n=>C*f n) ↔ AllLevel f := by
  rw [alllevel_iff_rect _ (fun n=>mul_ne_zero hC (hf n)),alllevel_iff_rect f hf,rect_scale f C hC]

/-- Divisor chains have the binomid property at every level. -/
def Chain (f:Seq) : Prop := ∀ i j:ℕ,i≤j → f i∣f j
lemma chain_binomid {f:Seq} (h:Chain f) : Binomid f := by
  intro s k
  unfold block
  apply Finset.prod_dvd_prod_of_dvd
  intro i hi
  exact h _ _ (by omega)
lemma chain_blocks {f:Seq} (h:Chain f) (c:ℕ) : Chain (fun n=>block f n c) := by
  intro i j hij
  unfold block
  exact Finset.prod_dvd_prod_of_dvd _ _ (fun k _=>h _ _ (by omega))
lemma chain_alllevel {f:Seq} (hf:Nonzero f) (h:Chain f) : AllLevel f := by
  rw [alllevel_iff_rect f hf]
  intro c s k
  exact chain_binomid (chain_blocks h c) s k
lemma chain_of_succ {f:Seq} (h:∀n,f n∣f (n+1)) : Chain f := by
  intro i j hij
  induction j,hij using Nat.le_induction with
  | base=>exact dvd_rfl
  | succ j hj ih=>exact ih.trans (h j)

def Geometric (f:Seq) : Prop := ∃ C:ℤ,∀ n,f (n+1)=C*f n
lemma geometric_alllevel {f:Seq} (hf:Nonzero f) (hg:Geometric f) : AllLevel f := by
  obtain ⟨C,hC⟩:=hg
  apply chain_alllevel hf
  apply chain_of_succ
  intro n
  exact ⟨C,by rw [hC,mul_comm]⟩

end SB
