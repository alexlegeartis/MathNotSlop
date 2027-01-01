import Base

namespace SB
open Finset
open scoped BigOperators

def Drift (f:Seq) (r:ℕ) (C:ℤ) : Prop := ∀ n,f (n+r)=C*f n

def FiniteBlock (f:Seq) (r:ℕ) : Prop :=
  ∀ s h:ℕ,s<r → 0<h → h<r → block f 0 h ∣ block f s h
def FiniteRect (f:Seq) (r:ℕ) : Prop :=
  ∀ c s h:ℕ,0<c → c<r → s<r → 0<h → h<r →
    rectangle f c 0 h ∣ rectangle f c s h

lemma block_drift {f:Seq} {r:ℕ} {C:ℤ} (d:Drift f r C) (s h:ℕ) :
    block f (s+r) h=C^h*block f s h := by
  induction h with
  | zero=>simp
  | succ h ih=>
    rw [block_succ,block_succ,ih,pow_succ]
    have he : s+r+h=s+h+r:=by omega
    rw [he,d (s+h)]
    ring

/-- One complete period slides by the drift factor, not by its r-th power. -/
lemma period_slide {f:Seq} {r:ℕ} {C:ℤ} (hf:Nonzero f) (d:Drift f r C) (s:ℕ) :
    block f (s+1) r=C*block f s r := by
  have H := (block_first f s r).symm.trans (block_succ f s r)
  rw [d s] at H
  apply mul_left_cancel₀ (hf s)
  calc
    _ = block f s r * (C*f s) := H
    _ = _ := by ring

lemma period_block {f:Seq} {r:ℕ} {C:ℤ} (hf:Nonzero f) (d:Drift f r C) (s:ℕ) :
    block f s r=C^s*block f 0 r := by
  induction s with
  | zero=>simp
  | succ s ih=>rw [period_slide hf d s,ih,pow_succ]; ring

lemma extend_length {f:Seq} {r:ℕ} {C:ℤ} (hf:Nonzero f) (d:Drift f r C)
    (s h:ℕ) (H:block f 0 h∣block f s h) :
    block f 0 (r+h)∣block f s (r+h) := by
  obtain ⟨k,hk⟩:=H
  have H0 : block f r h=C^h*block f 0 h := by simpa using block_drift d 0 h
  rw [block_append,block_append,zero_add,H0,block_drift d s h,
    period_block hf d s,hk]
  exact ⟨C^s*k,by ring⟩

lemma extend_shift {f:Seq} {r:ℕ} {C:ℤ} (d:Drift f r C)
    (s h:ℕ) (H:block f 0 h∣block f s h) :
    block f 0 h∣block f (s+r) h := by
  rw [block_drift d]
  exact H.trans (dvd_mul_left _ _)

/-- Finite ordinary divisibility tests, including nonpositive drift
    factors, via actual products and cancellation rather than valuations. -/
theorem finite_block_iff {f:Seq} {r:ℕ} {C:ℤ} (hr:0<r) (hf:Nonzero f)
    (d:Drift f r C) : Binomid f ↔ FiniteBlock f r := by
  constructor
  · intro hb s h hs hh hh'; exact hb s h
  · intro H
    have Hlen : ∀ h:ℕ,∀ s<r,block f 0 h∣block f s h := by
      intro h
      induction h using Nat.strong_induction_on with
      | h h ih =>
        intro s hs
        by_cases hh:h=0
        · simp [hh]
        by_cases hh':h<r
        · exact H s h hs (by omega) hh'
        · have ht:h-r<h:=by omega
          have hd:h=r+(h-r):=by omega
          rw [hd]
          exact extend_length hf d s (h-r) (ih _ ht s hs)
    intro s h
    induction s using Nat.strong_induction_on with
    | h s ih=>
      by_cases hs:s<r
      · exact Hlen h s hs
      · have ht:s-r<s:=by omega
        have hd:s=s-r+r:=by omega
        rw [hd]
        exact extend_shift d (s-r) h (ih _ ht)

lemma rect_width_append {f:Seq} {r:ℕ} {C:ℤ} (d:Drift f r C) (c s h:ℕ) :
    rectangle f (r+c) s h =
      rectangle f r s h*((C^c)^h*rectangle f c s h) := by
  unfold rectangle
  have he : (fun n=>block f n (r+c))=(fun n=>block f n r*(C^c*block f n c)) := by
    funext n
    rw [block_append,block_drift d]
  rw [he,block_mul,block_scale]

lemma period_chain {f:Seq} {r:ℕ} {C:ℤ} (hf:Nonzero f) (d:Drift f r C) :
    Chain (fun n=>block f n r) := by
  apply chain_of_succ
  intro n
  exact ⟨C,by rw [period_slide hf d n,mul_comm]⟩

/-- Finite rectangular divisibility tests. Widths and heights equal to
    zero are tautological; complete periods in any of the three indices
    are supplied by multiplication, never by a sign-sensitive inequality. -/
theorem finite_rect_iff {f:Seq} {r:ℕ} {C:ℤ} (hr:0<r) (hf:Nonzero f)
    (d:Drift f r C) : RectBinomid f ↔ FiniteRect f r := by
  constructor
  · intro H c s h hc hc' hs hh hh'; exact H c s h
  · intro H
    have Hb : ∀ c<r, Binomid (fun n=>block f n c) := by
      intro c hc
      by_cases h0:c=0
      · simp [h0,Binomid,block]
      apply (finite_block_iff (C:=C^c) hr (fun n=>block_nonzero f hf n c)
         (fun n=>block_drift d n c)).mpr
      intro s h hs hh hh'
      exact H c s h (by omega) hc hs hh hh'
    have Hr : Binomid (fun n=>block f n r) := chain_binomid (period_chain hf d)
    intro c
    induction c using Nat.strong_induction_on with
    | h c ih=>
      intro s h
      by_cases hc:c<r
      · exact Hb c hc s h
      · have ht:c-r<c:=by omega
        have hd:c=r+(c-r):=by omega
        rw [hd,rect_width_append d,rect_width_append d]
        exact mul_dvd_mul (Hr s h) (mul_dvd_mul_left _ (ih _ ht s h))

theorem alllevel_finite_iff {f:Seq} {r:ℕ} {C:ℤ} (hr:0<r) (hf:Nonzero f)
    (d:Drift f r C) : AllLevel f ↔ FiniteRect f r :=
  (alllevel_iff_rect f hf).trans (finite_rect_iff hr hf d)

lemma finite_test_term_bound {r c s h i j:ℕ}
    (hc:c<r) (hs:s<r) (hh:h<r) (hi:i<c) (hj:j<h) :
    s+j+i+1≤3*r-3 := by omega

end SB
