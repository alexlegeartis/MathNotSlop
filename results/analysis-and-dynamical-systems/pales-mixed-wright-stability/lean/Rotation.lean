import Base

noncomputable section
namespace MixedWright
open Set

def DifferenceBound (I : Set ℝ) (u : ℝ → ℝ) (E : ℝ → ℝ → ℝ) : Prop :=
  ∀ a h k : ℝ, a ∈ I → a+h+k ∈ I → 0 < h → 0 < k →
    u (a+h)-u a-(u (a+h+k)-u (a+k)) ≤ E h k

def ChordError (δ ε h k : ℝ) : ℝ := 4*δ+4*ε*(h*k/(h+k))

/-- The nonnegative symmetric errors used in the rotation argument only
need monotonicity in the second coordinate (symmetry handles the first). -/
def GoodError (E : ℝ → ℝ → ℝ) : Prop :=
  (∀ h k : ℝ, 0 < h → 0 < k → 0 ≤ E h k) ∧
  (∀ h k : ℝ, E h k = E k h) ∧
  (∀ h k l : ℝ, 0 < h → 0 < k → k ≤ l → E h k ≤ E h l)

theorem chordError_good {δ ε : ℝ} (hd : 0 ≤ δ) (he : 0 ≤ ε) :
    GoodError (ChordError δ ε) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h k hh hk
    unfold ChordError
    positivity
  · intro h k
    unfold ChordError
    rw [mul_comm h k, add_comm h k]
  · intro h k l hh hk hkl
    have hl := hk.trans_le hkl
    have H : h*k/(h+k) ≤ h*l/(h+l) := by
      apply (div_le_div_iff₀ (add_pos hh hk) (add_pos hh hl)).2
      have hh2 := mul_le_mul_of_nonneg_left hkl (mul_nonneg hh.le hh.le)
      nlinarith
    unfold ChordError
    have H2 := mul_le_mul_of_nonneg_left H (show 0 ≤ 4*ε by positivity)
    linarith

theorem mixed_difference {I : Set ℝ} {u : ℝ → ℝ} {δ ε : ℝ}
    (hu : Mixed I u δ ε) : DifferenceBound I u (ChordError δ ε) := by
  intro a h k ha hb hh hk
  let L := h+k
  have hL : 0 < L := add_pos hh hk
  let t := h/L
  have ht : 0 ≤ t := div_nonneg hh.le hL.le
  have ht1 : t ≤ 1 := (div_le_one hL).2 (by dsimp [L]; linarith)
  have he1 : (1-t)*a+t*(a+h+k)=a+h := by
    dsimp [t,L]
    field_simp [ne_of_gt hL]
    <;> ring
  have he2 : t*a+(1-t)*(a+h+k)=a+k := by
    dsimp [t,L]
    field_simp [ne_of_gt hL]
    <;> ring
  have he3 : |a-(a+h+k)|=L := by
    rw [abs_of_nonpos (by linarith)]
    dsimp [L]
    ring
  have errEq : t*(1-t)*L=h*k/(h+k) := by
    dsimp [t,L]
    field_simp [ne_of_gt hL]
    <;> ring
  have H := hu a ha (a+h+k) hb t ht ht1
  rw [he1,he2,he3,show 4*ε*t*(1-t)*L=4*ε*(t*(1-t)*L) by ring,errEq] at H
  unfold ChordError
  linarith

/-- Bounded, normalized interval version of the rotation lemma. -/
theorem rotation_normalized {U : ℝ → ℝ} {E : ℝ → ℝ → ℝ} {h k : ℝ}
    (hh : 0 < h) (hk : 0 < k) (hE : GoodError E)
    (h0 : U 0 = 0) (hL0 : U (h+k)=0)
    (hbd : ∃ C : ℝ, ∀ s ∈ Icc 0 (h+k), U s ≤ C)
    (hD : DifferenceBound (Icc 0 (h+k)) U E) :
    U h ≤ E h k := by
  let L := h+k
  have hL : 0 < L := add_pos hh hk
  let R : ℝ → ℝ := fun s => if s<k then s+h else s-k
  have hR : ∀ s ∈ Ico 0 L, R s ∈ Ico 0 L := by
    intro s hs
    rcases hs with ⟨hs0,hsL⟩
    dsimp [R]
    split <;> constructor <;> dsimp [L] at * <;> linarith
  have hstep : ∀ s ∈ Ico 0 L, U (R s)-U s ≥ U h-E h k := by
    intro s hs
    rcases hs with ⟨hs0,hsL⟩
    by_cases hsk : s<k
    · simp only [R,if_pos hsk]
      rcases eq_or_lt_of_le hs0 with rfl | hspos
      · rw [zero_add,h0]
        linarith [hE.1 h k hh hk]
      · have hb : 0+h+s ∈ Icc 0 (h+k) := ⟨by linarith,by linarith⟩
        have H := hD 0 h s ⟨le_rfl, hL.le⟩ hb hh hspos
        rw [zero_add,zero_add,h0,add_comm h s] at H
        have H' := hE.2.2 h s k hh hspos hsk.le
        linarith
    · have hks : k ≤ s := le_of_not_gt hsk
      have hgap : 0 < L-s := sub_pos.mpr hsL
      have hgaph : L-s ≤ h := by dsimp [L]; linarith
      have hb : s-k+k+(L-s) ∈ Icc 0 (h+k) := by
        dsimp [L]
        constructor <;> linarith
      have ha : s-k ∈ Icc 0 (h+k) := by
        constructor <;> dsimp [L] at * <;> linarith
      have H := hD (s-k) k (L-s) ha hb hk hgap
      rw [show s-k+k=s by ring,show s+(L-s)=h+k by dsimp [L]; ring,
        show s-k+(L-s)=h by dsimp [L]; ring,hL0] at H
      have H' := hE.2.2 k (L-s) h hk hgap hgaph
      rw [hE.2.1 k h] at H'
      simp only [R,if_neg hsk]
      linarith
  let z : ℕ → ℝ := Nat.rec 0 (fun _ s => R s)
  have hz : ∀ n : ℕ, z n ∈ Ico 0 L := by
    intro n
    induction n with
    | zero => exact ⟨le_rfl,hL⟩
    | succ n ih => exact hR _ ih
  have hsum : ∀ n : ℕ, (n:ℝ)*(U h-E h k) ≤ U (z n) := by
    intro n
    induction n with
    | zero => simpa [z,h0]
    | succ n ih =>
      have H := hstep (z n) (hz n)
      have hzEq : z (n+1)=R (z n) := rfl
      rw [Nat.cast_succ,hzEq]
      linarith
  obtain ⟨C,hC⟩ := hbd
  by_contra hneg
  have hdpos : 0 < U h-E h k := sub_pos.mpr (lt_of_not_ge hneg)
  obtain ⟨n,hn⟩ := exists_nat_gt (C/(U h-E h k))
  have hlarge := (div_lt_iff₀ hdpos).1 hn
  have hi := hz n
  exact (not_lt_of_ge ((hsum n).trans (hC (z n) ⟨hi.1,hi.2.le⟩))) hlarge

/-- The general difference-to-chord lemma, for arbitrary intervals. -/
theorem chord_rotation {I : Set ℝ} {u : ℝ → ℝ} {E : ℝ → ℝ → ℝ}
    (hu : SegmentBounded I u) (hE : GoodError E) (hD : DifferenceBound I u E)
    {a h k : ℝ} (ha : a ∈ I) (hb : a+h+k ∈ I) (hh : 0 < h) (hk : 0 < k)
    (hI : Convex ℝ I) :
    u (a+h) ≤ (1-h/(h+k))*u a+(h/(h+k))*u (a+h+k)+E h k := by
  let L := h+k
  have hL : 0 < L := add_pos hh hk
  let U : ℝ → ℝ := fun s => u (a+s)-u a-(s/L)*(u (a+L)-u a)
  have hbase : U 0=0 := by simp [U]
  have hend : U (h+k)=0 := by
    change U L=0
    simp [U,ne_of_gt hL]
  have hb' : a+L ∈ I := by convert hb using 1 <;> dsimp [L] <;> ring
  obtain ⟨C,hC⟩ := hu a ha (a+L) hb' (by linarith)
  have hbnd : ∃ C' : ℝ, ∀ s ∈ Icc 0 (h+k), U s ≤ C' := by
    refine ⟨C+|u a|+|u (a+L)-u a|,?_⟩
    intro s hs
    have hs0 : 0 ≤ s := hs.1
    have hsL : s ≤ L := hs.2
    have H := hC (a+s) ⟨by linarith,by linarith⟩
    have hsDiv : 0 ≤ s/L := div_nonneg hs0 hL.le
    have hsDiv1 : s/L ≤ 1 := (div_le_one hL).2 hsL
    have haMul := mul_le_mul_of_nonneg_left (neg_abs_le (u (a+L)-u a)) hsDiv
    have haMul2 := mul_le_mul_of_nonneg_right hsDiv1 (abs_nonneg (u (a+L)-u a))
    dsimp [U]
    linarith [le_abs_self (u (a+s)),neg_abs_le (u a)]
  have hd' : DifferenceBound (Icc 0 (h+k)) U E := by
    intro s p q hs hendS hp hq
    have hx : a+s ∈ I := hI.ordConnected.out ha hb' ⟨by linarith [hs.1],by linarith [hs.2]⟩
    have hy : a+s+p+q ∈ I := hI.ordConnected.out ha hb'
      ⟨by linarith [hendS.1],by linarith [hendS.2]⟩
    have H := hD (a+s) p q hx hy hp hq
    simp only [U]
    rw [show a+(s+p)=a+s+p by ring,show a+(s+p+q)=a+s+p+q by ring,
      show a+(s+q)=a+s+q by ring]
    have hlin : (s+p)/L-s/L-((s+p+q)/L-(s+q)/L)=0 := by ring
    linear_combination H
  have H := rotation_normalized hh hk hE hbase hend hbnd hd'
  dsimp [U] at H
  change u (a+h) ≤ (1-h/L)*u a+(h/L)*u (a+h+k)+E h k
  rw [show a+L=a+h+k by dsimp [L]; ring] at H
  linarith

theorem oneSided_of_mixed_locally_bounded {I : Set ℝ} {u : ℝ → ℝ} {δ ε : ℝ}
    (hI : Convex ℝ I) (hd : 0 ≤ δ) (he : 0 ≤ ε)
    (hu : Mixed I u δ ε) (hb : SegmentBounded I u) :
    OneSided I u (4*δ) (4*ε) := by
  have hD := mixed_difference hu
  have hE := chordError_good hd he
  have ordered : ∀ x ∈ I, ∀ y ∈ I, x < y → ∀ t : ℝ, 0 < t → t < 1 →
      u ((1-t)*x+t*y) ≤ (1-t)*u x+t*u y+4*δ+4*ε*t*(1-t)*|x-y| := by
    intro x hx y hy hxy t ht ht1
    let h := t*(y-x)
    let k := (1-t)*(y-x)
    have hh : 0 < h := mul_pos ht (sub_pos.mpr hxy)
    have hk : 0 < k := mul_pos (sub_pos.mpr ht1) (sub_pos.mpr hxy)
    have hsum : h+k=y-x := by dsimp [h,k]; ring
    have hxy' : x+h+k=y := by linarith
    have hinner : x+h=(1-t)*x+t*y := by dsimp [h]; ring
    have htEq : h/(h+k)=t := by
      rw [hsum]
      dsimp [h]
      field_simp [ne_of_gt (sub_pos.mpr hxy)]
    have hErr : h*k/(h+k)=t*(1-t)*|x-y| := by
      rw [hsum,abs_of_nonpos (sub_nonpos.mpr hxy.le)]
      dsimp [h,k]
      field_simp [ne_of_gt (sub_pos.mpr hxy)]
      <;> ring
    have H := chord_rotation hb hE hD hx (show x+h+k ∈ I by rwa [hxy']) hh hk hI
    rw [hxy',hinner,htEq] at H
    unfold ChordError at H
    rw [hErr] at H
    linarith
  intro x hx y hy t ht ht1
  rcases eq_or_lt_of_le ht with rfl | htpos
  · simp
    linarith
  rcases eq_or_lt_of_le ht1 with rfl | htlt
  · simp
    linarith
  rcases lt_trichotomy x y with hxy | hxy | hyx
  · exact ordered x hx y hy hxy t htpos htlt
  · subst y
    rw [show (1-t)*x+t*x=x by ring]
    simp
    linarith
  · have H := ordered y hy x hx hyx (1-t) (sub_pos.mpr htlt) (by linarith)
    rw [show (1-(1-t))*y+(1-t)*x=(1-t)*x+t*y by ring,
      show 1-(1-t)=t by ring,abs_sub_comm y x] at H
    linarith

#print axioms chordError_good
#print axioms mixed_difference
#print axioms rotation_normalized
#print axioms chord_rotation
#print axioms oneSided_of_mixed_locally_bounded
end MixedWright
