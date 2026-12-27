import Wythoff.Numbers
import Wythoff.Certificate

namespace Wythoff

def Single (p : Nat → Prop) := ∃ i, p i ∧ ∀ j, p j → j = i

private theorem empty_of_count {p : Nat → Bool} {n : Nat} (h : count p n = 0)
    {i : Nat} (hi : i < n) : p i = false := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [count] at h
    cases e : p n
    · by_cases hc : i = n
      · exact hc ▸ e
      · exact ih (by omega) (by omega)
    · simp [e] at h

private theorem one_of_count {p : Nat → Bool} {n : Nat} (h : count p n = 1) :
    Single (fun i => i < n ∧ p i = true) := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    rw [count] at h
    cases e : p n with
    | false =>
      simp [e] at h
      obtain ⟨i,⟨hi,hp⟩,hu⟩ := ih h
      refine ⟨i,⟨by omega,hp⟩,fun j ⟨hj,hq⟩ => hu j ⟨?_,hq⟩⟩
      have : j ≠ n := by intro he; rw [he,e] at hq; contradiction
      omega
    | true =>
      simp [e] at h
      refine ⟨n,⟨by omega,e⟩,fun j ⟨hj,hq⟩ => ?_⟩
      by_cases he : j < n
      · rw [empty_of_count h he] at hq; contradiction
      · omega

private theorem single_map {p : Nat → Bool} {n : Nat} {r : Nat → Prop}
    (f : Nat → Nat) (h : count p n = 1)
    (he : ∀ j, r j ↔ ∃ i, (i < n ∧ p i = true) ∧ f i = j) : Single r := by
  obtain ⟨i,hi,hu⟩ := one_of_count h
  refine ⟨f i, (he _).mpr ⟨i,hi,rfl⟩, fun j hj => ?_⟩
  obtain ⟨k,hk,rfl⟩ := (he j).mp hj
  rw [hu k hk]

private theorem single_sum {p q : Nat → Bool} {n : Nat} {r : Nat → Prop}
    (f g : Nat → Nat) (h : count p n + count q n = 1)
    (he : ∀ j, r j ↔ (∃ i, (i < n ∧ p i = true) ∧ f i = j) ∨
                            (∃ i, (i < n ∧ q i = true) ∧ g i = j)) : Single r := by
  by_cases hp : count p n = 0
  · refine single_map (p := q) (n := n) g (by omega) (fun j => ?_)
    rw [he]
    refine or_iff_right ?_
    rintro ⟨i,⟨hi,ht⟩,_⟩
    rw [empty_of_count hp hi] at ht; contradiction
  · refine single_map (p := p) (n := n) f (by omega) (fun j => ?_)
    rw [he]
    refine or_iff_left ?_
    rintro ⟨i,⟨hi,ht⟩,_⟩
    rw [empty_of_count (show count q n = 0 by omega) hi] at ht; contradiction

noncomputable section

theorem increasing (g : Bool) {i j : Nat} (h : i < j) : a g i < a g j := by
  have step (n : Nat) : a g n < a g (n+1) := by
    obtain ⟨k,hk,hf⟩ := covered n
    have hl := local_ok hk
    simp only [checkLocal, Bool.and_eq_true, decide_eq_true_eq] at hl
    have : left g (block k) 0 < left g (block k) 1 := by
      cases g
      · exact hl.1.1.2
      · exact hl.1.1.1
    have h0 : a g n + 2 = S n + left g (block k) 0 := hf.L g (i := 0) (by decide)
    have h1 := hf.L g (i := 1) (by decide)
    omega
  induction h with
  | refl => exact step i
  | @step k _ ih => exact Nat.lt_trans ih (step k)

private theorem diag_at {n w t : Nat} (hf : Fits n w) (ht : n = 0 ∨ t = 2)
    (ht' : t ≤ 2) (hc : diagonalTest w t = true) :
    Single (fun i => d true i = n+t) := by
  unfold diagonalTest at hc
  refine single_map (n+·) (beq_iff_eq.mp hc) (fun j => ?_)
  simp only [beq_iff_eq]
  constructor
  · intro e
    have := bounds true j
    have he : n + (j-n) = j := by omega
    have hd := hf.D true (i := j-n) (by omega)
    rw [he] at hd
    exact ⟨j-n,⟨by omega,by omega⟩,he⟩
  · rintro ⟨i,⟨hi,hs⟩,rfl⟩
    have := hf.D true (i := i) (by omega)
    omega

theorem diagonal (g : Bool) (x : Nat) : Single (fun i => d g i = x) := by
  cases g with
  | false => exact ⟨x,d_zero _,fun i h => by simpa using h⟩
  | true =>
    by_cases hx : x < 2
    · have hc := atStart
      simp only [checkStart, Bool.and_eq_true] at hc
      simpa using diag_at rootFits (.inl rfl) (Nat.le_of_lt hx) (checked hc.1.1.1 hx)
    · obtain ⟨k,hk,hf⟩ := covered (x-2)
      have hc := local_ok hk
      simp only [checkLocal, Bool.and_eq_true] at hc
      simpa only [Nat.sub_add_cancel (show 2 ≤ x by omega)] using
        diag_at hf (.inr rfl) (Nat.le_refl 2) hc.1.2

/-- A crossing of two diagonals in the ordered enumeration. -/
theorem crossing (i : Nat) :
    a true i ≠ P (d true i) ∧
    ∀ j, i < j → d true j < d true i →
      a true i = P (d true j) ∨ ∃ k, k < i ∧ a true i + d true j = b true k := by
  suffices aux : ∀ n w k, Fits n w → k ≤ 4 → localTest w k = true → i = n+k →
      a true i ≠ P (d true i) ∧
      ∀ j, i < j → d true j < d true i →
        a true i = P (d true j) ∨ ∃ l, l < i ∧ a true i + d true j = b true l by
    by_cases h : i < 4
    · have hc := atStart
      simp only [checkStart, Bool.and_eq_true] at hc
      exact aux 0 _ i rootFits (by omega) (checked hc.1.1.2 h) (by omega)
    · obtain ⟨k,hk,hf⟩ := covered (i-4)
      have hc := local_ok hk
      simp only [checkLocal, Bool.and_eq_true] at hc
      exact aux _ _ 4 hf (by decide) hc.2 (by omega)
  intro n w k hf hk hc ei
  subst i
  unfold P
  simp only [localTest, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hc
  obtain ⟨⟨⟨hlo,hhi⟩,hne⟩,ht⟩ := hc
  have al := hf.L true (i := k) (by omega)
  have dl := hf.D true (i := k) (by omega)
  constructor
  · have := hf.L false (i := diff true w k - 4) (by omega)
    rw [show d true (n+k) = n+(diff true w k-4) by omega]
    omega
  intro j hij hd
  have bj := bounds true j
  have bi := bounds true (n+k)
  have e : k+1+(j-(n+k+1)) = j-n := by omega
  have t := checked ht (i := j-(n+k+1)) (by omega)
  rw [e] at t
  simp only [crossTest, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq] at t
  have dj := hf.D true (i := j-n) (by omega)
  rw [show n+(j-n)=j by omega] at dj
  rcases t with ht | ⟨⟨h1,h2⟩,he | ⟨hp,hb⟩⟩
  · omega
  · left
    have := hf.L false (i := diff true w (j-n)-4) (by omega)
    rw [show d true j = n+(diff true w (j-n)-4) by omega]
    omega
  · have := hf.R true (i := k-1) (by omega)
    unfold Z at this
    exact ⟨n+(k-1), by omega, by omega⟩ |> Or.inr

end

noncomputable section

private theorem clip_left {g : Bool} {n j t : Nat} (ht : n = 0 ∨ 4 ≤ t)
    (ht' : t ≤ 8) (hj : a g j = Z n + t) : S n ≤ j ∧ j < S n + 11 := by
  have hb := bounds g j
  have hs : S (S n) = Z n := S_S n
  by_cases h : S n ≤ j
  · have := S_grows h
    omega
  · have := S_grows (show j ≤ S n by omega)
    have hz : n ≠ 0 := by intro e; rw [e, S_zero] at h; omega
    omega

private theorem clip_right {g : Bool} {n j t : Nat} (ht : n = 0 ∨ 4 ≤ t)
    (ht' : t ≤ 8) (hj : b g j = Z n + t) : n ≤ j ∧ j < n + 11 := by
  have hb := bounds g j
  by_cases h : n ≤ j
  · have := Z_grows h
    omega
  · have := Z_grows (show j ≤ n by omega)
    omega

private theorem row_at {n w t : Nat} {g small : Bool} (hf : Fits n w) (hc : closed w = true)
    (ht : n = 0 ∨ 4 ≤ t) (ht' : t ≤ 8) (hs : small = true → n = 0)
    (check : rowTest g small w t = true) :
    Single (fun i => a g i = Z n+t ∨ b g i = Z n+t) := by
  unfold rowTest at check
  refine single_sum (S n + ·) (n + ·) (beq_iff_eq.mp check) (fun j => ?_)
  simp only [beq_iff_eq, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  have hl := hf.low hc
  have hss : S (S n) = Z n := S_S n
  constructor
  · intro he
    by_cases ha : a g j = Z n + t
    · have h := clip_left ht ht' ha
      have e : S n+(j-S n) = j := by omega
      have h1 := hl.L g (i := j-S n) (by omega)
      rw [e] at h1
      exact .inl ⟨j-S n,⟨by omega,by omega⟩,e⟩
    · have hb := he.resolve_left ha
      have h := clip_right ht ht' hb
      have e : n+(j-n) = j := by omega
      have h1 := hf.R g (i := j-n) (by omega)
      have h2 := hf.D g (i := j-n) (by omega)
      rw [e] at h1 h2
      refine .inr ⟨j-n,⟨by omega,by omega,?_⟩,e⟩
      cases small
      · exact .inl rfl
      · have := hs rfl
        unfold b at hb
        exact .inr (by omega)
  · rintro (⟨i,⟨hi,hq⟩,rfl⟩ | ⟨i,⟨hi,hq,_⟩,rfl⟩)
    · have := hl.L g hi
      left; omega
    · have := hf.R g hi
      right; omega

private theorem interval {x : Nat} (h : 5 ≤ x) : ∃ n, Z (n+2) ≤ x ∧ x < Z (n+3) := by
  induction h with
  | refl =>
    have := Z_gap 2
    have := Z_two
    exact ⟨0,by change Z 2 ≤ 5; omega,by change 5 < Z (2+1); omega⟩
  | @step x _ ih =>
    obtain ⟨n,h1,h2⟩ := ih
    by_cases he : x+1 < Z (n+3)
    · exact ⟨n,by omega,he⟩
    · have := Z_gap (n+3)
      exact ⟨n+1,by change Z (n+3) ≤ x+1; omega,by change x+1 < Z (n+3+1); omega⟩

/-- Each coordinate belongs to exactly one unordered pair. -/
theorem coordinate (g : Bool) (x : Nat) : Single (fun i => a g i = x ∨ b g i = x) := by
  by_cases hx : x < 5
  · have hc := atStart
    simp only [checkStart, Bool.and_eq_true] at hc
    have hr : rowTest g true (block 0) x = true := by
      cases g
      · exact checked hc.2 hx
      · exact checked hc.1.2 hx
    have h := row_at rootFits (checked allClosed (by decide : 0 < totalBlocks))
      (.inl rfl) (by omega : x ≤ 8) (fun _ => rfl) hr
    simpa only [Z, S_zero, Nat.zero_add] using h
  · obtain ⟨n,h1,h2⟩ := interval (show 5 ≤ x by omega)
    obtain ⟨k,hk,hf⟩ := covered n
    have h3 : Z (n+2) = Z n + (span (block k) 2+2) := by
      unfold Z; rw [hf.shift (by decide)]; omega
    have h4 : Z (n+3) = Z (n+2) + width (atQ (block k) 2)+1 := by
      unfold Z
      rw [hf 2 (by decide), show n+3=n+2+1 from rfl, S_step]
      omega
    have hr := checked (rows_pass g hk) (i := x-Z (n+2)) (by omega)
    change rowTest g false (block k) (span (block k) 2 + 2 + (x - Z (n+2))) = true at hr
    rw [show span (block k) 2 + 2 + (x - Z (n+2)) = x - Z n by omega] at hr
    have hz := Z_gap n
    have hz' := Z_gap (n+1)
    have hz'' := Z_gap (n+2)
    change Z (n+1)+2 ≤ Z (n+2) ∧ Z (n+2) ≤ Z (n+1)+3 at hz'
    change Z (n+2)+2 ≤ Z (n+3) ∧ Z (n+3) ≤ Z (n+2)+3 at hz''
    have h := row_at hf (checked allClosed hk) (.inr (by omega : 4 ≤ x-Z n))
      (by omega) (by simp) hr
    rwa [show Z n+(x-Z n) = x by omega] at h

end
end Wythoff
