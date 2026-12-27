import Chords
noncomputable section
open Set
namespace Soifer
variable {K : Set Pt} {u a b c a' b' c' : Pt} {t s : ℝ}

lemma mix_ch (cv : Convex ℝ K) (ha : Ch K u t a) (hb : Ch K u t b)
    {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) : Ch K u t (mix r a b) := by
  have h := Ch.blend cv ha hb hr
  rwa [show (1-r)*t+r*t=t by ring] at h

lemma Outer.same (h : Outer K u t a b) (h' : Outer K u t a' b')
    (H : Body K) (inner : ∃ q, Ch (interior K) u t q) :
    det u a = det u a' ∧ det u b = det u b' :=
  ⟨le_antisymm (h.bounds H.convex inner h'.1).1 (h'.bounds H.convex inner h.1).1,
   le_antisymm (h'.bounds H.convex inner h.2.1).2 (h.bounds H.convex inner h'.2.1).2⟩

/-- Two solutions at different widths would give a longer middle chord
at the smaller width. Interpolate towards the larger middle chord just
far enough to reach the larger *outer* width, then reverse the weights. -/
lemma Triple.width_le (h : Triple K u t a b c) (h' : Triple K u s a' b' c')
    (H : Body K) (hu : u ≠ 0) (ht : 0 ≤ t) : s ≤ t := by
  by_contra! lt
  have i := inner_of_double H h.2.2.1
  have i' := inner_of_double H h'.2.2.1
  have suba := (h.1.bounds H.convex i (h'.1.1.reduce H.convex ht lt.le)).1
  have subb := (h.1.bounds H.convex i (h'.1.2.1.reduce H.convex ht lt.le)).2
  let r := (s-t)/(2*s-t)
  have hd : 0 < 2*s-t := by linarith
  have hr : r ∈ Icc (0:ℝ) 1 := ⟨div_nonneg (by linarith) hd.le,
    (div_le_one hd).2 (by linarith)⟩
  have eq : r*(2*s-t) = s-t := div_mul_cancel₀ _ hd.ne'
  have ah := Ch.blend H.convex h.1.1 h'.2.2.1 hr
  have bh := Ch.blend H.convex h.1.2.1 h'.2.2.1 hr
  rw [show (1-r)*t+r*(2*s)=s by linarith] at ah bh
  have ha := (h'.1.bounds H.convex i' ah).1
  have hb := (h'.1.bounds H.convex i' bh).2
  rw [height_mix,h'.2.2.2,height_mid] at ha hb
  have ah' := Ch.blend H.convex h'.2.2.1 h.1.1 hr
  have bh' := Ch.blend H.convex h'.2.2.1 h.1.2.1 hr
  rw [show (1-r)*(2*s)+r*t=s+t by linarith] at ah' bh'
  have ord' := (h'.1.bounds H.convex i' h'.1.1).2
  have lo : det u (mix r c' a) ≤ det u (mid a b) := by
    rw [height_mix,h'.2.2.2,height_mid,height_mid]
    nlinarith [mul_nonneg hr.1 (sub_nonneg.mpr (suba.trans ord'))]
  have hi : det u (mid a b) ≤ det u (mix r c' b) := by
    rw [height_mix,h'.2.2.2,height_mid,height_mid]
    nlinarith [mul_nonneg hr.1 (sub_nonneg.mpr (ord'.trans subb))]
  let f : ℝ → ℝ := fun z => det u (mix z (mix r c' a) (mix r c' b))
  have hf : Continuous f := by unfold f mix; fun_prop
  obtain ⟨z,hz,hz'⟩ := intermediate_value_Icc zero_le_one hf.continuousOn
    (show det u (mid a b) ∈ Icc (f 0) (f 1) by simpa [f,mix] using And.intro lo hi)
  have le := h.longest H hu ht (mix_ch H.convex ah' bh' hz) hz'
  linarith

lemma Ch.turn (h : Ch K u t a) : Ch K (-u) t (a+t • u) :=
  ⟨h.2,by simpa using h.1⟩

lemma Triple.turn (h : Triple K u t a b c) (hu : u ≠ 0) :
    Triple K (-u) t (b+t • u) (a+t • u) (c+(2*t) • u) := by
  have neg (p : Pt) : det (-u) p = -det u p := by simp [det]; ring
  refine ⟨⟨h.1.2.1.turn, h.1.1.turn, ?_⟩, ?_,h.2.2.1.turn,?_⟩
  · intro p hp
    have hq := hp.turn
    rw [neg_neg] at hq
    have hb := h.1.2.2 _ hq
    simp only [smul_neg,← neg_smul,height_move] at hb
    simp only [neg,height_move]
    exact ⟨by linarith [hb.2], by linarith [hb.1]⟩
  · intro r hp
    have hq := hp.turn
    rw [neg_neg] at hq
    apply h.2.1.excludes hu hq
    simp only [height_mid,smul_neg,← neg_smul,height_move]; ring
  · simp only [neg,height_mid,height_move,h.2.2.2]; ring

def shift (u a b c : Pt) (t : ℝ) : ℝ :=
  let d := mid a b - (c + (t/2) • u)
  u.1*d.1 + u.2*d.2

theorem shift_turn (u a b c : Pt) (t : ℝ) :
    shift (-u) (b+t • u) (a+t • u) (c+(2*t) • u) t = -shift u a b c t := by
  simp [shift,mid,mix]; ring

theorem shift_eq {u a b c : Pt} {t : ℝ} (hu : u ≠ 0)
    (he : det u c = det u (mid a b)) (hz : shift u a b c t = 0) :
    mid a b = c + (t/2) • u := by
  obtain ⟨r,hr⟩ := along (a := mid a b) (b := c + (t/2) • u) hu (by rw [height_move,he])
  have hh : 0 < u.1^2+u.2^2 := by
    have hn : u.1 ≠ 0 ∨ u.2 ≠ 0 := by
      by_contra! h0
      exact hu (Prod.ext h0.1 h0.2)
    rcases hn with e|e <;> nlinarith [sq_pos_of_ne_zero e]
  unfold shift at hz
  rw [hr] at hz
  simp at hz
  have hr0 : r = 0 := (mul_eq_zero.mp
    (show r*(u.1^2+u.2^2) = 0 by linarith)).resolve_right hh.ne'
  simpa [hr0] using hr

lemma Triple.balance (h : Triple K u t a b c) (h' : Triple K u s a' b' c')
    (H : Body K) (hu : u ≠ 0) (ht : 0 ≤ t) (hs : 0 ≤ s)
    (ha : shift u a b c t ≤ 0) (hb : 0 ≤ shift u a' b' c' s) :
    ∃ a₀ b₀ c₀, Triple K u t a₀ b₀ c₀ ∧ mid a₀ b₀ = c₀ + (t/2) • u := by
  have e := le_antisymm (h.width_le h' H hu ht) (h'.width_le h H hu hs)
  subst s
  obtain ⟨ea,eb⟩ := h.1.same h'.1 H (inner_of_double H h.2.2.1)
  let f := fun r : ℝ => shift u (mix r a a') (mix r b b') (mix r c c') t
  have hc : Continuous f := by unfold f shift mid mix; dsimp; fun_prop
  obtain ⟨r,hr,he⟩ := intermediate_value_Icc zero_le_one hc.continuousOn
    (show (0:ℝ) ∈ Icc (f 0) (f 1) by simpa [f,mix] using And.intro ha hb)
  have A : det u (mix r a a') = det u a := by rw [height_mix,ea]; ring
  have B : det u (mix r b b') = det u b := by rw [height_mix,eb]; ring
  have M : det u (mid (mix r a a') (mix r b b')) = det u (mid a b) := by
    rw [height_mid,A,B,height_mid]
  have C : det u (mix r c c') = det u (mid (mix r a a') (mix r b b')) := by
    rw [M,height_mix,h.2.2.2,h'.2.2.2,height_mid,height_mid,ea,eb]; ring
  refine ⟨_,_,_, ⟨⟨mix_ch H.convex h.1.1 h'.1.1 hr, mix_ch H.convex h.1.2.1 h'.1.2.1 hr,
    fun p hp => by rw [A,B]; exact h.1.2.2 _ hp⟩,
    ?_, mix_ch H.convex h.2.2.1 h'.2.2.1 hr, C⟩, shift_eq hu C he⟩
  exact fun r hp => h.2.1.excludes hu hp (by rw [height_move,M])
end Soifer
