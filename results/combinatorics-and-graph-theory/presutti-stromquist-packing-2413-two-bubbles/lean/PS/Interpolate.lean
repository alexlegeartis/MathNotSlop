import PS.Certificate

/-! Realize the rational signature by a genuine profile with exactly the
three designated recursion bands. Remaining steps are ordinary segments. -/
noncomputable section
namespace PS.Round
open Set Sig

variable {u v : ℝ → ℝ} {a b c x : ℝ} {s t : Sig}

lemma transfer (hx : 0 ≤ x) (f : Fit u 0 x s) (e : EqOn v u (Icc 0 x)) :
    Fit v 0 x s := by
  rw [← uIcc_of_le hx] at e
  have he : EqOn (energy v) (energy u) (uIcc 0 x) := fun _ ht => congrArg _ (e ht)
  refine ⟨f.built,f.width,?_,?_⟩
  · rw [intervalIntegral.integral_congr e]; exact f.area
  · rw [intervalIntegral.integral_congr he]; exact f.cost

def Follows (a b c : ℝ) (s : Sig) :=
  c ≤ s.width ∧ ∃ u, Bands u a b c ∧ Profile u ∧ Fit u 0 s.width s ∧ s.b = u s.width

lemma extend (f : Follows a b c s) (h : s.width ≤ 1) (r : ℝ) (hl : 0 ≤ r) (hr : r ≤ 1) :
    ∃ v, Bands v a b c ∧ Profile v ∧ Fit v 0 s.width s ∧
      ∀ x, s.width ≤ x → v x = s.b + r*(x-s.width) := by
  obtain ⟨l,u,hb,p,fit,b₀⟩ := f
  have h₀ := hb.c0.trans l
  let v x := if x ≤ s.width then u x else s.b + r*(x-s.width)
  have eq : EqOn v u (Icc 0 s.width) := fun _ k => if_pos k.2
  have ramp (x) (hx : s.width ≤ x) : v x = s.b + r*(x-s.width) := by
    rcases eq_or_lt_of_le hx with rfl|k
    · simp [v,b₀]
    · exact if_neg k.not_ge
  refine ⟨v,?_,?_,transfer h₀ fit eq,ramp⟩
  · refine ⟨hb.ha,hb.ab,hb.bc,hb.hc,?_,?_,?_⟩ <;> intro x hx
    · rw [eq ⟨hx.1,hx.2.trans (hb.ab.trans (hb.bc.trans l))⟩,hb.first x hx]
    · rw [eq ⟨hb.ha.trans hx.1,hx.2.trans (hb.bc.trans l)⟩,hb.second x hx]
    · rw [eq ⟨(hb.ha.trans hb.ab).trans hx.1,hx.2.trans l⟩,hb.third x hx]
  · have left : Slopes u 0 s.width := fun _ _ hx k hy => p.slopes hx k (hy.trans h)
    refine ⟨(eq ⟨le_rfl,h₀⟩).trans p.zero,(left.congr eq.symm).join ?_⟩
    intro x y hx k _
    rw [ramp x hx, ramp y (hx.trans k)]
    constructor <;> nlinarith

lemma Tail.follows (tail : Tail s t) (f : Follows a b c s) (hw : t.width ≤ 1) :
    Follows a b c t := by
  induction tail with
  | nil => exact f
  | @up t w _ _ hn ih =>
    have e : (t.up w).width = t.width+w := by simp only [width, Sig.up]; ring
    rw [e] at hw
    have ht := ih (by linarith)
    obtain ⟨v,bv,p,g,ramp⟩ := extend ht (by linarith) 1 zero_le_one le_rfl
    have h₀ := bv.c0.trans ht.1
    have k := g.up p h₀ (le_add_of_nonneg_right hn) hw (by
      intro x hx
      obtain ⟨l,r⟩ := p.range (h₀.trans hx.1) (hx.2.trans hw)
      rw [ramp x hx.1,one_mul] at l r ⊢
      exact ⟨l,r.trans (hx.2.trans hw), by simp⟩)
    rw [add_sub_cancel_left] at k
    rw [Follows,e]
    exact ⟨ht.1.trans (le_add_of_nonneg_right hn),v,bv,p,k,by
      rw [ramp _ (le_add_of_nonneg_right hn),one_mul,add_sub_cancel_left]; rfl⟩
  | @flat t w _ _ hn ih =>
    have e : (t.flat w).width = t.width+w := by simp only [width, Sig.flat]; ring
    rw [e] at hw
    have ht := ih (by linarith)
    obtain ⟨v,bv,p,g,ramp⟩ := extend ht (by linarith) 0 le_rfl zero_le_one
    have h₀ := bv.c0.trans ht.1
    have k := g.flat p h₀ (le_add_of_nonneg_right hn) hw (by
      intro x hx
      obtain ⟨l,r⟩ := p.range (h₀.trans hx.1) (hx.2.trans hw)
      rw [ramp x hx.1,zero_mul,add_zero] at l r ⊢
      exact ⟨l,r.trans (hx.2.trans hw), by simp⟩)
    rw [add_sub_cancel_left] at k
    rw [Follows,e]
    exact ⟨ht.1.trans (le_add_of_nonneg_right hn),v,bv,p,k,by
      rw [ramp _ (le_add_of_nonneg_right hn),zero_mul,add_zero]; rfl⟩

theorem Certificate.realized (h : Certificate a b c s) :
    ∃ u, Bands u a b c ∧ Profile u ∧ Fit u 0 1 s ∧
      rate u (bonus a b c) = price s a b c ∧ OrderRate u a b c (price s a b c) := by
  have hi : Follows a b c (initial a b c) := by
    let f : ℝ → ℝ := fun _ => b-a
    have hb := piece_bands h.ha.le h.ab.le h.bc.le h.hc.le f
    have hp := piece_profile (f := f) h.ha.le h.ab.le h.bc.le h.hc.le rfl
      (fun _ _ _ l _ => ⟨le_rfl, by unfold f; linarith⟩)
    rw [Follows,size]
    exact ⟨le_rfl,_,hb,hp,hb.fit hp⟩
  obtain ⟨_,u,bv,p,g,_⟩ := h.tail.follows hi h.total.le
  rw [h.total] at g
  have ha := g.area
  have hc := g.cost
  simp only [zero_mul,mul_zero,abs_nonpos_iff,sub_eq_zero] at ha hc
  have eq : rate u (bonus a b c) = price s a b c := by
    unfold rate price phi value
    rw [ha,hc]
  exact ⟨u,bv,p,g,eq,eq ▸ bv.exact_rate p⟩

end PS.Round
