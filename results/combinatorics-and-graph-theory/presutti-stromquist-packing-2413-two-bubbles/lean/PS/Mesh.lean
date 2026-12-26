import PS.Profile

/-! Staircase approximation. Match both segment masses at every mesh
point by first rising, then staying flat. Only the initial, pure bands
are kept intact. -/

noncomputable section
namespace PS
open MeasureTheory Set Sig
variable {u v : ℝ → ℝ} {x y z d : ℝ} {s : Sig}

structure Fit (u : ℝ → ℝ) (d x : ℝ) (s : Sig) : Prop where
  built : s.Built
  width : s.width = x
  area : |s.area - ∫ t in (0:ℝ)..x, u t| ≤ d*x
  cost : |s.cost - ∫ t in (0:ℝ)..x, energy u t| ≤ 36*d*x

lemma fit_start (u) (d) : Fit u d 0 start := by
  refine ⟨.nil, by simp [width, start], ?_, ?_⟩ <;> norm_num [area, cost, start]

private lemma combine {a b i j k r : ℝ} (h : |a-i| ≤ r*x)
    (h' : |(b-a)-j| ≤ r*(y-x)) (he : i + j = k) : |b-k| ≤ r*y := by
  rw [abs_le] at *
  constructor <;> linarith

lemma Fit.extend {s' : Sig} (f : Fit u d x s) (p : Profile u)
    (hx : 0 ≤ x) (h : x ≤ y) (hy : y ≤ 1) (b : s'.Built) (w : s'.width = y)
    (cv : ContinuousOn v (Icc x y))
    (he : ∀ t ∈ Icc x y, 0 ≤ v t ∧ v t ≤ 1 ∧ |v t - u t| ≤ d)
    (ha : s'.area - s.area = ∫ t in x..y, v t)
    (hc : s'.cost - s.cost = ∫ t in x..y, energy v t) : Fit u d y s' := by
  refine ⟨b,w,?_,?_⟩
  · refine combine f.area ?_ (intervalIntegral.integral_add_adjacent_intervals
      (p.int le_rfl hx (h.trans hy)) (p.int hx h hy))
    rw [ha]
    exact int_error h (ContinuousOn.intervalIntegrable_of_Icc h cv) (p.int hx h hy)
      (fun t ht => (he t ht).2.2)
  · refine combine f.cost ?_ (intervalIntegral.integral_add_adjacent_intervals
      (p.eint le_rfl hx (h.trans hy)) (p.eint hx h hy))
    rw [hc]
    exact energy_error p hx h hy cv he

lemma Fit.up (f : Fit u d x s) (p : Profile u) (hx : 0 ≤ x) (h : x ≤ y) (hy : y ≤ 1)
    (he : ∀ t ∈ Icc x y, 0 ≤ s.b+(t-x) ∧ s.b+(t-x) ≤ 1 ∧ |s.b+(t-x) - u t| ≤ d) :
    Fit u d y (s.up (y-x)) := by
  refine f.extend (v := fun t => s.b+(t-x)) p hx h hy (f.built.up (sub_nonneg.mpr h))
    ?_ (by fun_prop) he ?_ ?_
  · have hw := f.width
    unfold Sig.width at hw ⊢
    simp only [Sig.up]; linarith
  · simpa only [f.width] using s.up_area y
  · simpa only [f.width, energy] using s.up_cost y

lemma Fit.flat (f : Fit u d x s) (p : Profile u) (hx : 0 ≤ x) (h : x ≤ y) (hy : y ≤ 1)
    (he : ∀ t ∈ Icc x y, 0 ≤ s.b ∧ s.b ≤ 1 ∧ |s.b - u t| ≤ d) :
    Fit u d y (s.flat (y-x)) := by
  refine f.extend (v := fun _ => s.b) p hx h hy (f.built.flat (sub_nonneg.mpr h))
    ?_ (by fun_prop) he ?_ ?_
  · have hw := f.width
    unfold Sig.width at hw ⊢
    simp only [Sig.flat]; linarith
  · simpa only [f.width] using s.flat_area y
  · simpa only [f.width, energy] using s.flat_cost y

private lemma step4 (hu : 0 ≤ x) (h : x ≤ d) : 0 ≤ x^4 ∧ x^4 ≤ d^3*x := by
  constructor
  · positivity
  · rw [show x^4 = x^3*x by ring]
    gcongr

def advance (u : ℝ → ℝ) (x y : ℝ) (s : Sig) : Sig :=
  let m := x + (u y-u x)
  (s.up (m-x)).flat (y-m)

theorem Fit.step (f : Fit u d x s) (p : Profile u) (hb : s.b = u x)
    (hx : 0 ≤ x) (h : x ≤ y) (hy : y ≤ 1) (hd : y-x ≤ d) :
    let s' := advance u x y s
    Fit u d y s' ∧ s'.b = u y ∧ s.boxes ≤ s'.boxes ∧
      s'.boxes ≤ s.boxes + d^3*(y-x) := by
  let m := x + (u y-u x)
  obtain ⟨h₁,h₂⟩ := p.slopes hx h hy
  have hm : x ≤ m := by unfold m; linarith
  have hn : m ≤ y := by unfold m; linarith
  obtain ⟨hl,hr⟩ := p.range hx (h.trans hy)
  obtain ⟨hl',hr'⟩ := p.range (hx.trans h) hy
  have f₁ := f.up p hx hm (hn.trans hy) (by
    intro t ht
    obtain ⟨ha,hc⟩ := p.slopes hx ht.1 (ht.2.trans (hn.trans hy))
    rw [abs_le]
    have := ht.2.trans hn
    exact ⟨by linarith [ht.1], by linarith, by linarith [ht.1], by linarith⟩)
  have eq : (s.up (m-x)).b = u y := by simp only [Sig.up, m]; linarith
  have f₂ := f₁.flat p (hx.trans hm) hn hy (by
    intro t ht
    obtain ⟨ha,hc⟩ := p.slopes ((hx.trans hm).trans ht.1) ht.2 hy
    rw [eq, abs_le]
    exact ⟨hl',hr'.trans hy, by linarith, by linarith [ht.1]⟩)
  refine ⟨f₂,eq,?_,?_⟩ <;> simp only [advance, Sig.up, Sig.flat] <;>
    have ⟨a,b⟩ := step4 (sub_nonneg.mpr hm) (show m-x ≤ d by linarith) <;>
    have ⟨c,e⟩ := step4 (sub_nonneg.mpr hn) (show y-m ≤ d by linarith) <;> linarith

/-- A quadrature of the tail. A cell [x,y] contributes a bottom box of
mass u(y)-u(x) and a top box with the remaining mass. -/
inductive Scan (u : ℝ → ℝ) (d a : ℝ) (s₀ : Sig) : ℝ → Sig → Prop
  | start : Scan u d a s₀ a s₀
  | step {x y s} : Scan u d a s₀ x s → x ≤ y → y-x ≤ d →
      Scan u d a s₀ y (advance u x y s)

theorem Scan.valid {a : ℝ} {s₀ : Sig} (scan : Scan u d a s₀ x s)
    (p : Profile u) (ha : 0 ≤ a) (hx : x ≤ 1)
    (f₀ : Fit u d a s₀) (hb : s₀.b = u a) :
    a ≤ x ∧ Fit u d x s ∧ s.b = u x ∧ s₀.boxes ≤ s.boxes ∧
      s.boxes ≤ s₀.boxes + d^3*(x-a) := by
  induction scan with
  | start => exact ⟨le_rfl, f₀, hb, le_rfl, by simp⟩
  | step _ h k ih =>
    obtain ⟨l,f,b,hl,hr⟩ := ih (h.trans hx)
    obtain ⟨g,b',hl',hr'⟩ := f.step p b (ha.trans l) h hx k
    exact ⟨l.trans h,g,b',hl.trans hl',by linarith⟩

theorem scan_exists (u : ℝ → ℝ) (s : Sig) (h : x ≤ y) (hd : 0 < d) :
    ∃ s', Scan u d x s y s' := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((y-x)/d)
  have aux (k : ℕ) (z : ℝ) (hl : x ≤ z) (hr : z ≤ y) (hk : z-x ≤ k*d) :
      ∃ s', Scan u d x s z s' := by
    induction k generalizing z with
    | zero =>
      rw [Nat.cast_zero,zero_mul] at hk
      have : z = x := by linarith
      subst z
      exact ⟨s,.start⟩
    | succ k ih =>
      rw [Nat.cast_succ, add_mul, one_mul] at hk
      let t := max x (z-d)
      have ht : x ≤ t := le_max_left ..
      have ht' : t ≤ z := max_le hl (by linarith)
      obtain ⟨s₁,f₁⟩ := ih t ht (ht'.trans hr)
        (sub_le_iff_le_add.mpr (max_le (by simp [mul_nonneg (Nat.cast_nonneg k) hd.le]) (by linarith)))
      exact ⟨_, .step f₁ ht' (by linarith [show z-d ≤ t from le_max_right ..])⟩
  exact aux n y h le_rfl ((div_lt_iff₀ hd).mp hn).le

end PS
