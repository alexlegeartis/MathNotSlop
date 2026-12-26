import PS.Round

/-! Density of rational three-band staircases in the strict comparisons. -/
noncomputable section
namespace PS.Round
open Sig Filter Topology

structure Approaches (f : ℕ → Sig) (s : Sig) : Prop where
  b : Tendsto (fun n => (f n).b) atTop (𝓝 s.b)
  t : Tendsto (fun n => (f n).t) atTop (𝓝 s.t)
  q : Tendsto (fun n => (f n).q) atTop (𝓝 s.q)
  v : Tendsto (fun n => (f n).v) atTop (𝓝 s.v)
  z : Tendsto (fun n => (f n).z) atTop (𝓝 s.z)
  d : Tendsto (fun n => (f n).d) atTop (𝓝 s.d)

variable {s : Sig} {f : ℕ → Sig} {g : ℕ → ℝ} {x y a b c d r : ℝ} {u : ℝ → ℝ}

lemma Approaches.up (h : Approaches f s) (l : Tendsto g atTop (𝓝 x)) :
    Approaches (fun n => (f n).up (g n)) (s.up x) :=
  ⟨h.b.add l,h.t,h.q,h.v.add (h.q.mul l),h.z,h.d⟩

lemma Approaches.flat (h : Approaches f s) (l : Tendsto g atTop (𝓝 x)) :
    Approaches (fun n => (f n).flat (g n)) (s.flat x) :=
  ⟨h.b,h.t.add l,h.q.add (h.b.mul l),h.v,h.z.add (((h.b.mul h.t).sub h.q).mul l),
    h.d.add (h.v.mul l)⟩

lemma Approaches.val (h : Approaches f s) :
    Tendsto (fun n => (f n).value) atTop (𝓝 s.value) := by
  obtain ⟨hb,ht,hq,hv,hz,hd⟩ := h
  simp only [value,cost,area]
  with_reducible repeat' first | assumption | apply tendsto_const_nhds | apply Tendsto.add
                               | apply Tendsto.sub | apply Tendsto.mul | apply Tendsto.div_const | apply Tendsto.pow

def left (a : ℝ) (n : ℕ) := pad a n
def middle (a b : ℝ) (n : ℕ) := left a n + pad (b-a) n
def right (a b c : ℝ) (n : ℕ) := middle a b n + pad (c-b) n
def headSig (a b c : ℝ) (n : ℕ) := initial (left a n) (middle a b n) (right a b c n)

lemma ends (ha : 0 ≤ a) (ab : a ≤ b) (bc : b ≤ c) :
    Tendsto (left a) atTop (𝓝 a) ∧ Tendsto (middle a b) atTop (𝓝 b) ∧
    Tendsto (right a b c) atTop (𝓝 c) := by
  have h : Tendsto (middle a b) atTop (𝓝 b) := by
    simpa using (pad_lim ha).add (pad_lim (sub_nonneg.mpr ab))
  exact ⟨pad_lim ha,h,by simpa using h.add (pad_lim (sub_nonneg.mpr bc))⟩

lemma init (ha : 0 ≤ a) (ab : a ≤ b) (bc : b ≤ c) :
    Approaches (headSig a b c) (initial a b c) := by
  obtain ⟨l,m,r⟩ := ends ha ab bc
  have h : Approaches (fun _ => start) start := by constructor <;> exact tendsto_const_nhds
  exact ((h.flat l).up (m.sub l)).flat (r.sub m)

lemma size (a b c) : (initial a b c).width = c := by
  simp only [width,initial,Sig.up,Sig.flat,start]; ring

lemma budget (ha : 0 ≤ a) (ab : a ≤ b) (bc : b ≤ c) (n : ℕ) :
    right a b c n ≤ c*n*unit n + 3*unit n := by
  unfold right middle left pad
  linarith [cut_le ha n, cut_le (sub_nonneg.mpr ab) n, cut_le (sub_nonneg.mpr bc) n]

lemma slack (hc : c ≤ 1) (n : ℕ) : c*n*unit n + 3*unit n < 1 := by
  rw [← add_mul]
  unfold unit
  rw [← mul_div_assoc,mul_one, div_lt_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) n)]

lemma approximate (p : Profile u) (h : Bands u a b c) (scan : Scan u d c (initial a b c) y s)
    (hy : y ≤ 1) : c ≤ y ∧ ∃ f, Approaches f s ∧
      ∀ n, Tail (headSig a b c n) (f n) ∧ (f n).width ≤ y*n*unit n + 3*unit n := by
  induction scan with
  | start =>
    refine ⟨le_rfl,_,init h.ha h.ab h.bc,fun n => ⟨.nil,?_⟩⟩
    rw [headSig,size]
    exact budget h.ha h.ab h.bc n
  | @step x y s _ hxy _ ih =>
    obtain ⟨hl,f,hf,k⟩ := ih (hxy.trans hy)
    let m := x + (u y-u x)
    obtain ⟨l,r⟩ := p.slopes (h.c0.trans hl) hxy hy
    have a₁ : 0 ≤ m-x := by unfold m; linarith
    have a₂ : 0 ≤ y-m := by unfold m; linarith
    refine ⟨hl.trans hxy,_,(hf.up (cut_lim a₁)).flat (cut_lim a₂),fun n =>
      ⟨((k n).1.up (cut_rat _ _) (cut_nn _ _)).flat (cut_rat _ _) (cut_nn _ _),?_⟩⟩
    have hw := (k n).2
    simp only [width,Sig.up,Sig.flat] at hw ⊢
    linarith [cut_le a₁ n,cut_le a₂ n]

lemma round_price (p : Profile u) (h : Bands u a b c)
    (scan : Scan u d c (initial a b c) 1 s) (hw : s.width = 1)
    (hr : r < price s a b c) : ∃ l m z t, Certificate l m z t ∧ r < price t l m z := by
  obtain ⟨_,f,hf,k⟩ := approximate p h scan le_rfl
  obtain ⟨l,m,z⟩ := ends h.ha h.ab h.bc
  have e : Tendsto (fun n => 1-(f n).width) atTop (𝓝 0) := by
    unfold width at hw
    simpa only [width,hw,sub_self] using
      (tendsto_const_nhds (x := (1:ℝ))).sub (hf.b.add hf.t)
  let t n := (f n).flat (1-(f n).width)
  have ht : Approaches t s := by
    have eq : s.flat 0 = s := by cases s; simp [Sig.flat]
    exact eq ▸ hf.flat e
  have hg := (((l.pow 4).add ((m.sub l).pow 4)).add ((z.sub m).pow 4))
  have limit : Tendsto (fun n => price (t n) (left a n) (middle a b n) (right a b c n))
      atTop (𝓝 (price s a b c)) := by
    have ne : 1-bonus a b c/64 ≠ 0 := by linarith [h.small]
    exact (ht.val.const_mul (3/32)).div (tendsto_const_nhds.sub (hg.div_const 64)) ne
  obtain ⟨n,hn⟩ := (limit.eventually (lt_mem_nhds hr)).exists
  have rl := pad_rat a n
  have rm := rat_add rl (pad_rat (b-a) n)
  have rz := rat_add rm (pad_rat (c-b) n)
  have hs : RationalSig start := by simp [RationalSig,start,rat_zero]
  have hq := (k n).1.rat (((hs.flat rl).up (rat_sub rm rl)).flat (rat_sub rz rm))
  have hrest := rat_sub rat_one (rat_add hq.1 hq.2.1)
  refine ⟨_,_,_,t n,⟨rl,rm,rz,pad_pos _ _,lt_add_of_pos_right _ (pad_pos _ _),
    lt_add_of_pos_right _ (pad_pos _ _), (budget h.ha h.ab h.bc n).trans_lt (slack h.hc n),
    (k n).1.flat hrest (sub_nonneg.mpr ((k n).2.trans (slack le_rfl _).le)),?_⟩,hn⟩
  simp only [t,width,Sig.flat]; ring

theorem rational_gain (p : Profile u) (h : Bands u a b c) (hr : r < rate u (bonus a b c)) :
    ∃ l m z t, Certificate l m z t ∧ r < price t l m z := by
  obtain ⟨f,hb⟩ := h.fit p
  obtain ⟨d,L,hd,hz,hL⟩ := tracks_exist p h.c0 h.hc f hb
  choose t ht _ using hL
  have limit : Tendsto (fun n => price (t n) a b c) atTop (𝓝 (rate u (bonus a b c))) :=
    (scan_limit p h.c0 f hb d hd hz t ht).1.div_const _
  obtain ⟨n,hn⟩ := (limit.eventually (lt_mem_nhds hr)).exists
  have fw := ((ht n).valid p h.c0 le_rfl (f.weaken h.c0 (hd n).le) hb).2.1.width
  exact round_price p h (ht n) fw hn

end PS.Round
