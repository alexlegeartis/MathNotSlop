import Basic

/-!
The parallel-chord proof of the inscribed-hexagon lemma. We use closed
relations, not a choice of continuous endpoints. In particular, a horizontal
edge can supply a whole interval of starts of an extreme chord.
-/
noncomputable section
open Set Filter Topology
namespace Soifer

def mix (r : ℝ) (a b : Pt) := (1-r) • a + r • b
def mid (a b : Pt) := mix (1/2) a b

@[fun_prop] lemma cont_det {X : Type*} [TopologicalSpace X] {u v : X → Pt}
    (hu : Continuous u) (hv : Continuous v) : Continuous (fun x => det (u x) (v x)) :=
  (hu.fst.mul hv.snd).sub (hu.snd.mul hv.fst)
@[fun_prop] lemma cont_mid {X : Type*} [TopologicalSpace X] {a b : X → Pt}
    (ha : Continuous a) (hb : Continuous b) : Continuous (fun x => mid (a x) (b x)) :=
  by unfold mid mix; fun_prop

lemma height_mix (u a b : Pt) (s : ℝ) :
    det u (mix s a b) = (1-s)*det u a + s*det u b := by
  simp [det,mix]; ring
lemma height_mid (u a b : Pt) :
    det u (mid a b) = (det u a + det u b)/2 := by
  rw [mid,height_mix]; ring
@[simp] lemma height_move (u a : Pt) (r : ℝ) : det u (a + r • u) = det u a := by
  simp [det]; ring

lemma along {u a b : Pt} (hu : u ≠ 0) (h : det u a = det u b) :
    ∃ r : ℝ, a = b + r • u := by
  unfold det at h
  by_cases hx : u.1 = 0
  · have hy : u.2 ≠ 0 := fun h' => hu (Prod.ext hx h')
    refine ⟨(a.2-b.2)/u.2, ?_⟩
    ext
    · simpa [hx,hy] using h
    · simp; field_simp; ring
  · refine ⟨(a.1-b.1)/u.1, ?_⟩
    ext <;> simp <;> field_simp <;> linarith

def Ch (K : Set Pt) (u : Pt) (t : ℝ) (a : Pt) : Prop :=
  a ∈ K ∧ a + t • u ∈ K

def Outer (K : Set Pt) (u : Pt) (t : ℝ) (a b : Pt) : Prop :=
  Ch K u t a ∧ Ch K u t b ∧
  ∀ p, Ch (interior K) u t p → det u a ≤ det u p ∧ det u p ≤ det u b

def Short (K : Set Pt) (u : Pt) (t : ℝ) (a b : Pt) : Prop :=
  ∀ r : ℝ, ¬Ch (interior K) u (2*t) (mid a b + r • u)

def Triple (K : Set Pt) (u : Pt) (t : ℝ) (a b c : Pt) : Prop :=
  Outer K u t a b ∧ Short K u t a b ∧ Ch K u (2*t) c ∧ det u c = det u (mid a b)

variable {K : Set Pt} {u a b c p q : Pt} {t s : ℝ}

lemma Ch.blend (cv : Convex ℝ K) (hp : Ch K u t p) (hq : Ch K u s q)
    {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) :
    Ch K u ((1-r)*t+r*s) (mix r p q) := by
  refine ⟨cv hp.1 hq.1 (sub_nonneg.mpr hr.2) hr.1 (by ring), ?_⟩
  have h := cv hp.2 hq.2 (sub_nonneg.mpr hr.2) hr.1 (by ring)
  convert h using 1
  ext <;> simp [mix] <;> ring

lemma Ch.blend_int (cv : Convex ℝ K) (hp : Ch K u t p) (hq : Ch (interior K) u s q)
    {r : ℝ} (hr : r ∈ Ioc (0:ℝ) 1) :
    Ch (interior K) u ((1-r)*t+r*s) (mix r p q) := by
  refine ⟨cv.combo_self_interior_mem_interior hp.1 hq.1 (sub_nonneg.mpr hr.2) hr.1 (by ring), ?_⟩
  have h := cv.combo_self_interior_mem_interior hp.2 hq.2 (sub_nonneg.mpr hr.2) hr.1 (by ring)
  convert h using 1
  ext <;> simp [mix] <;> ring

lemma Ch.reduce (cv : Convex ℝ K) (h : Ch K u s p) (ht : 0 ≤ t) (hs : t ≤ s) :
    Ch K u t p := by
  rcases ht.eq_or_lt with eq|pos
  · subst t; simpa [Ch] using h.1
  have e := ht.trans hs
  have h0 := pos.trans_le hs
  refine ⟨h.1, ?_⟩
  have k := cv.add_smul_mem h.1 h.2 (t := t/s)
    ⟨div_nonneg ht e,(div_le_one h0).2 hs⟩
  rwa [smul_smul, div_mul_cancel₀ _ h0.ne'] at k

lemma inner_of_double (H : Body K) (h : Ch K u (2*t) p) :
    ∃ q, Ch (interior K) u t q := by
  obtain ⟨q,hq⟩ := H.full
  have ch : Ch (interior K) u 0 q := by simp [Ch,hq]
  have h' := Ch.blend_int H.convex h ch (r := 1/2) (by constructor <;> norm_num)
  rw [show (1-(1:ℝ)/2)*(2*t)+1/2*0=t by ring] at h'
  exact ⟨_, h'⟩

lemma Outer.bounds (h : Outer K u t a b) (cv : Convex ℝ K)
    (inner : ∃ q, Ch (interior K) u t q) (hp : Ch K u t p) :
    det u a ≤ det u p ∧ det u p ≤ det u b := by
  obtain ⟨q,hq⟩ := inner
  let S := {r : ℝ | det u a ≤ det u (mix r p q) ∧ det u (mix r p q) ≤ det u b}
  have hc : IsClosed S := by
    have f : Continuous (fun r => det u (mix r p q)) := by unfold mix; fun_prop
    exact (isClosed_le continuous_const f).inter (isClosed_le f continuous_const)
  have sub : Ioc (0:ℝ) 1 ⊆ S := by
    intro r hr
    have ch := Ch.blend_int cv hp hq hr
    rw [show (1-r)*t+r*t=t by ring] at ch
    exact h.2.2 _ ch
  have z := closure_minimal sub hc
  rw [closure_Ioc zero_ne_one] at z
  simpa [S,mix] using z (show (0:ℝ) ∈ Icc 0 1 from ⟨le_rfl, zero_le_one⟩)

private lemma small_step {P : ℝ → Prop} (h : ∀ᶠ r in 𝓝 (0:ℝ), P r) :
    ∃ r : ℝ, r ∈ Ioo (0:ℝ) 1 ∧ P r := by
  have h' : ∀ᶠ r in 𝓝[>] (0:ℝ), P r := h.filter_mono nhdsWithin_le_nhds
  exact ((eventually_mem_nhdsWithin.and
    ((gt_mem_nhds (show (0:ℝ) < 1 by norm_num) : ∀ᶠ r in 𝓝 (0:ℝ), r < 1).filter_mono
      nhdsWithin_le_nhds)).and h').exists

lemma Outer.strict (h : Outer K u t a b) (hu : u ≠ 0)
    (hp : Ch (interior K) u t p) : det u a < det u p ∧ det u p < det u b := by
  let v : Pt := (-u.2,u.1)
  have hv : 0 < det u v := by
    have hn : u.1 ≠ 0 ∨ u.2 ≠ 0 := by
      by_contra! h0
      exact hu (Prod.ext h0.1 h0.2)
    simp [det,v]
    rcases hn with e|e <;> nlinarith [sq_pos_of_ne_zero e]
  have op : IsOpen {q | Ch (interior K) u t q} :=
    isOpen_interior.inter (isOpen_interior.preimage (continuous_id.add continuous_const))
  have step (w : Pt) : ∃ r : ℝ, r ∈ Ioo (0:ℝ) 1 ∧ Ch (interior K) u t (p+r • w) :=
    small_step ((show Continuous (fun r : ℝ => p+r • w) by fun_prop).continuousAt
      (op.mem_nhds (by simpa using hp)))
  obtain ⟨r,hr,hr'⟩ := step v
  obtain ⟨s,hs,hs'⟩ := step (-v)
  have plus : det u (p+r • v) = det u p + r*det u v := by simp [det]; ring
  have minus : det u (p+s • -v) = det u p - s*det u v := by simp [det]; ring
  constructor
  · have x := (h.2.2 _ hs').1
    rw [minus] at x
    linarith [mul_pos hs.1 hv]
  · have x := (h.2.2 _ hr').2
    rw [plus] at x
    linarith [mul_pos hr.1 hv]

lemma Outer.mid_inner (h : Outer K u t a b) (H : Body K) (hu : u ≠ 0)
    (inner : ∃ q, Ch (interior K) u t q) :
    ∃ q ∈ interior K, det u q = det u (mid a b) := by
  obtain ⟨z,hz⟩ := inner
  obtain ⟨ha,hb⟩ := h.strict hu hz
  rw [show (∃ q ∈ interior K, det u q = det u (mid a b)) ↔
      ∃ q ∈ interior K, det u q = (det u a + det u b)/2 by rw [height_mid]]
  rcases le_total ((det u a + det u b)/2) (det u z) with e|e
  · let r := ((det u a + det u b)/2-det u a)/(det u z-det u a)
    have hr : 0 < r := div_pos (by linarith) (by linarith)
    have hr' : r ≤ 1 := (div_le_one (by linarith : 0 < det u z-det u a)).2 (by linarith)
    refine ⟨mix r a z,H.convex.combo_self_interior_mem_interior h.1.1 hz.1
      (sub_nonneg.mpr hr') hr (by ring), ?_⟩
    rw [height_mix]
    have eq : r*(det u z-det u a) = (det u a + det u b)/2-det u a := div_mul_cancel₀ _ (sub_ne_zero.mpr ha.ne')
    linarith
  · let r := (det u b-(det u a + det u b)/2)/(det u b-det u z)
    have hr : 0 < r := div_pos (by linarith) (by linarith)
    have hr' : r ≤ 1 := (div_le_one (by linarith : 0 < det u b-det u z)).2 (by linarith)
    refine ⟨mix r b z,H.convex.combo_self_interior_mem_interior h.2.1.1 hz.1
      (sub_nonneg.mpr hr') hr (by ring), ?_⟩
    rw [height_mix]
    have eq : r*(det u b-det u z) = det u b-(det u a + det u b)/2 := div_mul_cancel₀ _ (sub_ne_zero.mpr hb.ne')
    linarith

lemma Short.excludes (h : Short K u t a b) (hu : u ≠ 0)
    (hp : Ch (interior K) u (2*t) p) (e : det u p = det u (mid a b)) : False := by
  obtain ⟨r,rfl⟩ := along hu e
  exact h r hp

lemma Triple.positive (h : Triple K u t a b c) (H : Body K) (hu : u ≠ 0)
    (ht : 0 ≤ t) : 0 < t := by
  obtain ⟨p,hp,he⟩ := h.1.mid_inner H hu (inner_of_double H h.2.2.1)
  rcases ht.eq_or_lt with e|e
  · subst t
    exact (h.2.1.excludes hu (p := p) (by simp [Ch,hp]) he).elim
  exact e

lemma Triple.longest (h : Triple K u t a b c) (H : Body K) (hu : u ≠ 0)
    (ht : 0 ≤ t) (hp : Ch K u s p) (he : det u p = det u (mid a b)) : s ≤ 2*t := by
  by_contra! big
  have ps : 0 < s := by linarith
  obtain ⟨z,hz,hm⟩ := h.1.mid_inner H hu (inner_of_double H h.2.2.1)
  let r := (s-2*t)/s
  have hr : r ∈ Ioc (0:ℝ) 1 :=
    ⟨div_pos (by linarith) ps,(div_le_one ps).2 (by linarith)⟩
  have hq := Ch.blend_int H.convex hp (show Ch (interior K) u 0 z by simp [Ch,hz]) hr
  have eq : r*s = s-2*t := div_mul_cancel₀ _ ps.ne'
  rw [show (1-r)*s+r*0=2*t by linarith] at hq
  exact h.2.1.excludes hu hq (by rw [height_mix, he, hm]; ring)

lemma endpoints (H : Body K) (hp : Ch K u t p)
    (no : ∀ q, Ch (interior K) u t q → det u q ≠ det u p) :
    p ∉ interior K ∧ p + t • u ∉ interior K := by
  constructor
  · intro a
    obtain ⟨r,hr,hq⟩ := small_step (P := fun r => p + (-r*t) • u ∈ interior K)
      ((show Continuous (fun r : ℝ => p + (-r*t) • u) by fun_prop).continuousAt
        (isOpen_interior.mem_nhds (by simpa using a)))
    apply no (p + (-r*t) • u) ⟨hq,?_⟩ (height_move _ _ _)
    have hh := H.convex.combo_self_interior_mem_interior hp.2 a (sub_nonneg.mpr hr.2.le) hr.1
      (by ring)
    convert hh using 1
    ext <;> simp <;> ring
  · intro b
    obtain ⟨r,hr,hq⟩ := small_step (P := fun r => p + (r*t) • u + t • u ∈ interior K)
      ((show Continuous (fun r : ℝ => p + (r*t) • u + t • u) by fun_prop).continuousAt
        (isOpen_interior.mem_nhds (by simpa using b)))
    apply no (p + (r*t) • u) ⟨?_,hq⟩ (height_move _ _ _)
    have hh := H.convex.combo_self_interior_mem_interior hp.1 b (sub_nonneg.mpr hr.2.le) hr.1
      (by ring)
    convert hh using 1
    ext <;> simp <;> ring
end Soifer
