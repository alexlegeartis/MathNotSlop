/-
Contreras--Czyzowicz--Fraiji--Urrutia (1998), Section 2:
three vertex floodlights of total aperture at least 2π/3 illuminate every triangle.
Formalized from MathNotSlop note contreras-triangle-floodlights at
b8686af6b61832360890a8defcd80aa909639fab.
The final PlaneUniversal predicate quantifies all non-collinear triples of real
plane points, all points of their closed convex hull, arbitrary contiguous
closed Euclidean sectors, and every assignment of the supplied apertures.
The proof first uses rescaled homogeneous barycentric coordinates, then
proves exact equivalence with this coordinate geometry (including rotation,
reflection, scaling, angular wraparound, and dot-product vertex angles).
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic

set_option maxHeartbeats 1500000
open Real Set
open scoped Topology
namespace Contreras
noncomputable section

abbrev q : ℝ := π / 3

def Triangle (a b c : ℝ) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < c ∧ a + b + c = π

-- Homogeneous barycentric coordinates, scaled by inverse opposite side length.
def Ray (a x y t : ℝ) : Prop :=
  0 ≤ t ∧ t ≤ a ∧ sin t * x = sin (a-t) * y

def Lit (a aperture start x y : ℝ) : Prop :=
  (x = 0 ∧ y = 0) ∨ ∃ t, Ray a x y t ∧ start ≤ t ∧ t ≤ start + aperture

def Low (aperture start : ℝ) : Prop := start ≤ 0 ∧ 0 ≤ start+aperture
def High (a aperture start : ℝ) : Prop := start ≤ a ∧ a ≤ start+aperture

def FixedCover (a b c α β γ : ℝ) : Prop :=
  ∃ A B C : ℝ, ∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z →
    0 < x+y+z → Lit a α A y z ∨ Lit b β B z x ∨ Lit c γ C x y

def Works (a b c α β γ : ℝ) : Prop :=
  FixedCover a b c α β γ ∨ FixedCover a b c α γ β ∨
  FixedCover a b c β α γ ∨ FixedCover a b c β γ α ∨
  FixedCover a b c γ α β ∨ FixedCover a b c γ β α

def Universal (α β γ : ℝ) : Prop :=
  ∀ a b c, Triangle a b c → Works a b c α β γ

lemma angle_ranges {a b c : ℝ} (h : Triangle a b c) :
    0 < a ∧ a < π ∧ 0 < b ∧ b < π ∧ 0 < c ∧ c < π := by
  rcases h with ⟨ha,hb,hc,hs⟩
  exact ⟨ha, by linarith, hb, by linarith, hc, by linarith⟩

lemma ray_exists {a x y : ℝ} (ha : 0<a) (ha' : a<π)
    (hx : 0≤x) (hy : 0≤y) : ∃ t, Ray a x y t := by
  let f : ℝ → ℝ := fun t => sin t * x - sin (a-t) * y
  have hc : Continuous f := by dsimp [f]; fun_prop
  have hp := Real.sin_pos_of_pos_of_lt_pi ha ha'
  have h0 : f 0 ≤ 0 := by
    simp [f]
    positivity
  have h1 : 0 ≤ f a := by
    simp [f]
    positivity
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc ha.le hc.continuousOn
    (show (0:ℝ) ∈ Icc (f 0) (f a) from ⟨h0,h1⟩)
  exact ⟨t, ht.1, ht.2, sub_eq_zero.mp he⟩

lemma sin_pair_identity (a s t : ℝ) :
    sin s * sin (a-t) - sin t * sin (a-s) = sin a * sin (s-t) := by
  simp only [Real.sin_sub]
  ring

lemma sin_nonneg_iff_interval {u : ℝ} (hlo : -π < u) (hhi : u < π) :
    0 ≤ sin u ↔ 0 ≤ u := by
  constructor
  · intro h
    by_contra! hneg
    have hp := Real.sin_pos_of_pos_of_lt_pi (show 0 < -u by linarith)
      (show -u < π by linarith)
    rw [Real.sin_neg] at hp
    linarith
  · intro hu
    exact Real.sin_nonneg_of_nonneg_of_le_pi hu hhi.le

lemma ray_cmp {a x y t s : ℝ} (ha : 0<a) (ha' : a<π)
    (hx : 0≤x) (hy : 0≤y) (hxy : 0<x+y)
    (ht : Ray a x y t) (hs0 : 0≤s) (hsa : s≤a) :
    t ≤ s ↔ y * sin (a-s) ≤ x * sin s := by
  rcases ht with ⟨ht0,hta,hte⟩
  have hst : 0 < sin t + sin (a-t) := by
    by_cases hz : t=0
    · simp [hz, Real.sin_pos_of_pos_of_lt_pi ha ha']
    · have hp := Real.sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne ht0 (Ne.symm hz))
          (lt_of_le_of_lt hta ha')
      have hn := Real.sin_nonneg_of_nonneg_of_le_pi
        (show 0≤a-t by linarith) (show a-t≤π by linarith)
      linarith
  have hsa' := Real.sin_pos_of_pos_of_lt_pi ha ha'
  have hid : (sin t + sin (a-t)) * (x * sin s - y * sin (a-s)) =
      (x+y) * (sin a * sin (s-t)) := by
    rw [← sin_pair_identity]
    linear_combination (sin s + sin (a-s)) * hte
  have hsign : 0 ≤ sin (s-t) ↔ 0≤s-t :=
    sin_nonneg_iff_interval (by linarith) (by linarith)
  constructor
  · intro h
    have hsin := hsign.mpr (by linarith)
    have hnon : 0 ≤ (x+y) * (sin a * sin (s-t)) := by positivity
    rw [←hid] at hnon
    have := (mul_nonneg_iff_of_pos_left hst).mp hnon
    linarith
  · intro h
    have hnon : 0 ≤ (sin t+sin (a-t)) * (x*sin s-y*sin (a-s)) :=
      mul_nonneg hst.le (by linarith)
    rw [hid] at hnon
    have h' := (mul_nonneg_iff_of_pos_left hxy).mp hnon
    have h'' := (mul_nonneg_iff_of_pos_left hsa').mp h'
    have := hsign.mp h''
    linarith

lemma ray_cmp_rev {a x y t s : ℝ} (ha : 0<a) (ha' : a<π)
    (hx : 0≤x) (hy : 0≤y) (hxy : 0<x+y)
    (ht : Ray a x y t) (hs0 : 0≤s) (hsa : s≤a) :
    s ≤ t ↔ x * sin s ≤ y * sin (a-s) := by
  have hswap : Ray a y x (a-t) := by
    refine ⟨by linarith [ht.2.1], by linarith [ht.1], ?_⟩
    convert ht.2.2.symm using 1 <;> congr 2 <;> ring
  have h := ray_cmp ha ha' hy hx (by linarith : 0<y+x) hswap
    (show 0≤a-s by linarith) (show a-s≤a by linarith)
  rw [show a-(a-s)=s by ring] at h
  exact (show s≤t ↔ a-t≤a-s by constructor <;> intro hh <;> linarith).trans h

lemma ray_unique {a x y t s : ℝ} (ha : 0<a) (ha' : a<π)
    (hx : 0≤x) (hy : 0≤y) (hxy : 0<x+y)
    (ht : Ray a x y t) (hs : Ray a x y s) : t=s := by
  apply le_antisymm
  · apply (ray_cmp ha ha' hx hy hxy ht hs.1 hs.2.1).2
    nlinarith [hs.2.2]
  · apply (ray_cmp_rev ha ha' hx hy hxy ht hs.1 hs.2.1).2
    nlinarith [hs.2.2]

lemma lit_start_zero_iff {a α x y : ℝ} (ha : 0<a) (ha' : a<π)
    (hα : 0≤α) (hαa : α≤a) (hx : 0≤x) (hy : 0≤y) :
    Lit a α 0 x y ↔ y * sin (a-α) ≤ x * sin α := by
  by_cases hz : x=0 ∧ y=0
  · rcases hz with ⟨rfl,rfl⟩
    simp [Lit]
  have hxy : 0<x+y := by
    by_contra! h
    exact hz ⟨by linarith, by linarith⟩
  constructor
  · rintro (hh|⟨t,ht,_,hℓ⟩)
    · contradiction
    · exact (ray_cmp ha ha' hx hy hxy ht hα hαa).mp (by linarith)
  · intro h
    obtain ⟨t,ht⟩ := ray_exists ha ha' hx hy
    exact Or.inr ⟨t,ht,ht.1,by simpa using (ray_cmp ha ha' hx hy hxy ht hα hαa).mpr h⟩

lemma lit_start_high_iff {a α x y : ℝ} (ha : 0<a) (ha' : a<π)
    (hα : 0≤α) (hαa : α≤a) (hx : 0≤x) (hy : 0≤y) :
    Lit a α (a-α) x y ↔ x * sin (a-α) ≤ y * sin α := by
  by_cases hz : x=0 ∧ y=0
  · rcases hz with ⟨rfl,rfl⟩
    simp [Lit]
  have hxy : 0<x+y := by
    by_contra! h
    exact hz ⟨by linarith, by linarith⟩
  have he : a-(a-α)=α := by ring
  constructor
  · rintro (hh|⟨t,ht,hl,_⟩)
    · contradiction
    · have h := (ray_cmp_rev ha ha' hx hy hxy ht
          (show 0≤a-α by linarith) (show a-α≤a by linarith)).mp hl
      simpa only [he] using h
  · intro h
    obtain ⟨t,ht⟩ := ray_exists ha ha' hx hy
    refine Or.inr ⟨t,ht,?_,by linarith [ht.2.1]⟩
    apply (ray_cmp_rev ha ha' hx hy hxy ht
          (show 0≤a-α by linarith) (show a-α≤a by linarith)).mpr
    simpa only [he] using h

lemma lit_low_ray_iff {a α L x : ℝ} (ha : 0<a) (ha' : a<π) (hx : 0<x) :
    Lit a α L x 0 ↔ Low α L := by
  constructor
  · rintro (hh|⟨t,ht,hl,hr⟩)
    · linarith [hh.1]
    have hcmp := (ray_cmp ha ha' hx.le (le_refl 0) (by simpa using hx) ht
      (le_refl 0) ha.le).mpr (by simp)
    have hzero : t=0 := by linarith [ht.1]
    exact ⟨by simpa [hzero] using hl, by simpa [hzero] using hr⟩
  · intro h
    exact Or.inr ⟨0,⟨le_refl 0,ha.le,by simp⟩,h.1,h.2⟩

lemma lit_high_ray_iff {a α L y : ℝ} (ha : 0<a) (ha' : a<π) (hy : 0<y) :
    Lit a α L 0 y ↔ High a α L := by
  constructor
  · rintro (hh|⟨t,ht,hl,hr⟩)
    · linarith [hh.2]
    have hcmp := (ray_cmp_rev ha ha' (le_refl 0) hy.le (by simpa using hy) ht
      ha.le (le_refl a)).mpr (by simp)
    have hzero : t=a := by linarith [ht.2.1]
    exact ⟨by simpa [hzero] using hl, by simpa [hzero] using hr⟩
  · intro h
    exact Or.inr ⟨a,⟨ha.le,le_refl a,by simp⟩,h.1,h.2⟩

lemma lit_move_low {a α L x y : ℝ} (hL : Low α L) :
    Lit a α L x y → Lit a α 0 x y := by
  rintro (h|⟨t,ht,hl,hr⟩)
  · exact Or.inl h
  · exact Or.inr ⟨t,ht,ht.1,by linarith [hL.1]⟩

lemma lit_move_high {a α L x y : ℝ} (hL : High a α L) :
    Lit a α L x y → Lit a α (a-α) x y := by
  rintro (h|⟨t,ht,hl,hr⟩)
  · exact Or.inl h
  · exact Or.inr ⟨t,ht,by linarith [hL.2],by linarith [ht.2.1]⟩

lemma lit_span {a α x y : ℝ} (ha : 0<a) (ha' : a<π)
    (hα : a≤α) (hx : 0≤x) (hy : 0≤y) : Lit a α 0 x y := by
  obtain ⟨t,ht⟩ := ray_exists ha ha' hx hy
  exact Or.inr ⟨t,ht,ht.1,by linarith [ht.2.1]⟩

lemma opposite_unlit {a α L : ℝ} (ha : 0<a) (ha' : a<π)
    (hα : α<a) : ∃ x y, 0<x ∧ 0<y ∧ ¬ Lit a α L x y := by
  have hangle : ∃ t, 0<t ∧ t<a ∧ ¬ (L≤t ∧ t≤L+α) := by
    by_cases hL : 0<L
    · refine ⟨min (L/2) (a/2),lt_min (by linarith) (by linarith),?_,?_⟩
      · exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
      · intro hh
        have := min_le_left (L/2) (a/2)
        linarith [hh.1]
    · have hm : max 0 (L+α)<a := max_lt ha (by linarith)
      refine ⟨(max 0 (L+α)+a)/2, ?_, by linarith,?_⟩
      · linarith [le_max_left 0 (L+α)]
      · intro hh
        linarith [le_max_right 0 (L+α),hh.2]
  obtain ⟨t,ht0,hta,htnot⟩ := hangle
  have hx := Real.sin_pos_of_pos_of_lt_pi (show 0<a-t by linarith)
    (show a-t<π by linarith)
  have hy := Real.sin_pos_of_pos_of_lt_pi ht0 (lt_trans hta ha')
  refine ⟨sin (a-t), sin t,hx,hy,?_⟩
  rintro (hh|⟨s,hs,hl,hr⟩)
  · linarith [hh.1]
  · have ht : Ray a (sin (a-t)) (sin t) t := ⟨ht0.le,hta.le,by ring⟩
    have hst := ray_unique ha ha' hx.le hy.le (by positivity) hs ht
    exact htnot ⟨by simpa [hst] using hl,by simpa [hst] using hr⟩


lemma side_low_high_exclusive {a α L : ℝ} (hα : α<a) :
    ¬ (Low α L ∧ High a α L) := by
  rintro ⟨hl,hh⟩
  linarith [hl.1, hh.2]

lemma forced_cycle {a b c α β γ A B C : ℝ}
    (ht : Triangle a b c) (hα : α<a) (hβ : β<b) (hγ : γ<c)
    (hcov : ∀ x y z : ℝ, 0≤x → 0≤y → 0≤z → 0<x+y+z →
      Lit a α A y z ∨ Lit b β B z x ∨ Lit c γ C x y) :
    (Low α A ∧ Low β B ∧ Low γ C) ∨ (High a α A ∧ High b β B ∧ High c γ C) := by
  rcases angle_ranges ht with ⟨ha,ha',hb,hb',hc,hc'⟩
  have sideA : Low β B ∨ High c γ C := by
    by_contra! h
    obtain ⟨y,z,hy,hz,hN⟩ := opposite_unlit (α:=α) (L:=A) ha ha' hα
    rcases hcov 0 y z (le_refl 0) hy.le hz.le (by linarith) with hA|hBC
    · exact hN hA
    · rcases hBC with hB|hC
      · exact h.1 ((lit_low_ray_iff hb hb' hz).mp hB)
      · exact h.2 ((lit_high_ray_iff hc hc' hy).mp hC)
  have sideB : Low γ C ∨ High a α A := by
    by_contra! h
    obtain ⟨z,x,hz,hx,hN⟩ := opposite_unlit (α:=β) (L:=B) hb hb' hβ
    rcases hcov x 0 z hx.le (le_refl 0) hz.le (by linarith) with hA|hBC
    · exact h.2 ((lit_high_ray_iff ha ha' hz).mp hA)
    · rcases hBC with hB|hC
      · exact hN hB
      · exact h.1 ((lit_low_ray_iff hc hc' hx).mp hC)
  have sideC : Low α A ∨ High b β B := by
    by_contra! h
    obtain ⟨x,y,hx,hy,hN⟩ := opposite_unlit (α:=γ) (L:=C) hc hc' hγ
    rcases hcov x y 0 hx.le hy.le (le_refl 0) (by linarith) with hA|hBC
    · exact h.1 ((lit_low_ray_iff ha ha' hy).mp hA)
    · rcases hBC with hB|hC
      · exact h.2 ((lit_high_ray_iff hb hb' hx).mp hB)
      · exact hN hC
  have exclA := side_low_high_exclusive (L:=A) hα
  have exclB := side_low_high_exclusive (L:=B) hβ
  have exclC := side_low_high_exclusive (L:=C) hγ
  tauto

def CycleCover (kA kB kC : ℝ) : Prop :=
  ∀ x y z : ℝ, 0≤x → 0≤y → 0≤z → 0<x+y+z →
      z≤kA*y ∨ x≤kB*z ∨ y≤kC*x

lemma cycle_cover_iff {kA kB kC : ℝ} (hA : 0≤kA) (hB : 0≤kB) (hC : 0≤kC) :
    CycleCover kA kB kC ↔ 1≤kA*kB*kC := by
  constructor
  · intro h
    by_contra! hbad
    let f : ℝ → ℝ := fun t => (kA+t)*(kB+t)*kC
    have hc : ContinuousAt f 0 := by dsimp [f]; fun_prop
    have hev : ∀ᶠ t in 𝓝 (0:ℝ), f t < 1 :=
      hc.eventually_lt continuousAt_const (by simpa [f] using hbad)
    obtain ⟨ε,hε,hball⟩ := Metric.eventually_nhds_iff.mp hev
    let δ := ε/2
    have hd : 0<δ := by dsimp [δ]; linarith
    have hδ : f δ<1 := hball (by rw [Real.dist_eq, sub_zero, abs_of_pos hd]; dsimp [δ]; linarith)
    let rA := kA+δ
    let rB := kB+δ
    have hrA : 0<rA := by dsimp [rA]; linarith
    have hrB : 0<rB := by dsimp [rB]; linarith
    have hrA' : kA<rA := by dsimp [rA]; linarith
    have hrB' : kB<rB := by dsimp [rB]; linarith
    rcases h (rB*rA) 1 rA (by positivity) (by norm_num) hrA.le (by positivity) with h1|h23
    · simp only [mul_one] at h1
      linarith
    · rcases h23 with h2|h3
      · exact (not_le_of_gt (mul_lt_mul_of_pos_right hrB' hrA)) h2
      · have : kC*(rB*rA) < 1 := by
          calc
            kC*(rB*rA) = f δ := by dsimp [f,rA,rB]; ring
            _ < 1 := hδ
        linarith
  · intro h x y z hx hy hz hsum
    by_contra! hh
    have hz' : 0<z := lt_of_le_of_lt (mul_nonneg hA hy) hh.1
    have hx' : 0<x := lt_of_le_of_lt (mul_nonneg hB hz) hh.2.1
    have hy' : 0<y := lt_of_le_of_lt (mul_nonneg hC hx) hh.2.2
    have hmul : kA*kB*kC * (x*y*z) < x*y*z := by
      calc
        kA*kB*kC*(x*y*z) = (kA*y)*(kB*z)*(kC*x) := by ring
        _ ≤ z*x*(kC*x) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul hh.1.le hh.2.1.le (mul_nonneg hB hz) hz)
            (mul_nonneg hC hx)
        _ < z*x*y := mul_lt_mul_of_pos_left hh.2.2 (by positivity)
        _ = x*y*z := by ring
    have hle : x*y*z ≤ kA*kB*kC*(x*y*z) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right h (by positivity : 0≤x*y*z)
    exact (not_lt_of_ge hle) hmul

def Numer (α β γ : ℝ) : ℝ := sin α * sin β * sin γ
def Denom (a b c α β γ : ℝ) : ℝ := sin (a-α) * sin (b-β) * sin (c-γ)

lemma fixed_small_iff {a b c α β γ : ℝ} (ht : Triangle a b c)
    (hα0 : 0≤α) (hβ0 : 0≤β) (hγ0 : 0≤γ)
    (hα : α<a) (hβ : β<b) (hγ : γ<c) :
    FixedCover a b c α β γ ↔ Denom a b c α β γ ≤ Numer α β γ := by
  rcases angle_ranges ht with ⟨ha,ha',hb,hb',hc,hc'⟩
  have dA := Real.sin_pos_of_pos_of_lt_pi (show 0<a-α by linarith)
    (show a-α<π by linarith)
  have dB := Real.sin_pos_of_pos_of_lt_pi (show 0<b-β by linarith)
    (show b-β<π by linarith)
  have dC := Real.sin_pos_of_pos_of_lt_pi (show 0<c-γ by linarith)
    (show c-γ<π by linarith)
  have nA := Real.sin_nonneg_of_nonneg_of_le_pi hα0 (by linarith : α≤π)
  have nB := Real.sin_nonneg_of_nonneg_of_le_pi hβ0 (by linarith : β≤π)
  have nC := Real.sin_nonneg_of_nonneg_of_le_pi hγ0 (by linarith : γ≤π)
  let kA := sin α / sin (a-α)
  let kB := sin β / sin (b-β)
  let kC := sin γ / sin (c-γ)
  have kA0 : 0≤kA := div_nonneg nA dA.le
  have kB0 : 0≤kB := div_nonneg nB dB.le
  have kC0 : 0≤kC := div_nonneg nC dC.le
  have hprod : 1≤kA*kB*kC ↔ Denom a b c α β γ ≤ Numer α β γ := by
    dsimp [kA,kB,kC,Numer,Denom]
    rw [div_mul_div_comm, div_mul_div_comm, le_div_iff₀ (by positivity)]
    simp
  have lowA (x y : ℝ) (hx : 0≤x) (hy : 0≤y) :
      Lit a α 0 x y ↔ y≤kA*x := by
    rw [lit_start_zero_iff ha ha' hα0 hα.le hx hy, show kA*x = x*sin α / sin (a-α) by dsimp [kA]; ring]
    exact (le_div_iff₀ dA).symm
  have lowB (x y : ℝ) (hx : 0≤x) (hy : 0≤y) :
      Lit b β 0 x y ↔ y≤kB*x := by
    rw [lit_start_zero_iff hb hb' hβ0 hβ.le hx hy, show kB*x = x*sin β / sin (b-β) by dsimp [kB]; ring]
    exact (le_div_iff₀ dB).symm
  have lowC (x y : ℝ) (hx : 0≤x) (hy : 0≤y) :
      Lit c γ 0 x y ↔ y≤kC*x := by
    rw [lit_start_zero_iff hc hc' hγ0 hγ.le hx hy, show kC*x = x*sin γ / sin (c-γ) by dsimp [kC]; ring]
    exact (le_div_iff₀ dC).symm
  have highA (x y : ℝ) (hx : 0≤x) (hy : 0≤y) :
      Lit a α (a-α) x y ↔ x≤kA*y := by
    rw [lit_start_high_iff ha ha' hα0 hα.le hx hy, show kA*y = y*sin α / sin (a-α) by dsimp [kA]; ring]
    exact (le_div_iff₀ dA).symm
  have highB (x y : ℝ) (hx : 0≤x) (hy : 0≤y) :
      Lit b β (b-β) x y ↔ x≤kB*y := by
    rw [lit_start_high_iff hb hb' hβ0 hβ.le hx hy, show kB*y = y*sin β / sin (b-β) by dsimp [kB]; ring]
    exact (le_div_iff₀ dB).symm
  have highC (x y : ℝ) (hx : 0≤x) (hy : 0≤y) :
      Lit c γ (c-γ) x y ↔ x≤kC*y := by
    rw [lit_start_high_iff hc hc' hγ0 hγ.le hx hy, show kC*y = y*sin γ / sin (c-γ) by dsimp [kC]; ring]
    exact (le_div_iff₀ dC).symm
  constructor
  · rintro ⟨A,B,C,hcov⟩
    rcases forced_cycle ht hα hβ hγ hcov with hL|hH
    · apply hprod.mp
      apply (cycle_cover_iff kA0 kB0 kC0).mp
      intro x y z hx hy hz hsum
      rcases hcov x y z hx hy hz hsum with h1|h2
      · exact Or.inl ((lowA y z hy hz).mp (lit_move_low hL.1 h1))
      · rcases h2 with h2|h3
        · exact Or.inr (Or.inl ((lowB z x hz hx).mp (lit_move_low hL.2.1 h2)))
        · exact Or.inr (Or.inr ((lowC x y hx hy).mp (lit_move_low hL.2.2 h3)))
    · apply hprod.mp
      have hh : CycleCover kA kC kB := by
        intro x y z hx hy hz hsum
        rcases hcov x z y hx hz hy (by linarith) with h1|h2
        · exact Or.inl ((highA z y hz hy).mp (lit_move_high hH.1 h1))
        · rcases h2 with h2|h3
          · exact Or.inr (Or.inr ((highB y x hy hx).mp (lit_move_high hH.2.1 h2)))
          · exact Or.inr (Or.inl ((highC x z hx hz).mp (lit_move_high hH.2.2 h3)))
      have hp := (cycle_cover_iff kA0 kC0 kB0).mp hh
      convert hp using 1 <;> ring
  · intro h
    have hcov := (cycle_cover_iff kA0 kB0 kC0).mpr (hprod.mpr h)
    refine ⟨0,0,0,?_⟩
    intro x y z hx hy hz hsum
    rcases hcov x y z hx hy hz hsum with h1|h2
    · exact Or.inl ((lowA y z hy hz).mpr h1)
    · rcases h2 with h2|h3
      · exact Or.inr (Or.inl ((lowB z x hz hx).mpr h2))
      · exact Or.inr (Or.inr ((lowC x y hx hy).mpr h3))

lemma fixed_spanA {a b c α β γ : ℝ} (ht : Triangle a b c) (h : a≤α) :
    FixedCover a b c α β γ := by
  rcases angle_ranges ht with ⟨ha,ha',_,_,_,_⟩
  refine ⟨0,0,0,?_⟩
  intro x y z hx hy hz hs
  exact Or.inl (lit_span ha ha' h hy hz)

lemma fixed_spanB {a b c α β γ : ℝ} (ht : Triangle a b c) (h : b≤β) :
    FixedCover a b c α β γ := by
  rcases angle_ranges ht with ⟨_,_,hb,hb',_,_⟩
  refine ⟨0,0,0,?_⟩
  intro x y z hx hy hz hs
  exact Or.inr (Or.inl (lit_span hb hb' h hz hx))

lemma fixed_spanC {a b c α β γ : ℝ} (ht : Triangle a b c) (h : c≤γ) :
    FixedCover a b c α β γ := by
  rcases angle_ranges ht with ⟨_,_,_,_,hc,hc'⟩
  refine ⟨0,0,0,?_⟩
  intro x y z hx hy hz hs
  exact Or.inr (Or.inr (lit_span hc hc' h hx hy))


lemma equilateral : Triangle q q q := by
  unfold Triangle q
  exact ⟨by positivity,by positivity,by positivity,by ring⟩

lemma sin_q_pos : 0<sin q := Real.sin_pos_of_pos_of_lt_pi (by unfold q; positivity)
  (by unfold q; linarith [Real.pi_pos])

lemma works_span {a b c α β γ : ℝ} (ht : Triangle a b c)
    (h : (a≤α ∨ a≤β ∨ a≤γ) ∨ (b≤α ∨ b≤β ∨ b≤γ) ∨ (c≤α ∨ c≤β ∨ c≤γ)) :
    Works a b c α β γ := by
  unfold Works
  rcases h with ha|hbc
  · rcases ha with ha|hαγ
    · exact Or.inl (fixed_spanA ht ha)
    · rcases hαγ with hβ|hγ
      · exact Or.inr (Or.inr (Or.inl (fixed_spanA ht hβ)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (fixed_spanA ht hγ)))))
  · rcases hbc with hb|hc
    · rcases hb with hα|hβγ
      · exact Or.inr (Or.inr (Or.inl (fixed_spanB ht hα)))
      · rcases hβγ with hβ|hγ
        · exact Or.inl (fixed_spanB ht hβ)
        · exact Or.inr (Or.inl (fixed_spanB ht hγ))
    · rcases hc with hα|hβγ
      · exact Or.inr (Or.inr (Or.inr (Or.inl (fixed_spanC ht hα))))
      · rcases hβγ with hβ|hγ
        · exact Or.inr (Or.inl (fixed_spanC ht hβ))
        · exact Or.inl (fixed_spanC ht hγ)

def Criterion (α β γ : ℝ) : Prop :=
  q≤α ∨ q≤β ∨ q≤γ ∨
    (α<q ∧ β<q ∧ γ<q ∧ Denom q q q α β γ ≤ Numer α β γ)

lemma equilateral_iff {α β γ : ℝ} (hα : 0≤α) (hβ : 0≤β) (hγ : 0≤γ) :
    Works q q q α β γ ↔ Criterion α β γ := by
  by_cases h : q≤α ∨ q≤β ∨ q≤γ
  · constructor
    · intro _
      unfold Criterion
      tauto
    · intro _
      exact works_span equilateral (Or.inl h)
  · push_neg at h
    rcases h with ⟨ha,hb,hc⟩
    have e1 := fixed_small_iff equilateral hα hβ hγ ha hb hc
    have e2 := fixed_small_iff equilateral hα hγ hβ ha hc hb
    have e3 := fixed_small_iff equilateral hβ hα hγ hb ha hc
    have e4 := fixed_small_iff equilateral hβ hγ hα hb hc ha
    have e5 := fixed_small_iff equilateral hγ hα hβ hc ha hb
    have e6 := fixed_small_iff equilateral hγ hβ hα hc hb ha
    unfold Works Criterion
    rw [e1,e2,e3,e4,e5,e6]
    simp only [not_le_of_gt ha, not_le_of_gt hb, not_le_of_gt hc, false_or,
      true_and, ha, hb, hc]
    simp [Denom,Numer,mul_comm,mul_left_comm,mul_assoc]

def logSin (x : ℝ) : ℝ := log (sin x)

lemma logSin_mix {x y r s : ℝ} (hx : 0<x) (hx' : x<π) (hy : 0<y) (hy' : y<π)
    (hr : 0<r) (hs : 0<s) (hrs : r+s=1) :
    r*logSin x+s*logSin y ≤ logSin (r*x+s*y) := by
  have psx := Real.sin_pos_of_pos_of_lt_pi hx hx'
  have psy := Real.sin_pos_of_pos_of_lt_pi hy hy'
  have hsin := strictConcaveOn_sin_Icc.concaveOn.2
    (show x∈Icc 0 π from ⟨hx.le,hx'.le⟩)
    (show y∈Icc 0 π from ⟨hy.le,hy'.le⟩) hr.le hs.le hrs
  simp only [smul_eq_mul] at hsin
  have hlog := strictConcaveOn_log_Ioi.concaveOn.2
    (show sin x ∈ Ioi 0 from psx) (show sin y ∈ Ioi 0 from psy) hr.le hs.le hrs
  simp only [smul_eq_mul] at hlog
  exact hlog.trans (Real.log_le_log (by positivity) hsin)

lemma logSin_triple {x y z : ℝ} (hx : 0<x) (hx' : x<π) (hy : 0<y) (hy' : y<π)
    (hz : 0<z) (hz' : z<π) :
    logSin x+logSin y+logSin z ≤ 3*logSin ((x+y+z)/3) := by
  have h1 := logSin_mix hx hx' hy hy'
    (show 0<(1/2:ℝ) by norm_num) (show 0<(1/2:ℝ) by norm_num) (by norm_num)
  rw [show (1/2:ℝ)*x+(1/2:ℝ)*y = (x+y)/2 by ring] at h1
  have h2 := logSin_mix (show 0<(x+y)/2 by linarith) (show (x+y)/2<π by linarith)
    hz hz' (show 0<(2/3:ℝ) by norm_num) (show 0<(1/3:ℝ) by norm_num) (by norm_num)
  rw [show (2/3:ℝ)*((x+y)/2)+(1/3:ℝ)*z = (x+y+z)/3 by ring] at h2
  linarith

def Cost (a b c α β γ : ℝ) : ℝ :=
  logSin (a-α)+logSin (b-β)+logSin (c-γ)

lemma log_denom {a b c α β γ : ℝ}
    (hA : 0<a-α) (hA' : a-α<π) (hB : 0<b-β) (hB' : b-β<π)
    (hC : 0<c-γ) (hC' : c-γ<π) :
    log (Denom a b c α β γ) = Cost a b c α β γ := by
  have pA := Real.sin_pos_of_pos_of_lt_pi hA hA'
  have pB := Real.sin_pos_of_pos_of_lt_pi hB hB'
  have pC := Real.sin_pos_of_pos_of_lt_pi hC hC'
  unfold Denom Cost logSin
  rw [Real.log_mul (mul_ne_zero pA.ne' pB.ne') pC.ne', Real.log_mul pA.ne' pB.ne']

lemma column_jensen {a b c α : ℝ} (ht : Triangle a b c) (hα : 0≤α)
    (haα : α<a) (hbα : α<b) (hcα : α<c) :
    logSin (a-α)+logSin (b-α)+logSin (c-α) ≤ 3*logSin (q-α) := by
  rcases angle_ranges ht with ⟨ha,ha',hb,hb',hc,hc'⟩
  have hh := logSin_triple (show 0<a-α by linarith) (show a-α<π by linarith)
    (show 0<b-α by linarith) (show b-α<π by linarith)
    (show 0<c-α by linarith) (show c-α<π by linarith)
  have he : (a-α+(b-α)+(c-α))/3=q-α := by
    unfold q
    linarith [ht.2.2.2]
  simpa only [he] using hh

lemma denom_from_cost {a b c α β γ : ℝ} (ht : Triangle a b c)
    (hα0 : 0≤α) (hβ0 : 0≤β) (hγ0 : 0≤γ)
    (hα : α<a) (hβ : β<b) (hγ : γ<c)
    (hqα : α<q) (hqβ : β<q) (hqγ : γ<q)
    (h : Cost a b c α β γ ≤ Cost q q q α β γ) :
    Denom a b c α β γ ≤ Denom q q q α β γ := by
  rcases angle_ranges ht with ⟨ha,ha',hb,hb',hc,hc'⟩
  have hq : q<π := by unfold q; linarith [Real.pi_pos]
  have pA := Real.sin_pos_of_pos_of_lt_pi (show 0<a-α by linarith) (show a-α<π by linarith)
  have pB := Real.sin_pos_of_pos_of_lt_pi (show 0<b-β by linarith) (show b-β<π by linarith)
  have pC := Real.sin_pos_of_pos_of_lt_pi (show 0<c-γ by linarith) (show c-γ<π by linarith)
  have pqA := Real.sin_pos_of_pos_of_lt_pi (show 0<q-α by linarith) (show q-α<π by linarith)
  have pqB := Real.sin_pos_of_pos_of_lt_pi (show 0<q-β by linarith) (show q-β<π by linarith)
  have pqC := Real.sin_pos_of_pos_of_lt_pi (show 0<q-γ by linarith) (show q-γ<π by linarith)
  apply (Real.log_le_log_iff (by unfold Denom; positivity) (by unfold Denom; positivity)).mp
  rw [log_denom (by linarith : 0<a-α) (by linarith : a-α<π)
        (by linarith : 0<b-β) (by linarith : b-β<π) (by linarith : 0<c-γ) (by linarith : c-γ<π),
      log_denom (by linarith : 0<q-α) (by linarith : q-α<π)
        (by linarith : 0<q-β) (by linarith : q-β<π) (by linarith : 0<q-γ) (by linarith : q-γ<π)]
  exact h

lemma universal_of_criterion {α β γ : ℝ} (hα0 : 0≤α) (hβ0 : 0≤β) (hγ0 : 0≤γ)
    (h : Criterion α β γ) : Universal α β γ := by
  intro a b c ht
  by_cases hspan : (a≤α ∨ a≤β ∨ a≤γ) ∨ (b≤α ∨ b≤β ∨ b≤γ) ∨ (c≤α ∨ c≤β ∨ c≤γ)
  · exact works_span ht hspan
  · push_neg at hspan
    rcases hspan with ⟨⟨hαa,hβa,hγa⟩,⟨hαb,hβb,hγb⟩,⟨hαc,hβc,hγc⟩⟩
    have hαq : α<q := by unfold q; linarith [ht.2.2.2]
    have hβq : β<q := by unfold q; linarith [ht.2.2.2]
    have hγq : γ<q := by unfold q; linarith [ht.2.2.2]
    have hD : Denom q q q α β γ ≤ Numer α β γ := by
      unfold Criterion at h
      rcases h with h|h|h|h
      · linarith
      · linarith
      · linarith
      · exact h.2.2.2
    have jα := column_jensen ht hα0 hαa hαb hαc
    have jβ := column_jensen ht hβ0 hβa hβb hβc
    have jγ := column_jensen ht hγ0 hγa hγb hγc
    have hs : Cost a b c α β γ + Cost a b c β γ α + Cost a b c γ α β ≤
        3*Cost q q q α β γ := by
      dsimp [Cost]
      linarith
    by_cases h1 : Cost a b c α β γ ≤ Cost q q q α β γ
    · apply Or.inl
      apply (fixed_small_iff ht hα0 hβ0 hγ0 hαa hβb hγc).mpr
      exact (denom_from_cost ht hα0 hβ0 hγ0 hαa hβb hγc hαq hβq hγq h1).trans hD
    · by_cases h2 : Cost a b c β γ α ≤ Cost q q q α β γ
      · apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inl
        apply (fixed_small_iff ht hβ0 hγ0 hα0 hβa hγb hαc).mpr
        have h2' : Cost a b c β γ α ≤ Cost q q q β γ α := by
          unfold Cost at *
          linarith
        have hh := (denom_from_cost ht hβ0 hγ0 hα0 hβa hγb hαc hβq hγq hαq h2')
        have hd : Denom q q q β γ α ≤ Numer β γ α := by
          convert hD using 1 <;> simp only [Denom, Numer] <;> ring
        exact hh.trans hd
      · have h3 : Cost a b c γ α β ≤ Cost q q q γ α β := by
          unfold Cost at *
          linarith
        apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inl
        apply (fixed_small_iff ht hγ0 hα0 hβ0 hγa hαb hβc).mpr
        have hh := denom_from_cost ht hγ0 hα0 hβ0 hγa hαb hβc hγq hαq hβq h3
        have hd : Denom q q q γ α β ≤ Numer γ α β := by
          convert hD using 1 <;> simp only [Denom, Numer] <;> ring
        exact hh.trans hd

theorem universal_iff_equilateral {α β γ : ℝ} (hα : 0≤α) (hβ : 0≤β) (hγ : 0≤γ) :
    Universal α β γ ↔ Works q q q α β γ := by
  constructor
  · intro h
    exact h q q q equilateral
  · intro h
    exact universal_of_criterion hα hβ hγ ((equilateral_iff hα hβ hγ).mp h)

theorem universal_iff_sine_criterion {α β γ : ℝ} (hα : 0≤α) (hβ : 0≤β) (hγ : 0≤γ) :
    Universal α β γ ↔ Criterion α β γ :=
  (universal_iff_equilateral hα hβ hγ).trans (equilateral_iff hα hβ hγ)


theorem sufficient_total {α β γ : ℝ} (hα : 0≤α) (hβ : 0≤β) (hγ : 0≤γ)
    (hs : 2*q≤α+β+γ) : Universal α β γ := by
  apply universal_of_criterion hα hβ hγ
  unfold Criterion
  by_cases h : q≤α ∨ q≤β ∨ q≤γ
  · tauto
  · push_neg at h
    rcases h with ⟨ha,hb,hc⟩
    refine Or.inr (Or.inr (Or.inr ⟨ha,hb,hc,?_⟩))
    have qpos : 0<q := by unfold q; positivity
    have qhalf : q≤π/2 := by unfold q; linarith [Real.pi_pos]
    have h1 := Real.sin_le_sin_of_le_of_le_pi_div_two
      (show -(π/2)≤q-α by linarith [Real.pi_pos]) (show β≤π/2 by linarith)
      (show q-α≤β by linarith)
    have h2 := Real.sin_le_sin_of_le_of_le_pi_div_two
      (show -(π/2)≤q-β by linarith [Real.pi_pos]) (show γ≤π/2 by linarith)
      (show q-β≤γ by linarith)
    have h3 := Real.sin_le_sin_of_le_of_le_pi_div_two
      (show -(π/2)≤q-γ by linarith [Real.pi_pos]) (show α≤π/2 by linarith)
      (show q-γ≤α by linarith)
    have d1 := Real.sin_nonneg_of_nonneg_of_le_pi (show 0≤q-α by linarith)
      (show q-α≤π by linarith [Real.pi_pos])
    have d2 := Real.sin_nonneg_of_nonneg_of_le_pi (show 0≤q-β by linarith)
      (show q-β≤π by linarith [Real.pi_pos])
    have d3 := Real.sin_nonneg_of_nonneg_of_le_pi (show 0≤q-γ by linarith)
      (show q-γ≤π by linarith [Real.pi_pos])
    have a1 := Real.sin_nonneg_of_nonneg_of_le_pi hα (by linarith [Real.pi_pos] : α≤π)
    have a2 := Real.sin_nonneg_of_nonneg_of_le_pi hβ (by linarith [Real.pi_pos] : β≤π)
    have a3 := Real.sin_nonneg_of_nonneg_of_le_pi hγ (by linarith [Real.pi_pos] : γ≤π)
    unfold Denom Numer
    calc
      sin (q-α)*sin (q-β)*sin (q-γ) ≤ sin β*sin γ*sin α :=
        mul_le_mul (mul_le_mul h1 h2 d2 a2) h3 d3 (mul_nonneg a2 a3)
      _ = sin α*sin β*sin γ := by ring

theorem sharp_positive_counterexample (s : ℝ) (hs : 0<s) (hst : s<2*q) :
    ∃ α β γ : ℝ, 0<α ∧ 0<β ∧ 0<γ ∧ α+β+γ=s ∧ ¬ Universal α β γ := by
  have qp : 0<q := by unfold q; positivity
  have qπ : q<π := by unfold q; linarith [Real.pi_pos]
  have qhalf : q≤π/2 := by unfold q; linarith [Real.pi_pos]
  let m := sin (q-s/2)
  let c := m*m*sin (q/2)
  have mp : 0<m := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have sp := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0<q/2) (by linarith : q/2<π)
  have cp : 0<c := by dsimp [c]; positivity
  let ε := min (s/2) (min (q/2) (c/2))
  have ep : 0<ε := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have es : ε≤s/2 := min_le_left _ _
  have eqh : ε≤q/2 := (min_le_right _ _).trans (min_le_left _ _)
  have ech : ε≤c/2 := (min_le_right _ _).trans (min_le_right _ _)
  let u := (s-ε)/2
  have up : 0<u := by dsimp [u]; linarith
  have uq : u<q := by dsimp [u]; linarith
  have εq : ε<q := by linarith
  refine ⟨u,u,ε,up,up,ep,by dsimp [u]; ring,?_⟩
  have nu := Real.sin_nonneg_of_nonneg_of_le_pi up.le (by linarith : u≤π)
  have ne := Real.sin_nonneg_of_nonneg_of_le_pi ep.le (by linarith : ε≤π)
  have du := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : 0≤q-u) (by linarith : q-u≤π)
  have de := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : 0≤q-ε) (by linarith : q-ε≤π)
  have hl : Numer u u ε ≤ ε := by
    unfold Numer
    calc
      sin u * sin u * sin ε ≤ 1*1*sin ε :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul (Real.sin_le_one u) (Real.sin_le_one u) nu (by norm_num)) ne
      _ = sin ε := by ring
      _ ≤ ε := Real.sin_le ep.le
  have hm : m≤sin (q-u) := by
    apply Real.sin_le_sin_of_le_of_le_pi_div_two
    · linarith [Real.pi_pos]
    · linarith
    · dsimp [u]; linarith
  have hsp : sin (q/2) ≤ sin (q-ε) := by
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
      (by linarith) (by linarith)
  have hr : c≤Denom q q q u u ε := by
    unfold Denom c
    exact mul_le_mul (mul_le_mul hm hm mp.le du) hsp sp.le (mul_nonneg du du)
  intro huu
  have hcrit := (universal_iff_sine_criterion up.le up.le ep.le).mp huu
  unfold Criterion at hcrit
  rcases hcrit with h|h|h|h
  · linarith
  · linarith
  · linarith
  · linarith [h.2.2.2]

theorem zero_apertures_fail : ¬ Universal 0 0 0 := by
  intro h
  have hh := (universal_iff_sine_criterion (le_refl 0) (le_refl 0) (le_refl 0)).mp h
  unfold Criterion at hh
  have qp : 0<q := by unfold q; positivity
  rcases hh with h|h|h|h
  · linarith
  · linarith
  · linarith
  · have hh := h.2.2.2
    simp only [Denom,Numer,sub_zero,sin_zero,zero_mul] at hh
    have hp : 0<sin q*sin q*sin q := by positivity [sin_q_pos]
    exact (not_le_of_gt hp) hh

def Guarantees (s : ℝ) : Prop :=
  ∀ α β γ : ℝ, 0≤α → 0≤β → 0≤γ → s≤α+β+γ → Universal α β γ

theorem sharp_aperture_threshold (s : ℝ) : Guarantees s ↔ 2*q≤s := by
  constructor
  · intro h
    by_contra! hlt
    by_cases hs : 0<s
    · obtain ⟨α,β,γ,hα,hβ,hγ,he,hfail⟩ := sharp_positive_counterexample s hs hlt
      exact hfail (h α β γ hα.le hβ.le hγ.le he.ge)
    · apply zero_apertures_fail
      apply h 0 0 0 (le_refl _) (le_refl _) (le_refl _)
      linarith
  · intro h α β γ ha hb hc hs
    exact sufficient_total ha hb hc (h.trans hs)

lemma swap_identity (a b x y : ℝ) :
  sin (a-x)*sin (b-y)-sin (a-y)*sin (b-x) = sin (b-a)*sin (y-x) := by
  simp only [Real.sin_sub]
  ring

lemma swap_le {a b x y : ℝ} (hab : a≤b) (hxy : x≤y)
    (habπ : b-a≤π) (hxyπ : y-x≤π) :
    sin (a-y)*sin (b-x) ≤ sin (a-x)*sin (b-y) := by
  have h1 := Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hab) habπ
  have h2 := Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hxy) hxyπ
  have he := swap_identity a b x y
  nlinarith [mul_nonneg h1 h2]

theorem optimal_reverse_assignment {a b c α β γ : ℝ} (ht : Triangle a b c)
    (hab : a≤b) (hbc : b≤c) (hγ0 : 0≤γ) (hγβ : γ≤β) (hβα : β≤α) :
    Works a b c α β γ ↔ FixedCover a b c α β γ := by
  constructor
  · intro hw
    by_cases hspan : a≤α
    · exact fixed_spanA ht hspan
    · have hαa : α<a := lt_of_not_ge hspan
      have hβ0 := hγ0.trans hγβ
      have hα0 := hβ0.trans hβα
      rcases angle_ranges ht with ⟨ha,ha',hb,hb',hc,hc'⟩
      have hβa : β<a := lt_of_le_of_lt hβα hαa
      have hγa : γ<a := lt_of_le_of_lt hγβ hβa
      have hαb : α<b := lt_of_lt_of_le hαa hab
      have hβb : β<b := lt_of_lt_of_le hβa hab
      have hγb : γ<b := lt_of_lt_of_le hγa hab
      have hαc : α<c := lt_of_lt_of_le hαb hbc
      have hβc : β<c := lt_of_lt_of_le hβb hbc
      have hγc : γ<c := lt_of_lt_of_le hγb hbc
      have nna (x : ℝ) (hx : 0≤x) (hx' : x<a) : 0≤sin (a-x) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      have nnb (x : ℝ) (hx : 0≤x) (hx' : x<b) : 0≤sin (b-x) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      have nnc (x : ℝ) (hx : 0≤x) (hx' : x<c) : 0≤sin (c-x) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      have d12 : Denom a b c α β γ ≤ Denom a b c α γ β := by
        have h := swap_le hbc hγβ (by linarith) (by linarith : β-γ≤π)
        unfold Denom
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left h (nna α hα0 hαa)
      have d13 : Denom a b c α β γ ≤ Denom a b c β α γ := by
        have h := swap_le hab hβα (by linarith) (by linarith : α-β≤π)
        unfold Denom
        exact mul_le_mul_of_nonneg_right h (nnc γ hγ0 hγc)
      have d34 : Denom a b c β α γ ≤ Denom a b c β γ α := by
        have h := swap_le hbc (hγβ.trans hβα) (by linarith) (by linarith : α-γ≤π)
        unfold Denom
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left h (nna β hβ0 hβa)
      have d25 : Denom a b c α γ β ≤ Denom a b c γ α β := by
        have h := swap_le hab (hγβ.trans hβα) (by linarith) (by linarith : α-γ≤π)
        unfold Denom
        exact mul_le_mul_of_nonneg_right h (nnc β hβ0 hβc)
      have d46 : Denom a b c β γ α ≤ Denom a b c γ β α := by
        have h := swap_le hab hγβ (by linarith) (by linarith : β-γ≤π)
        unfold Denom
        exact mul_le_mul_of_nonneg_right h (nnc α hα0 hαc)
      apply (fixed_small_iff ht hα0 hβ0 hγ0 hαa hβb hγc).mpr
      unfold Works at hw
      rcases hw with h|h|h|h|h|h
      · exact (fixed_small_iff ht hα0 hβ0 hγ0 hαa hβb hγc).mp h
      · have hh := (fixed_small_iff ht hα0 hγ0 hβ0 hαa hγb hβc).mp h
        have h' : Numer α γ β = Numer α β γ := by unfold Numer; ring
        exact d12.trans (h' ▸ hh)
      · have hh := (fixed_small_iff ht hβ0 hα0 hγ0 hβa hαb hγc).mp h
        have h' : Numer β α γ = Numer α β γ := by unfold Numer; ring
        exact d13.trans (h' ▸ hh)
      · have hh := (fixed_small_iff ht hβ0 hγ0 hα0 hβa hγb hαc).mp h
        have h' : Numer β γ α = Numer α β γ := by unfold Numer; ring
        exact d13.trans (d34.trans (h' ▸ hh))
      · have hh := (fixed_small_iff ht hγ0 hα0 hβ0 hγa hαb hβc).mp h
        have h' : Numer γ α β = Numer α β γ := by unfold Numer; ring
        exact d12.trans (d25.trans (h' ▸ hh))
      · have hh := (fixed_small_iff ht hγ0 hβ0 hα0 hγa hβb hαc).mp h
        have h' : Numer γ β α = Numer α β γ := by unfold Numer; ring
        exact d13.trans (d34.trans (d46.trans (h' ▸ hh)))
  · intro h
    exact Or.inl h

theorem source_equal_aperture {a b c : ℝ} (ht : Triangle a b c) :
    Works a b c (π/6) (π/6) (π/6) := by
  have h : q-π/6=π/6 := by unfold q; ring
  have hq : π/6<q := by unfold q; linarith [Real.pi_pos]
  apply universal_of_criterion (by positivity) (by positivity) (by positivity) ?_ a b c ht
  exact Or.inr (Or.inr (Or.inr ⟨hq,hq,hq,by simp [Denom,Numer,h]⟩))


-- The rescaled barycentric ray really is the Euclidean vector
-- x*(1,0) + y*(cos a,sin a) in the incident-side frame.
lemma ray_iff_vector {a x y t : ℝ} (ha : 0<a) (ha' : a<π)
    (hx : 0≤x) (hy : 0≤y) :
    Ray a x y t ↔
      0≤t ∧ t≤a ∧ ∃ r : ℝ, 0≤r ∧
        x+y*cos a = r*cos t ∧ y*sin a = r*sin t := by
  constructor
  · intro h
    rcases h with ⟨ht0,hta,hte⟩
    let U := x+y*cos a
    let V := y*sin a
    let r := U*cos t+V*sin t
    have det : U*sin t=V*cos t := by
      dsimp [U,V]
      rw [Real.sin_sub] at hte
      linear_combination hte
    have hcos : r*cos t=U := by
      dsimp [r]
      linear_combination U * (Real.sin_sq_add_cos_sq t) - sin t * det
    have hsin : r*sin t=V := by
      dsimp [r]
      linear_combination V * (Real.sin_sq_add_cos_sq t) + cos t * det
    have r0 : 0≤r := by
      by_cases hY : y=0
      · by_cases hX : x=0
        · simp [r,U,V,hX,hY]
        · have hx' : 0<x := lt_of_le_of_ne hx (Ne.symm hX)
          have hh : Ray a x 0 t := by simpa [hY] using (show Ray a x y t from ⟨ht0,hta,hte⟩)
          have ht := (ray_cmp ha ha' hx (le_refl 0) (by simpa using hx') hh (le_refl 0) ha.le).mpr (by simp)
          have ht' : t=0 := by linarith
          simp [r,U,V,hY,ht',hx]
      · have hy' : 0<y := lt_of_le_of_ne hy (Ne.symm hY)
        have hV : 0<V := by dsimp [V]; exact mul_pos hy' (Real.sin_pos_of_pos_of_lt_pi ha ha')
        have hst := Real.sin_nonneg_of_nonneg_of_le_pi ht0 (hta.trans ha'.le)
        by_contra! hneg
        have hprod := mul_nonpos_of_nonpos_of_nonneg hneg.le hst
        linarith
    exact ⟨ht0,hta,r,r0,hcos.symm,hsin.symm⟩
  · rintro ⟨ht0,hta,r,hr,hu,hv⟩
    refine ⟨ht0,hta,?_⟩
    rw [Real.sin_sub]
    linear_combination (sin t)*hu - (cos t)*hv

-- Physical contiguous sectors may wrap around angle 2π. This relation includes
-- every circular orientation rather than assuming an orientation along a side.
def WrappedLit (a α L x y : ℝ) : Prop :=
  (x=0 ∧ y=0) ∨ ∃ t, Ray a x y t ∧ ∃ k : ℤ,
    L+2*π*(k:ℝ)≤t ∧ t≤L+α+2*π*(k:ℝ)

def VectorLit (a α L x y : ℝ) : Prop :=
  (x=0 ∧ y=0) ∨ ∃ t r : ℝ, 0≤t ∧ t≤a ∧ 0≤r ∧
    x+y*cos a=r*cos t ∧ y*sin a=r*sin t ∧ ∃ k : ℤ,
    L+2*π*(k:ℝ)≤t ∧ t≤L+α+2*π*(k:ℝ)

lemma wrapped_iff_vector_lit {a α L x y : ℝ} (ha : 0<a) (ha' : a<π) (hx : 0≤x) (hy : 0≤y) :
    WrappedLit a α L x y ↔ VectorLit a α L x y := by
  constructor
  · rintro (hh|⟨t,ht,hw⟩)
    · exact Or.inl hh
    · obtain ⟨ht0,hta,r,hr,hu,hv⟩ := (ray_iff_vector ha ha' hx hy).mp ht
      exact Or.inr ⟨t,r,ht0,hta,hr,hu,hv,hw⟩
  · rintro (hh|⟨t,r,ht0,hta,hr,hu,hv,hw⟩)
    · exact Or.inl hh
    · exact Or.inr ⟨t,(ray_iff_vector ha ha' hx hy).mpr ⟨ht0,hta,r,hr,hu,hv⟩,hw⟩

lemma lit_to_wrapped {a α L x y : ℝ} : Lit a α L x y → WrappedLit a α L x y := by
  rintro (h|⟨t,ht,hl,hr⟩)
  · exact Or.inl h
  · exact Or.inr ⟨t,ht,0,by simpa using hl,by simpa using hr⟩

lemma unique_active_shift {a α L t u : ℝ} {k l : ℤ}
    (ha : a<π) (hα : α<a)
    (ht0 : 0≤t) (hta : t≤a) (hu0 : 0≤u) (hua : u≤a)
    (htl : L+2*π*(k:ℝ)≤t) (htr : t≤L+α+2*π*(k:ℝ))
    (hul : L+2*π*(l:ℝ)≤u) (hur : u≤L+α+2*π*(l:ℝ)) :
    k=l := by
  by_contra hk
  rcases lt_or_gt_of_ne hk with hh|hh
  · have hh' : (k:ℝ)+1≤(l:ℝ) := by exact_mod_cast (Int.add_one_le_iff.mpr hh)
    have hmul := mul_le_mul_of_nonneg_left hh' (show 0≤2*π by positivity)
    nlinarith
  · have hh' : (l:ℝ)+1≤(k:ℝ) := by exact_mod_cast (Int.add_one_le_iff.mpr hh)
    have hmul := mul_le_mul_of_nonneg_left hh' (show 0≤2*π by positivity)
    nlinarith

lemma unwrap_small {a α L : ℝ} (ha : a<π) (hα : α<a) :
    ∃ L' : ℝ, ∀ x y : ℝ, WrappedLit a α L x y ↔ Lit a α L' x y := by
  by_cases hactive : ∃ t : ℝ, 0≤t ∧ t≤a ∧ ∃ k : ℤ,
      L+2*π*(k:ℝ)≤t ∧ t≤L+α+2*π*(k:ℝ)
  · obtain ⟨u,hu0,hua,l,hul,hur⟩ := hactive
    refine ⟨L+2*π*(l:ℝ),?_⟩
    intro x y
    constructor
    · rintro (hh|⟨t,ht,k,htl,htr⟩)
      · exact Or.inl hh
      · have he := unique_active_shift ha hα ht.1 ht.2.1 hu0 hua htl htr hul hur
        subst k
        exact Or.inr ⟨t,ht,htl,by linarith⟩
    · rintro (hh|⟨t,ht,hl,hr⟩)
      · exact Or.inl hh
      · exact Or.inr ⟨t,ht,l,hl,by linarith⟩
  · refine ⟨a+1,?_⟩
    intro x y
    constructor
    · rintro (hh|⟨t,ht,k,hl,hr⟩)
      · exact Or.inl hh
      · exact False.elim (hactive ⟨t,ht.1,ht.2.1,k,hl,hr⟩)
    · rintro (hh|⟨t,ht,hl,hr⟩)
      · exact Or.inl hh
      · exfalso; linarith [ht.2.1]

def PhysicalFixedCover (a b c α β γ : ℝ) : Prop :=
  ∃ A B C : ℝ, ∀ x y z : ℝ, 0≤x → 0≤y → 0≤z → 0<x+y+z →
      VectorLit a α A y z ∨ VectorLit b β B z x ∨ VectorLit c γ C x y

lemma physical_fixed_iff {a b c α β γ : ℝ} (ht : Triangle a b c) :
    PhysicalFixedCover a b c α β γ ↔ FixedCover a b c α β γ := by
  rcases angle_ranges ht with ⟨ha,ha',hb,hb',hc,hc'⟩
  constructor
  · rintro ⟨A,B,C,hcov⟩
    by_cases hA : a≤α
    · exact fixed_spanA ht hA
    by_cases hB : b≤β
    · exact fixed_spanB ht hB
    by_cases hC : c≤γ
    · exact fixed_spanC ht hC
    obtain ⟨A',hA'⟩ := unwrap_small (L:=A) ha' (lt_of_not_ge hA)
    obtain ⟨B',hB'⟩ := unwrap_small (L:=B) hb' (lt_of_not_ge hB)
    obtain ⟨C',hC'⟩ := unwrap_small (L:=C) hc' (lt_of_not_ge hC)
    refine ⟨A',B',C',?_⟩
    intro x y z hx hy hz hsum
    rcases hcov x y z hx hy hz hsum with h1|h2
    · exact Or.inl ((hA' y z).mp ((wrapped_iff_vector_lit ha ha' hy hz).mpr h1))
    · rcases h2 with h2|h3
      · exact Or.inr (Or.inl ((hB' z x).mp ((wrapped_iff_vector_lit hb hb' hz hx).mpr h2)))
      · exact Or.inr (Or.inr ((hC' x y).mp ((wrapped_iff_vector_lit hc hc' hx hy).mpr h3)))
  · rintro ⟨A,B,C,hcov⟩
    refine ⟨A,B,C,?_⟩
    intro x y z hx hy hz hsum
    rcases hcov x y z hx hy hz hsum with h1|h2
    · exact Or.inl ((wrapped_iff_vector_lit ha ha' hy hz).mp (lit_to_wrapped h1))
    · rcases h2 with h2|h3
      · exact Or.inr (Or.inl ((wrapped_iff_vector_lit hb hb' hz hx).mp (lit_to_wrapped h2)))
      · exact Or.inr (Or.inr ((wrapped_iff_vector_lit hc hc' hx hy).mp (lit_to_wrapped h3)))

def PhysicalWorks (a b c α β γ : ℝ) : Prop :=
  PhysicalFixedCover a b c α β γ ∨ PhysicalFixedCover a b c α γ β ∨
  PhysicalFixedCover a b c β α γ ∨ PhysicalFixedCover a b c β γ α ∨
  PhysicalFixedCover a b c γ α β ∨ PhysicalFixedCover a b c γ β α

lemma physical_works_iff {a b c α β γ : ℝ} (ht : Triangle a b c) :
    PhysicalWorks a b c α β γ ↔ Works a b c α β γ := by
  simp only [PhysicalWorks,Works,physical_fixed_iff ht]

def PhysicalUniversal (α β γ : ℝ) : Prop :=
  ∀ a b c, Triangle a b c → PhysicalWorks a b c α β γ

lemma physical_universal_iff {α β γ : ℝ} :
    PhysicalUniversal α β γ ↔ Universal α β γ := by
  constructor <;> intro h a b c ht
  · exact (physical_works_iff ht).mp (h a b c ht)
  · exact (physical_works_iff ht).mpr (h a b c ht)

theorem physical_equilateral_criterion {α β γ : ℝ} (ha : 0≤α) (hb : 0≤β) (hc : 0≤γ) :
    PhysicalWorks q q q α β γ ↔ Criterion α β γ :=
  (physical_works_iff equilateral).trans (equilateral_iff ha hb hc)

theorem physical_universal_criterion {α β γ : ℝ} (ha : 0≤α) (hb : 0≤β) (hc : 0≤γ) :
    PhysicalUniversal α β γ ↔ Criterion α β γ :=
  physical_universal_iff.trans (universal_iff_sine_criterion ha hb hc)

theorem physical_universal_equilateral {α β γ : ℝ} (ha : 0≤α) (hb : 0≤β) (hc : 0≤γ) :
    PhysicalUniversal α β γ ↔ PhysicalWorks q q q α β γ :=
  physical_universal_iff.trans ((universal_iff_equilateral ha hb hc).trans
    (physical_works_iff equilateral).symm)

theorem physical_total_aperture {α β γ : ℝ} (ha : 0≤α) (hb : 0≤β) (hc : 0≤γ)
    (hs : 2*q≤α+β+γ) : PhysicalUniversal α β γ :=
  physical_universal_iff.mpr (sufficient_total ha hb hc hs)

theorem physical_sharp_threshold (s : ℝ) :
  (∀ α β γ : ℝ, 0≤α → 0≤β → 0≤γ → s≤α+β+γ → PhysicalUniversal α β γ) ↔ 2*q≤s := by
  simpa only [physical_universal_iff, Guarantees] using sharp_aperture_threshold s

theorem physical_positive_counterexample (s : ℝ) (hs : 0<s) (hst : s<2*q) :
    ∃ α β γ : ℝ, 0<α ∧ 0<β ∧ 0<γ ∧ α+β+γ=s ∧ ¬ PhysicalWorks q q q α β γ := by
  obtain ⟨α,β,γ,ha,hb,hc,he,hN⟩ := sharp_positive_counterexample s hs hst
  refine ⟨α,β,γ,ha,hb,hc,he,?_⟩
  intro h
  exact hN ((universal_iff_equilateral ha.le hb.le hc.le).mpr ((physical_works_iff equilateral).mp h))

theorem physical_optimal_reverse {a b c α β γ : ℝ} (ht : Triangle a b c)
    (hab : a≤b) (hbc : b≤c) (hγ0 : 0≤γ) (hγβ : γ≤β) (hβα : β≤α) :
    PhysicalWorks a b c α β γ ↔ PhysicalFixedCover a b c α β γ :=
  (physical_works_iff ht).trans ((optimal_reverse_assignment ht hab hbc hγ0 hγβ hβα).trans
    (physical_fixed_iff ht).symm)


-- Full plane geometry: a sector is defined without clipping its angular
-- interval or imposing an artificial side orientation.
abbrev Pt := ℝ × ℝ
def zeroPt : Pt := (0,0)
def addPt (p q : Pt) : Pt := (p.1+q.1,p.2+q.2)
def subPt (p q : Pt) : Pt := (p.1-q.1,p.2-q.2)
def scalePt (r : ℝ) (p : Pt) : Pt := (r*p.1,r*p.2)
def rotatePt (θ : ℝ) (p : Pt) : Pt :=
  (p.1*cos θ-p.2*sin θ,p.1*sin θ+p.2*cos θ)
def flipPt (p : Pt) : Pt := (p.1,-p.2)

def Sector (α L : ℝ) (p : Pt) : Prop :=
  p=zeroPt ∨ ∃ t r : ℝ, 0≤r ∧ L≤t ∧ t≤L+α ∧
    p.1=r*cos t ∧ p.2=r*sin t

lemma sector_scale_forward {α L r : ℝ} {p : Pt} (hr : 0≤r) :
    Sector α L p → Sector α L (scalePt r p) := by
  rintro (hp|⟨t,s,hs,hl,hh,hx,hy⟩)
  · exact Or.inl (by simp [hp,scalePt,zeroPt])
  · exact Or.inr ⟨t,r*s,mul_nonneg hr hs,hl,hh,by simp [scalePt,hx,mul_assoc],
      by simp [scalePt,hy,mul_assoc]⟩

lemma sector_scale_iff {α L r : ℝ} {p : Pt} (hr : 0<r) :
    Sector α L (scalePt r p) ↔ Sector α L p := by
  constructor
  · intro h
    have hh := sector_scale_forward (r:=r⁻¹) (inv_nonneg.mpr hr.le) h
    have he : scalePt r⁻¹ (scalePt r p)=p := by
      apply Prod.ext <;> simp [scalePt,←mul_assoc,hr.ne']
    simpa only [he] using hh
  · exact sector_scale_forward hr.le

lemma sector_rotate_forward {α L θ : ℝ} {p : Pt} :
    Sector α L p → Sector α (L+θ) (rotatePt θ p) := by
  rintro (hp|⟨t,r,hr,hl,hh,hx,hy⟩)
  · exact Or.inl (by simp [hp,rotatePt,zeroPt])
  · refine Or.inr ⟨t+θ,r,hr,by linarith,by linarith,?_ ,?_⟩
    · simp [rotatePt,hx,hy,Real.cos_add]
      ring
    · simp [rotatePt,hx,hy,Real.sin_add]
      ring

lemma rotate_inverse (θ : ℝ) (p : Pt) :
    rotatePt (-θ) (rotatePt θ p)=p := by
  apply Prod.ext
  · dsimp [rotatePt]
    rw [Real.cos_neg,Real.sin_neg]
    linear_combination p.1*(Real.sin_sq_add_cos_sq θ)
  · dsimp [rotatePt]
    rw [Real.cos_neg,Real.sin_neg]
    linear_combination p.2*(Real.sin_sq_add_cos_sq θ)

lemma sector_rotate_iff {α L θ : ℝ} {p : Pt} :
    Sector α (L+θ) (rotatePt θ p) ↔ Sector α L p := by
  constructor
  · intro h
    have hh := sector_rotate_forward (θ:=-θ) h
    simpa only [rotate_inverse, add_neg_cancel_right] using hh
  · exact sector_rotate_forward

lemma sector_flip_forward {α L : ℝ} {p : Pt} :
    Sector α L p → Sector α (-L-α) (flipPt p) := by
  rintro (hp|⟨t,r,hr,hl,hh,hx,hy⟩)
  · exact Or.inl (by simp [flipPt,hp,zeroPt])
  · exact Or.inr ⟨-t,r,hr,by linarith,by linarith,
      by simp [flipPt,hx],by simp [flipPt,hy]⟩

lemma sector_flip_iff {α L : ℝ} {p : Pt} :
    Sector α (-L-α) (flipPt p) ↔ Sector α L p := by
  constructor
  · intro h
    have hh := sector_flip_forward h
    have he : -(-L-α)-α = L := by ring
    have hf : flipPt (flipPt p)=p := by simp [flipPt]
    simpa only [he,hf] using hh
  · exact sector_flip_forward

def incidentVector (a x y : ℝ) : Pt := (x+y*cos a,y*sin a)

lemma polar_radius_equal {r s t u : ℝ} (hr : 0≤r) (hs : 0≤s)
    (hx : r*cos t=s*cos u) (hy : r*sin t=s*sin u) : r=s := by
  have he1 : r^2=s^2 := by
    calc
      r^2 = (r*cos t)^2+(r*sin t)^2 := by
        linear_combination -r^2*(Real.sin_sq_add_cos_sq t)
      _ = (s*cos u)^2+(s*sin u)^2 := by rw [hx,hy]
      _ = s^2 := by linear_combination s^2*(Real.sin_sq_add_cos_sq u)
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp he1).elim id (fun h => by linarith)

lemma polar_angle_shift {r t u : ℝ} (hr : 0<r)
    (hx : r*cos t=r*cos u) (hy : r*sin t=r*sin u) :
    ∃ k : ℤ, (k:ℝ)*(2*π)=t-u := by
  have hcx : cos t=cos u := mul_left_cancel₀ hr.ne' hx
  have hsx : sin t=sin u := mul_left_cancel₀ hr.ne' hy
  apply (Real.cos_eq_one_iff _).mp
  rw [Real.cos_sub,hcx,hsx]
  nlinarith [Real.sin_sq_add_cos_sq u]

lemma incident_zero_iff {a x y : ℝ} (ha : 0<a) (ha' : a<π) :
    incidentVector a x y = zeroPt ↔ x=0 ∧ y=0 := by
  constructor
  · intro h
    have hy : y*sin a=0 := congrArg Prod.snd h
    have hy' := (mul_eq_zero.mp hy).resolve_right (Real.sin_pos_of_pos_of_lt_pi ha ha').ne'
    have hx : x+y*cos a=0 := congrArg Prod.fst h
    simp [hy'] at hx
    exact ⟨hx,hy'⟩
  · rintro ⟨rfl,rfl⟩
    simp [incidentVector,zeroPt]

lemma vector_lit_actual_sector {a α L x y : ℝ} (ha : 0<a) (ha' : a<π)
    (hx : 0≤x) (hy : 0≤y) :
    VectorLit a α L x y ↔ Sector α L (incidentVector a x y) := by
  constructor
  · rintro (h|⟨t,r,ht0,hta,hr,hx',hy',k,hl,hh⟩)
    · exact Or.inl ((incident_zero_iff ha ha').mpr h)
    · let u := t-(k:ℝ)*(2*π)
      have huC : cos u=cos t := by
        dsimp [u]
        simpa [sub_eq_add_neg, Int.cast_neg, neg_mul] using Real.cos_add_int_mul_two_pi t (-k)
      have huS : sin u=sin t := by
        dsimp [u]
        simpa [sub_eq_add_neg, Int.cast_neg, neg_mul] using Real.sin_add_int_mul_two_pi t (-k)
      exact Or.inr ⟨u,r,hr,by dsimp [u]; linarith,by dsimp [u]; linarith,
        by simpa [incidentVector,huC] using hx',by simpa [incidentVector,huS] using hy'⟩
  · rintro (h|⟨u,s,hs,hl,hh,hx',hy'⟩)
    · exact Or.inl ((incident_zero_iff ha ha').mp h)
    · by_cases hz : x=0 ∧ y=0
      · exact Or.inl hz
      obtain ⟨t,ht⟩ := ray_exists ha ha' hx hy
      obtain ⟨ht0,hta,r,hr,hX,hY⟩ := (ray_iff_vector ha ha' hx hy).mp ht
      have he : r=s := polar_radius_equal hr hs (hX.symm.trans hx') (hY.symm.trans hy')
      have hr' : 0<r := by
        by_contra! hnr
        have h0 : r=0 := by linarith
        have H : incidentVector a x y=zeroPt := by
          apply Prod.ext
          · simpa [incidentVector,zeroPt,h0] using hX
          · simpa [incidentVector,zeroPt,h0] using hY
        exact hz ((incident_zero_iff ha ha').mp H)
      obtain ⟨k,hk⟩ := polar_angle_shift hr'
        (hX.symm.trans (he.symm ▸ hx')) (hY.symm.trans (he.symm ▸ hy'))
      exact Or.inr ⟨t,r,ht0,hta,hr,hX,hY,k,by linarith,by linarith⟩

-- For a homogeneous barycentric point (u,v,w), the positive multiple of
-- its displacement from vertex P is v*(Q-P)+w*(R-P).
def vecAt (P Q R : Pt) (v w : ℝ) : Pt :=
  addPt (scalePt v (subPt Q P)) (scalePt w (subPt R P))

def GeoFixed (P Q R : Pt) (α β γ : ℝ) : Prop :=
  ∃ A B C : ℝ, ∀ x y z : ℝ, 0≤x → 0≤y → 0≤z → 0<x+y+z →
      Sector α A (vecAt P Q R y z) ∨
      Sector β B (vecAt Q R P z x) ∨
      Sector γ C (vecAt R P Q x y)

def GeoWorks (P Q R : Pt) (α β γ : ℝ) : Prop :=
  GeoFixed P Q R α β γ ∨ GeoFixed P Q R α γ β ∨
  GeoFixed P Q R β α γ ∨ GeoFixed P Q R β γ α ∨
  GeoFixed P Q R γ α β ∨ GeoFixed P Q R γ β α

def canonA : Pt := (0,0)
def canonB (c : ℝ) : Pt := (sin c,0)
def canonC (a b : ℝ) : Pt := (sin b*cos a,sin b*sin a)

lemma canon_trig {a b c : ℝ} (ht : Triangle a b c) :
    sin c=sin a*cos b+cos a*sin b ∧
    cos (a+c) = -cos b ∧ sin (a+c)=sin b := by
  have he1 : c=π-(a+b) := by linarith [ht.2.2.2]
  have he2 : a+c=π-b := by linarith [ht.2.2.2]
  exact ⟨by rw [he1,Real.sin_pi_sub,Real.sin_add],
    by rw [he2,Real.cos_pi_sub],by rw [he2,Real.sin_pi_sub]⟩

lemma canon_vecA (a b c x y z : ℝ) :
    vecAt canonA (canonB c) (canonC a b) (y*sin b) (z*sin c) =
      scalePt (sin b*sin c) (incidentVector a y z) := by
  apply Prod.ext <;> simp [vecAt,addPt,subPt,scalePt,canonA,canonB,canonC,incidentVector] <;> ring

lemma canon_vecB {a b c : ℝ} (ht : Triangle a b c) (x y z : ℝ) :
    vecAt (canonB c) (canonC a b) canonA (z*sin c) (x*sin a) =
      scalePt (sin a*sin c) (rotatePt (π-b) (incidentVector b z x)) := by
  have htr := (canon_trig ht).1
  apply Prod.ext
  · dsimp [vecAt,addPt,subPt,scalePt,canonA,canonB,canonC,incidentVector,rotatePt]
    rw [Real.cos_pi_sub,Real.sin_pi_sub,htr]
    linear_combination x*sin a*(sin a*cos b+cos a*sin b)*(Real.sin_sq_add_cos_sq b)
  · dsimp [vecAt,addPt,subPt,scalePt,canonA,canonB,canonC,incidentVector,rotatePt]
    rw [Real.cos_pi_sub,Real.sin_pi_sub]
    ring

lemma canon_vecC {a b c : ℝ} (ht : Triangle a b c) (x y z : ℝ) :
    vecAt (canonC a b) canonA (canonB c) (x*sin a) (y*sin b) =
      scalePt (sin a*sin b) (rotatePt (π+a) (incidentVector c x y)) := by
  rcases canon_trig ht with ⟨htr,hcos,hsin⟩
  have hc : cos a*cos c - sin a*sin c = -cos b := by rwa [←Real.cos_add]
  have hs : sin a*cos c + cos a*sin c = sin b := by rwa [←Real.sin_add]
  apply Prod.ext
  · dsimp [vecAt,addPt,subPt,scalePt,canonA,canonB,canonC,incidentVector,rotatePt]
    rw [show π+a=a+π by ring,Real.cos_add_pi,Real.sin_add_pi,htr]
    rw [htr] at hc
    linear_combination y*sin a*sin b*hc
  · dsimp [vecAt,addPt,subPt,scalePt,canonA,canonB,canonC,incidentVector,rotatePt]
    rw [show π+a=a+π by ring,Real.cos_add_pi,Real.sin_add_pi]
    linear_combination y*sin a*sin b*hs


lemma scale_sum_pos {x y z p q r : ℝ} (hx : 0≤x) (hy : 0≤y) (hz : 0≤z)
    (hs : 0<x+y+z) (hp : 0<p) (hq : 0<q) (hr : 0<r) :
    0<x*p+y*q+z*r := by
  have hon : 0<x ∨ 0<y ∨ 0<z := by
    by_contra! h
    linarith [h.1,h.2.1,h.2.2]
  rcases hon with h|h|h <;> positivity

lemma canonical_geo_fixed_iff {a b c α β γ : ℝ} (ht : Triangle a b c) :
    GeoFixed canonA (canonB c) (canonC a b) α β γ ↔ PhysicalFixedCover a b c α β γ := by
  rcases angle_ranges ht with ⟨ha,ha',hb,hb',hc,hc'⟩
  have sa := Real.sin_pos_of_pos_of_lt_pi ha ha'
  have sb := Real.sin_pos_of_pos_of_lt_pi hb hb'
  have sc := Real.sin_pos_of_pos_of_lt_pi hc hc'
  constructor
  · rintro ⟨A,B,C,hcov⟩
    refine ⟨A,B-(π-b),C-(π+a),?_⟩
    intro x y z hx hy hz hsum
    rcases hcov (x*sin a) (y*sin b) (z*sin c)
        (mul_nonneg hx sa.le) (mul_nonneg hy sb.le) (mul_nonneg hz sc.le)
        (scale_sum_pos hx hy hz hsum sa sb sc) with h1|h23
    · apply Or.inl
      apply (vector_lit_actual_sector ha ha' hy hz).mpr
      rw [canon_vecA a b c x y z] at h1
      exact (sector_scale_iff (mul_pos sb sc)).mp h1
    · rcases h23 with h2|h3
      · apply Or.inr; apply Or.inl
        apply (vector_lit_actual_sector hb hb' hz hx).mpr
        rw [canon_vecB ht x y z] at h2
        have h2' := (sector_scale_iff (mul_pos sa sc)).mp h2
        exact (sector_rotate_iff (θ:=π-b) (L:=B-(π-b))).mp
          (by simpa only [sub_add_cancel] using h2')
      · apply Or.inr; apply Or.inr
        apply (vector_lit_actual_sector hc hc' hx hy).mpr
        rw [canon_vecC ht x y z] at h3
        have h3' := (sector_scale_iff (mul_pos sa sb)).mp h3
        exact (sector_rotate_iff (θ:=π+a) (L:=C-(π+a))).mp
          (by simpa only [sub_add_cancel] using h3')
  · rintro ⟨A,B,C,hcov⟩
    refine ⟨A,B+(π-b),C+(π+a),?_⟩
    intro u v w hu hv hw hsum
    let x := u/sin a
    let y := v/sin b
    let z := w/sin c
    have hx : 0≤x := div_nonneg hu sa.le
    have hy : 0≤y := div_nonneg hv sb.le
    have hz : 0≤z := div_nonneg hw sc.le
    have heX : x*sin a=u := div_mul_cancel₀ _ sa.ne'
    have heY : y*sin b=v := div_mul_cancel₀ _ sb.ne'
    have heZ : z*sin c=w := div_mul_cancel₀ _ sc.ne'
    have hsum' : 0<x+y+z := by
      by_contra! h
      have hh : x=0 ∧ y=0 ∧ z=0 := ⟨by linarith,by linarith,by linarith⟩
      rcases hh with ⟨h1,h2,h3⟩
      rw [h1,zero_mul] at heX
      rw [h2,zero_mul] at heY
      rw [h3,zero_mul] at heZ
      linarith
    rcases hcov x y z hx hy hz hsum' with h1|h23
    · apply Or.inl
      have h := sector_scale_forward (mul_nonneg sb.le sc.le)
        ((vector_lit_actual_sector ha ha' hy hz).mp h1)
      rw [←canon_vecA a b c x y z,heY,heZ] at h
      exact h
    · rcases h23 with h2|h3
      · apply Or.inr; apply Or.inl
        have h := sector_scale_forward (mul_nonneg sa.le sc.le)
          (sector_rotate_forward (θ:=π-b) ((vector_lit_actual_sector hb hb' hz hx).mp h2))
        rw [←canon_vecB ht x y z,heZ,heX] at h
        exact h
      · apply Or.inr; apply Or.inr
        have h := sector_scale_forward (mul_nonneg sa.le sb.le)
          (sector_rotate_forward (θ:=π+a) ((vector_lit_actual_sector hc hc' hx hy).mp h3))
        rw [←canon_vecC ht x y z,heX,heY] at h
        exact h

lemma canonical_geo_works_iff {a b c α β γ : ℝ} (ht : Triangle a b c) :
    GeoWorks canonA (canonB c) (canonC a b) α β γ ↔ PhysicalWorks a b c α β γ := by
  simp only [GeoWorks,PhysicalWorks,canonical_geo_fixed_iff ht]

-- All Euclidean similarity operations preserve the exact sector coverage predicate.
lemma vec_translate (T P Q R : Pt) (v w : ℝ) :
    vecAt (addPt T P) (addPt T Q) (addPt T R) v w = vecAt P Q R v w := by
  apply Prod.ext <;> simp [vecAt,addPt,subPt,scalePt] <;> ring

lemma vec_scale (r : ℝ) (P Q R : Pt) (v w : ℝ) :
    vecAt (scalePt r P) (scalePt r Q) (scalePt r R) v w = scalePt r (vecAt P Q R v w) := by
  apply Prod.ext <;> simp [vecAt,addPt,subPt,scalePt] <;> ring

lemma vec_rotate (θ : ℝ) (P Q R : Pt) (v w : ℝ) :
    vecAt (rotatePt θ P) (rotatePt θ Q) (rotatePt θ R) v w = rotatePt θ (vecAt P Q R v w) := by
  apply Prod.ext <;> simp [vecAt,addPt,subPt,scalePt,rotatePt] <;> ring

lemma vec_flip (P Q R : Pt) (v w : ℝ) :
    vecAt (flipPt P) (flipPt Q) (flipPt R) v w = flipPt (vecAt P Q R v w) := by
  apply Prod.ext <;> simp [vecAt,addPt,subPt,scalePt,flipPt] <;> ring

lemma geo_fixed_translate (T P Q R : Pt) (α β γ : ℝ) :
    GeoFixed (addPt T P) (addPt T Q) (addPt T R) α β γ ↔ GeoFixed P Q R α β γ := by
  simp only [GeoFixed,vec_translate]

lemma geo_fixed_scale {r : ℝ} (hr : 0<r) (P Q R : Pt) (α β γ : ℝ) :
    GeoFixed (scalePt r P) (scalePt r Q) (scalePt r R) α β γ ↔ GeoFixed P Q R α β γ := by
  simp only [GeoFixed,vec_scale,sector_scale_iff hr]

lemma geo_fixed_rotate (θ : ℝ) (P Q R : Pt) (α β γ : ℝ) :
    GeoFixed (rotatePt θ P) (rotatePt θ Q) (rotatePt θ R) α β γ ↔ GeoFixed P Q R α β γ := by
  constructor
  · rintro ⟨A,B,C,hcov⟩
    refine ⟨A-θ,B-θ,C-θ,?_⟩
    intro x y z hx hy hz hs
    rcases hcov x y z hx hy hz hs with h1|h23
    · exact Or.inl ((sector_rotate_iff (L:=A-θ) (θ:=θ)).mp (by simpa [vec_rotate] using h1))
    · rcases h23 with h2|h3
      · exact Or.inr (Or.inl ((sector_rotate_iff (L:=B-θ) (θ:=θ)).mp (by simpa [vec_rotate] using h2)))
      · exact Or.inr (Or.inr ((sector_rotate_iff (L:=C-θ) (θ:=θ)).mp (by simpa [vec_rotate] using h3)))
  · rintro ⟨A,B,C,hcov⟩
    refine ⟨A+θ,B+θ,C+θ,?_⟩
    intro x y z hx hy hz hs
    rw [vec_rotate,vec_rotate,vec_rotate]
    simp only [sector_rotate_iff]
    exact hcov x y z hx hy hz hs

lemma geo_fixed_flip (P Q R : Pt) (α β γ : ℝ) :
    GeoFixed (flipPt P) (flipPt Q) (flipPt R) α β γ ↔ GeoFixed P Q R α β γ := by
  constructor
  · rintro ⟨A,B,C,hcov⟩
    refine ⟨-A-α,-B-β,-C-γ,?_⟩
    intro x y z hx hy hz hs
    rcases hcov x y z hx hy hz hs with h1|h23
    · have h := sector_flip_forward h1
      have he : flipPt (vecAt (flipPt P) (flipPt Q) (flipPt R) y z)=vecAt P Q R y z := by
        rw [vec_flip]; simp [flipPt]
      exact Or.inl (he ▸ h)
    · rcases h23 with h2|h3
      · have h := sector_flip_forward h2
        have he : flipPt (vecAt (flipPt Q) (flipPt R) (flipPt P) z x)=vecAt Q R P z x := by
          rw [vec_flip]; simp [flipPt]
        exact Or.inr (Or.inl (he ▸ h))
      · have h := sector_flip_forward h3
        have he : flipPt (vecAt (flipPt R) (flipPt P) (flipPt Q) x y)=vecAt R P Q x y := by
          rw [vec_flip]; simp [flipPt]
        exact Or.inr (Or.inr (he ▸ h))
  · rintro ⟨A,B,C,hcov⟩
    refine ⟨-A-α,-B-β,-C-γ,?_⟩
    intro x y z hx hy hz hs
    simp only [vec_flip,sector_flip_iff]
    exact hcov x y z hx hy hz hs

lemma geo_works_translate (T P Q R : Pt) (α β γ : ℝ) :
    GeoWorks (addPt T P) (addPt T Q) (addPt T R) α β γ ↔ GeoWorks P Q R α β γ := by
  simp only [GeoWorks,geo_fixed_translate]

lemma geo_works_scale {r : ℝ} (hr : 0<r) (P Q R : Pt) (α β γ : ℝ) :
    GeoWorks (scalePt r P) (scalePt r Q) (scalePt r R) α β γ ↔ GeoWorks P Q R α β γ := by
  simp only [GeoWorks,geo_fixed_scale hr]

lemma geo_works_rotate (θ : ℝ) (P Q R : Pt) (α β γ : ℝ) :
    GeoWorks (rotatePt θ P) (rotatePt θ Q) (rotatePt θ R) α β γ ↔ GeoWorks P Q R α β γ := by
  simp only [GeoWorks,geo_fixed_rotate]

lemma geo_works_flip (P Q R : Pt) (α β γ : ℝ) :
    GeoWorks (flipPt P) (flipPt Q) (flipPt R) α β γ ↔ GeoWorks P Q R α β γ := by
  simp only [GeoWorks,geo_fixed_flip]


lemma upper_polar {x y : ℝ} (hy : 0<y) :
    ∃ t r : ℝ, 0<t ∧ t<π ∧ 0<r ∧ x=r*cos t ∧ y=r*sin t := by
  let r := sqrt (x^2+y^2)
  have hsum : 0<x^2+y^2 := by positivity
  have hr : 0<r := Real.sqrt_pos.2 hsum
  have hr2 : r^2=x^2+y^2 := Real.sq_sqrt hsum.le
  have hxlt : x<r := by
    by_contra! h
    have hh := mul_nonneg (show 0≤x-r by linarith) (show 0≤x+r by linarith)
    nlinarith [sq_pos_of_pos hy]
  have hxgt : -r<x := by
    by_contra! h
    have hh := mul_nonneg (show 0≤ -x-r by linarith) (show 0≤ -x+r by linarith)
    nlinarith [sq_pos_of_pos hy]
  have hlo : -1<x/r := (lt_div_iff₀ hr).2 (by linarith)
  have hhi : x/r<1 := (div_lt_iff₀ hr).2 (by linarith)
  let t := arccos (x/r)
  have ht0 : 0<t := Real.arccos_pos.mpr hhi
  have htπ : t<π := Real.arccos_lt_pi.mpr hlo
  have hc : cos t=x/r := Real.cos_arccos hlo.le hhi.le
  have hxcos : r*cos t=x := by rw [hc]; field_simp
  have hsquare : (r*sin t)^2=y^2 := by
    calc
      (r*sin t)^2 = r^2-(r*cos t)^2 := by
        linear_combination r^2*(Real.sin_sq_add_cos_sq t)
      _=y^2 := by rw [hr2,hxcos]; ring
  have hsp : 0<r*sin t := mul_pos hr (Real.sin_pos_of_pos_of_lt_pi ht0 htπ)
  have hsin : r*sin t=y := (sq_eq_sq_iff_eq_or_eq_neg.mp hsquare).elim id (fun h => by linarith)
  exact ⟨t,r,ht0,htπ,hr,hxcos.symm,hsin.symm⟩

lemma any_nonzero_polar {x y : ℝ} (hn : ¬ (x=0 ∧ y=0)) :
    ∃ θ r : ℝ, 0<r ∧ x=r*cos θ ∧ y=r*sin θ := by
  by_cases hy : 0<y
  · obtain ⟨t,r,_,_,hr,hx,hy'⟩ := upper_polar (x:=x) hy
    exact ⟨t,r,hr,hx,hy'⟩
  · by_cases hny : y<0
    · obtain ⟨t,r,_,_,hr,hx,hy'⟩ := upper_polar (x:=x) (y:= -y) (by linarith)
      refine ⟨-t,r,hr,by simpa using hx,?_⟩
      simp only [Real.sin_neg]
      linarith
    · have hY : y=0 := by linarith
      have hX : x≠0 := fun h => hn ⟨h,hY⟩
      by_cases hp : 0<x
      · exact ⟨0,x,hp,by simp,by simp [hY]⟩
      · have hn : 0 < -x := neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hp) hX)
        exact ⟨π,-x,hn,by simp,by simp [hY]⟩

lemma normalized_is_canonical (x y : ℝ) (hy : 0<y) :
    ∃ a b c r : ℝ, Triangle a b c ∧ 0<r ∧
      scalePt r canonA=zeroPt ∧
      scalePt r (canonB c)=(1,0) ∧
      scalePt r (canonC a b)=(x,y) := by
  obtain ⟨a,ra,ha,haπ,hra,hxA,hyA⟩ := upper_polar (x:=x) hy
  obtain ⟨b,rb,hb,hbπ,hrb,hxB,hyB⟩ := upper_polar (x:=1-x) hy
  have habS : (ra*rb)*sin (a+b)=y := by
    calc
      (ra*rb)*sin (a+b) = (ra*sin a)*(rb*cos b)+(ra*cos a)*(rb*sin b) := by
        rw [Real.sin_add]; ring
      _ = y := by rw [←hyA,←hxB,←hxA,←hyB]; ring
  have habpos : 0<a+b := by linarith
  have hab2 : a+b<2*π := by linarith
  have hsinpos : 0<sin (a+b) := by
    by_contra! h
    have hh := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hra.le hrb.le) h
    linarith
  have habπ : a+b<π := by
    by_contra! h
    have hn := Real.sin_nonneg_of_nonneg_of_le_pi
      (show 0≤a+b-π by linarith) (show a+b-π≤π by linarith)
    rw [Real.sin_sub_pi] at hn
    linarith
  let c := π-(a+b)
  have hc : 0<c := by dsimp [c]; linarith
  have hcπ : c<π := by dsimp [c]; linarith
  have hct : sin c=sin (a+b) := by dsimp [c]; rw [Real.sin_pi_sub]
  have hctpos := Real.sin_pos_of_pos_of_lt_pi hc hcπ
  have ht : Triangle a b c := ⟨ha,hb,hc,by dsimp [c]; ring⟩
  have hrac : sin b=ra*sin c := by
    apply mul_left_cancel₀ hrb.ne'
    calc
      rb*sin b = y := hyB.symm
      _ = (ra*rb)*sin (a+b) := habS.symm
      _ = rb*(ra*sin c) := by rw [hct]; ring
  let r := (sin c)⁻¹
  have hr : 0<r := inv_pos.mpr hctpos
  refine ⟨a,b,c,r,ht,hr,by simp [scalePt,canonA,zeroPt],?_,?_⟩
  · apply Prod.ext <;> simp [scalePt,canonB,r,hctpos.ne']
  · apply Prod.ext
    · dsimp [scalePt,canonC,r]
      rw [hrac,hxA]
      field_simp
    · dsimp [scalePt,canonC,r]
      rw [hrac,hyA]
      field_simp

lemma normalized_works {α β γ x y : ℝ} (h : PhysicalUniversal α β γ) (hy : 0<y) :
    GeoWorks zeroPt (1,0) (x,y) α β γ := by
  obtain ⟨a,b,c,r,ht,hr,hA,hB,hC⟩ := normalized_is_canonical x y hy
  have hh := (canonical_geo_works_iff ht).mpr (h a b c ht)
  have H := (geo_works_scale hr canonA (canonB c) (canonC a b) α β γ).mpr hh
  simpa only [hA,hB,hC] using H

def detPt (p q : Pt) : ℝ := p.1*q.2-p.2*q.1
def Nondegenerate (P Q R : Pt) : Prop := detPt (subPt Q P) (subPt R P) ≠ 0

lemma det_rotate (θ : ℝ) (p q : Pt) : detPt (rotatePt θ p) (rotatePt θ q)=detPt p q := by
  dsimp [detPt,rotatePt]
  linear_combination (p.1*q.2-p.2*q.1)*(Real.sin_sq_add_cos_sq θ)

lemma rotate_polar_to_axis {p : Pt} {r θ : ℝ} (hx : p.1=r*cos θ) (hy : p.2=r*sin θ) :
    rotatePt (-θ) p = (r,0) := by
  apply Prod.ext
  · dsimp [rotatePt]
    rw [hx,hy,Real.cos_neg,Real.sin_neg]
    linear_combination r*(Real.sin_sq_add_cos_sq θ)
  · dsimp [rotatePt]
    rw [hx,hy,Real.cos_neg,Real.sin_neg]
    ring

def EuclideanUniversal (α β γ : ℝ) : Prop :=
  ∀ P Q R : Pt, Nondegenerate P Q R → GeoWorks P Q R α β γ

lemma EuclideanUniversal_of_physical {α β γ : ℝ} (h : PhysicalUniversal α β γ) :
    EuclideanUniversal α β γ := by
  intro P Q R ht
  let T : Pt := (-P.1,-P.2)
  have hTP : addPt T P=zeroPt := by apply Prod.ext <;> simp [T,addPt,zeroPt]
  have hTQ : addPt T Q=subPt Q P := by apply Prod.ext <;> simp [T,addPt,subPt] <;> ring
  have hTR : addPt T R=subPt R P := by apply Prod.ext <;> simp [T,addPt,subPt] <;> ring
  let U := subPt Q P
  let V := subPt R P
  have hdet : detPt U V ≠ 0 := ht
  have hU : ¬ (U.1=0 ∧ U.2=0) := by
    intro hh
    exact hdet (by simp [detPt,hh.1,hh.2])
  obtain ⟨θ,r,hr,hxu,hyu⟩ := any_nonzero_polar hU
  have hu : rotatePt (-θ) U=(r,0) := rotate_polar_to_axis hxu hyu
  let W := rotatePt (-θ) V
  have hW : W.2≠0 := by
    intro h0
    apply hdet
    calc
      detPt U V = detPt (rotatePt (-θ) U) W := (det_rotate _ _ _).symm
      _ = 0 := by simp [hu,detPt,h0]
  have hzero : rotatePt (-θ) zeroPt=zeroPt := by simp [rotatePt,zeroPt]
  have hs0 : scalePt r⁻¹ zeroPt=zeroPt := by simp [scalePt,zeroPt]
  have hs1 : scalePt r⁻¹ (r,0)=(1,0) := by simp [scalePt,hr.ne']
  let X := scalePt r⁻¹ W
  have hX : X.2≠0 := mul_ne_zero (inv_ne_zero hr.ne') hW
  have H : GeoWorks zeroPt (1,0) X α β γ := by
    by_cases hp : 0<X.2
    · have hpair : (X.1,X.2)=X := by apply Prod.ext <;> rfl
      exact hpair ▸ normalized_works (x:=X.1) h hp
    · have hn : 0< -X.2 := by
        have hle : X.2≤0 := le_of_not_gt hp
        exact neg_pos.mpr (lt_of_le_of_ne hle hX)
      have hh := normalized_works (x:=X.1) h hn
      have hf0 : flipPt zeroPt=zeroPt := by simp [flipPt,zeroPt]
      have hf1 : flipPt (1,0)=(1,0) := by simp [flipPt]
      apply (geo_works_flip zeroPt (1,0) X α β γ).mp
      rw [hf0,hf1]
      exact hh
  have H1 : GeoWorks (scalePt r⁻¹ zeroPt) (scalePt r⁻¹ (r,0)) (scalePt r⁻¹ W) α β γ := by
    simpa only [hs0,hs1,X] using H
  have H2 : GeoWorks zeroPt (r,0) W α β γ :=
    (geo_works_scale (inv_pos.mpr hr) zeroPt (r,0) W α β γ).mp H1
  have H3 : GeoWorks (rotatePt (-θ) zeroPt) (rotatePt (-θ) U) (rotatePt (-θ) V) α β γ := by
    simpa only [hzero,hu,W] using H2
  have H4 := (geo_works_rotate (-θ) zeroPt U V α β γ).mp H3
  apply (geo_works_translate T P Q R α β γ).mp
  simpa only [hTP,hTQ,hTR,U,V] using H4

lemma canon_nondegenerate {a b c : ℝ} (ht : Triangle a b c) :
    Nondegenerate canonA (canonB c) (canonC a b) := by
  rcases angle_ranges ht with ⟨ha,ha',hb,hb',hc,hc'⟩
  have sa := Real.sin_pos_of_pos_of_lt_pi ha ha'
  have sb := Real.sin_pos_of_pos_of_lt_pi hb hb'
  have sc := Real.sin_pos_of_pos_of_lt_pi hc hc'
  unfold Nondegenerate
  change (sin c-0)*(sin b*sin a-0)-(0-0)*(sin b*cos a-0) ≠ 0
  simp only [sub_zero,zero_mul]
  exact mul_ne_zero sc.ne' (mul_ne_zero sb.ne' sa.ne')

lemma physical_of_EuclideanUniversal {α β γ : ℝ} (h : EuclideanUniversal α β γ) :
    PhysicalUniversal α β γ := by
  intro a b c ht
  exact (canonical_geo_works_iff ht).mp (h canonA (canonB c) (canonC a b) (canon_nondegenerate ht))

theorem EuclideanUniversal_iff_physical {α β γ : ℝ} :
    EuclideanUniversal α β γ ↔ PhysicalUniversal α β γ :=
  ⟨physical_of_EuclideanUniversal,EuclideanUniversal_of_physical⟩

-- The exact original conjecture on arbitrary nondegenerate Euclidean triangles,
-- with actual oriented plane sectors and arbitrary assignment of apertures.
theorem contreras_1998 {α β γ : ℝ} (hα : 0≤α) (hβ : 0≤β) (hγ : 0≤γ)
    (hs : 2*π/3≤α+β+γ) : EuclideanUniversal α β γ :=
  EuclideanUniversal_of_physical (physical_total_aperture hα hβ hγ (by unfold q; linarith))

theorem euclidean_universal_criterion {α β γ : ℝ} (ha : 0≤α) (hb : 0≤β) (hc : 0≤γ) :
    EuclideanUniversal α β γ ↔ Criterion α β γ :=
  EuclideanUniversal_iff_physical.trans (physical_universal_criterion ha hb hc)

theorem euclidean_universal_equilateral {α β γ : ℝ} (ha : 0≤α) (hb : 0≤β) (hc : 0≤γ) :
    EuclideanUniversal α β γ ↔ GeoWorks canonA (canonB q) (canonC q q) α β γ :=
  EuclideanUniversal_iff_physical.trans ((physical_universal_equilateral ha hb hc).trans
    (canonical_geo_works_iff equilateral).symm)

theorem euclidean_sharp_threshold (s : ℝ) :
    (∀ α β γ : ℝ, 0≤α → 0≤β → 0≤γ → s≤α+β+γ → EuclideanUniversal α β γ) ↔ 2*π/3≤s := by
  have h := physical_sharp_threshold s
  simpa only [EuclideanUniversal_iff_physical, q, show 2*(π/3)=2*π/3 by ring] using h

theorem euclidean_positive_counterexample (s : ℝ) (hs : 0<s) (hst : s<2*π/3) :
    ∃ α β γ : ℝ, 0<α ∧ 0<β ∧ 0<γ ∧ α+β+γ=s ∧
      ¬ GeoWorks canonA (canonB q) (canonC q q) α β γ := by
  obtain ⟨α,β,γ,ha,hb,hc,he,hN⟩ := physical_positive_counterexample s hs (by unfold q; linarith)
  refine ⟨α,β,γ,ha,hb,hc,he,?_⟩
  intro h
  exact hN ((canonical_geo_works_iff equilateral).mp h)

theorem euclidean_optimal_reverse {a b c α β γ : ℝ} (ht : Triangle a b c)
    (hab : a≤b) (hbc : b≤c) (hγ0 : 0≤γ) (hγβ : γ≤β) (hβα : β≤α) :
    GeoWorks canonA (canonB c) (canonC a b) α β γ ↔
      GeoFixed canonA (canonB c) (canonC a b) α β γ :=
  (canonical_geo_works_iff ht).trans ((physical_optimal_reverse ht hab hbc hγ0 hγβ hβα).trans
    (canonical_geo_fixed_iff ht).symm)


-- Region semantics: the closed actual triangle is the set of convex
-- combinations of its vertices. The homogeneous-displacement predicate
-- GeoFixed is equivalent to coverage of this region by closed sectors.
def baryPt (P Q R : Pt) (x y z : ℝ) : Pt :=
  addPt (scalePt x P) (addPt (scalePt y Q) (scalePt z R))

def InTriangle (P Q R p : Pt) : Prop :=
  ∃ x y z : ℝ, 0≤x ∧ 0≤y ∧ 0≤z ∧ x+y+z=1 ∧ p=baryPt P Q R x y z

def PlaneFixedCover (P Q R : Pt) (α β γ : ℝ) : Prop :=
  ∃ A B C : ℝ, ∀ p : Pt, InTriangle P Q R p →
      Sector α A (subPt p P) ∨ Sector β B (subPt p Q) ∨ Sector γ C (subPt p R)

lemma bary_dispA (P Q R : Pt) {x y z : ℝ} (hs : x+y+z=1) :
    subPt (baryPt P Q R x y z) P = vecAt P Q R y z := by
  apply Prod.ext
  · dsimp [baryPt,addPt,scalePt,subPt,vecAt]
    linear_combination P.1*hs
  · dsimp [baryPt,addPt,scalePt,subPt,vecAt]
    linear_combination P.2*hs

lemma bary_dispB (P Q R : Pt) {x y z : ℝ} (hs : x+y+z=1) :
    subPt (baryPt P Q R x y z) Q = vecAt Q R P z x := by
  apply Prod.ext
  · dsimp [baryPt,addPt,scalePt,subPt,vecAt]
    linear_combination Q.1*hs
  · dsimp [baryPt,addPt,scalePt,subPt,vecAt]
    linear_combination Q.2*hs

lemma bary_dispC (P Q R : Pt) {x y z : ℝ} (hs : x+y+z=1) :
    subPt (baryPt P Q R x y z) R = vecAt R P Q x y := by
  apply Prod.ext
  · dsimp [baryPt,addPt,scalePt,subPt,vecAt]
    linear_combination R.1*hs
  · dsimp [baryPt,addPt,scalePt,subPt,vecAt]
    linear_combination R.2*hs

lemma vecAt_div (P Q R : Pt) (x y s : ℝ) :
    vecAt P Q R (x/s) (y/s) = scalePt s⁻¹ (vecAt P Q R x y) := by
  apply Prod.ext <;> simp only [vecAt,addPt,scalePt,subPt,div_eq_mul_inv] <;> ring

lemma plane_fixed_iff_geo {P Q R : Pt} {α β γ : ℝ} :
    PlaneFixedCover P Q R α β γ ↔ GeoFixed P Q R α β γ := by
  constructor
  · rintro ⟨A,B,C,hcov⟩
    refine ⟨A,B,C,?_⟩
    intro x y z hx hy hz hsum
    let s := x+y+z
    have hs : 0<s := hsum
    have he : x/s+y/s+z/s=1 := by rw [←add_div,←add_div,div_self hs.ne']
    have Hin : InTriangle P Q R (baryPt P Q R (x/s) (y/s) (z/s)) :=
      ⟨x/s,y/s,z/s,div_nonneg hx hs.le,div_nonneg hy hs.le,div_nonneg hz hs.le,he,rfl⟩
    have h := hcov _ Hin
    rw [bary_dispA _ _ _ he,bary_dispB _ _ _ he,bary_dispC _ _ _ he,
      vecAt_div,vecAt_div,vecAt_div] at h
    simpa only [sector_scale_iff (inv_pos.mpr hs)] using h
  · rintro ⟨A,B,C,hcov⟩
    refine ⟨A,B,C,?_⟩
    rintro p ⟨x,y,z,hx,hy,hz,he,rfl⟩
    rw [bary_dispA _ _ _ he,bary_dispB _ _ _ he,bary_dispC _ _ _ he]
    exact hcov x y z hx hy hz (by linarith)

def PlaneWorks (P Q R : Pt) (α β γ : ℝ) : Prop :=
  PlaneFixedCover P Q R α β γ ∨ PlaneFixedCover P Q R α γ β ∨
  PlaneFixedCover P Q R β α γ ∨ PlaneFixedCover P Q R β γ α ∨
  PlaneFixedCover P Q R γ α β ∨ PlaneFixedCover P Q R γ β α

lemma plane_works_iff_geo {P Q R : Pt} {α β γ : ℝ} :
    PlaneWorks P Q R α β γ ↔ GeoWorks P Q R α β γ := by
  simp only [PlaneWorks,GeoWorks,plane_fixed_iff_geo]

def PlaneUniversal (α β γ : ℝ) : Prop :=
  ∀ P Q R : Pt, Nondegenerate P Q R → PlaneWorks P Q R α β γ

lemma plane_universal_iff_euclidean {α β γ : ℝ} :
    PlaneUniversal α β γ ↔ EuclideanUniversal α β γ := by
  simp only [PlaneUniversal,EuclideanUniversal,plane_works_iff_geo]

def sqDist (p q : Pt) : ℝ := (p.1-q.1)^2+(p.2-q.2)^2

lemma canonical_equilateral_lengths :
    sqDist canonA (canonB q)=3/4 ∧
    sqDist (canonB q) (canonC q q)=3/4 ∧
    sqDist (canonC q q) canonA=3/4 := by
  have hc : cos q=1/2 := by unfold q; exact Real.cos_pi_div_three
  have hs : sin q ^ 2 = 3/4 := by
    have h := Real.sin_sq_add_cos_sq q
    rw [hc] at h
    linarith
  constructor
  · change (0-sin q)^2+(0-0)^2=3/4
    nlinarith
  constructor
  · dsimp [sqDist,canonB,canonC]
    rw [hc]
    nlinarith [congrArg (fun t : ℝ => t^2) hs]
  · dsimp [sqDist,canonA,canonC]
    rw [hc]
    nlinarith [congrArg (fun t : ℝ => t^2) hs]

-- Original statement, now directly about coverage of every point
-- of an arbitrary non-collinear triangle in the real Euclidean plane.
theorem contreras_1998_plane {α β γ : ℝ} (ha : 0≤α) (hb : 0≤β) (hc : 0≤γ)
    (hs : 2*π/3≤α+β+γ) : PlaneUniversal α β γ :=
  plane_universal_iff_euclidean.mpr (contreras_1998 ha hb hc hs)

theorem plane_universal_sine_criterion {α β γ : ℝ} (ha : 0≤α) (hb : 0≤β) (hc : 0≤γ) :
    PlaneUniversal α β γ ↔ Criterion α β γ :=
  plane_universal_iff_euclidean.trans (euclidean_universal_criterion ha hb hc)

theorem plane_universal_equilateral {α β γ : ℝ} (ha : 0≤α) (hb : 0≤β) (hc : 0≤γ) :
    PlaneUniversal α β γ ↔ PlaneWorks canonA (canonB q) (canonC q q) α β γ :=
  plane_universal_iff_euclidean.trans ((euclidean_universal_equilateral ha hb hc).trans
    plane_works_iff_geo.symm)

theorem plane_sharp_threshold (s : ℝ) :
    (∀ α β γ : ℝ, 0≤α → 0≤β → 0≤γ → s≤α+β+γ → PlaneUniversal α β γ) ↔ 2*π/3≤s := by
  simpa only [plane_universal_iff_euclidean] using euclidean_sharp_threshold s

theorem plane_positive_counterexample (s : ℝ) (hs : 0<s) (hst : s<2*π/3) :
    ∃ α β γ : ℝ, 0<α ∧ 0<β ∧ 0<γ ∧ α+β+γ=s ∧
      ¬ PlaneWorks canonA (canonB q) (canonC q q) α β γ := by
  obtain ⟨α,β,γ,ha,hb,hc,he,hN⟩ := euclidean_positive_counterexample s hs hst
  exact ⟨α,β,γ,ha,hb,hc,he,fun h => hN (plane_works_iff_geo.mp h)⟩

theorem plane_optimal_reverse {a b c α β γ : ℝ} (ht : Triangle a b c)
    (hab : a≤b) (hbc : b≤c) (hγ0 : 0≤γ) (hγβ : γ≤β) (hβα : β≤α) :
    PlaneWorks canonA (canonB c) (canonC a b) α β γ ↔
      PlaneFixedCover canonA (canonB c) (canonC a b) α β γ :=
  plane_works_iff_geo.trans ((euclidean_optimal_reverse ht hab hbc hγ0 hγβ hβα).trans
    plane_fixed_iff_geo.symm)

theorem plane_equal_aperture :
    PlaneUniversal (π/6) (π/6) (π/6) := by
  have hp : PhysicalUniversal (π/6) (π/6) (π/6) := by
    intro a b c ht
    exact (physical_works_iff ht).mpr (source_equal_aperture ht)
  exact plane_universal_iff_euclidean.mpr (EuclideanUniversal_of_physical hp)


-- Standard Euclidean vertex angle computed via the dot product, so the
-- optimal assignment statement below uses actual angle ordering.
def normSq (p : Pt) : ℝ := p.1^2+p.2^2
def dotPt (p q : Pt) : ℝ := p.1*q.1+p.2*q.2
def angleBetween (p q : Pt) : ℝ :=
  arccos (dotPt p q/(sqrt (normSq p)*sqrt (normSq q)))
def angleAt (P Q R : Pt) : ℝ := angleBetween (subPt Q P) (subPt R P)

lemma norm_scale (r : ℝ) (p : Pt) : normSq (scalePt r p)=r^2*normSq p := by
  simp [normSq,scalePt]
  ring

lemma dot_scale (r s : ℝ) (p q : Pt) :
    dotPt (scalePt r p) (scalePt s q) = (r*s)*dotPt p q := by
  simp [dotPt,scalePt]
  ring

lemma angleBetween_scale {r s : ℝ} (hr : 0<r) (hs : 0<s) (p q : Pt) :
    angleBetween (scalePt r p) (scalePt s q)=angleBetween p q := by
  unfold angleBetween
  rw [dot_scale,norm_scale,norm_scale,Real.sqrt_mul (sq_nonneg r),Real.sqrt_mul (sq_nonneg s),
    Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs,abs_of_pos hr,abs_of_pos hs]
  congr 1
  rw [show r*sqrt (normSq p)*(s*sqrt (normSq q)) =
    (r*s)*(sqrt (normSq p)*sqrt (normSq q)) by ring]
  exact mul_div_mul_left _ _ (mul_ne_zero hr.ne' hs.ne')

lemma norm_rotate (θ : ℝ) (p : Pt) : normSq (rotatePt θ p)=normSq p := by
  dsimp [normSq,rotatePt]
  linear_combination (p.1^2+p.2^2)*(Real.sin_sq_add_cos_sq θ)

lemma dot_rotate (θ : ℝ) (p q : Pt) :
    dotPt (rotatePt θ p) (rotatePt θ q)=dotPt p q := by
  dsimp [dotPt,rotatePt]
  linear_combination (p.1*q.1+p.2*q.2)*(Real.sin_sq_add_cos_sq θ)

lemma angleBetween_rotate (θ : ℝ) (p q : Pt) :
    angleBetween (rotatePt θ p) (rotatePt θ q)=angleBetween p q := by
  simp only [angleBetween,dot_rotate,norm_rotate]

lemma norm_flip (p : Pt) : normSq (flipPt p)=normSq p := by
  dsimp [normSq,flipPt]; ring

lemma dot_flip (p q : Pt) : dotPt (flipPt p) (flipPt q)=dotPt p q := by
  dsimp [dotPt,flipPt]; ring

lemma angleBetween_flip (p q : Pt) : angleBetween (flipPt p) (flipPt q)=angleBetween p q := by
  simp only [angleBetween,dot_flip,norm_flip]

lemma angleAt_translate (T P Q R : Pt) :
    angleAt (addPt T P) (addPt T Q) (addPt T R)=angleAt P Q R := by
  have he (U V : Pt) : subPt (addPt T U) (addPt T V)=subPt U V := by
    apply Prod.ext <;> dsimp [subPt,addPt] <;> ring
  simp only [angleAt,he]

lemma angleAt_scale {r : ℝ} (hr : 0<r) (P Q R : Pt) :
    angleAt (scalePt r P) (scalePt r Q) (scalePt r R)=angleAt P Q R := by
  have he (U V : Pt) : subPt (scalePt r U) (scalePt r V)=scalePt r (subPt U V) := by
    apply Prod.ext <;> dsimp [subPt,scalePt] <;> ring
  simp only [angleAt,he,angleBetween_scale hr hr]

lemma angleAt_rotate (θ : ℝ) (P Q R : Pt) :
    angleAt (rotatePt θ P) (rotatePt θ Q) (rotatePt θ R)=angleAt P Q R := by
  have he (U V : Pt) : subPt (rotatePt θ U) (rotatePt θ V)=rotatePt θ (subPt U V) := by
    apply Prod.ext <;> dsimp [subPt,rotatePt] <;> ring
  simp only [angleAt,he,angleBetween_rotate]

lemma angleAt_flip (P Q R : Pt) :
    angleAt (flipPt P) (flipPt Q) (flipPt R)=angleAt P Q R := by
  have he (U V : Pt) : subPt (flipPt U) (flipPt V)=flipPt (subPt U V) := by
    apply Prod.ext <;> dsimp [subPt,flipPt] <;> ring
  simp only [angleAt,he,angleBetween_flip]

lemma incident_angle {a : ℝ} (ha : 0≤a) (ha' : a≤π) :
    angleBetween (incidentVector a 1 0) (incidentVector a 0 1)=a := by
  have n1 : normSq (incidentVector a 1 0)=1 := by simp [normSq,incidentVector]
  have n2 : normSq (incidentVector a 0 1)=1 := by
    dsimp [normSq,incidentVector]
    simpa [add_comm] using Real.sin_sq_add_cos_sq a
  have hd : dotPt (incidentVector a 1 0) (incidentVector a 0 1)=cos a := by
    simp [dotPt,incidentVector]
  rw [angleBetween,n1,n2,hd,Real.sqrt_one,one_mul,div_one]
  exact Real.arccos_cos ha ha'

lemma vecAt_right_zero (P Q R : Pt) (v : ℝ) :
    vecAt P Q R v 0=scalePt v (subPt Q P) := by
  apply Prod.ext <;> simp [vecAt,scalePt,addPt]

lemma vecAt_left_zero (P Q R : Pt) (w : ℝ) :
    vecAt P Q R 0 w=scalePt w (subPt R P) := by
  apply Prod.ext <;> simp [vecAt,scalePt,addPt]

lemma canonical_angles {a b c : ℝ} (ht : Triangle a b c) :
    angleAt canonA (canonB c) (canonC a b)=a ∧
    angleAt (canonB c) (canonC a b) canonA=b ∧
    angleAt (canonC a b) canonA (canonB c)=c := by
  rcases angle_ranges ht with ⟨ha,ha',hb,hb',hc,hc'⟩
  have sa := Real.sin_pos_of_pos_of_lt_pi ha ha'
  have sb := Real.sin_pos_of_pos_of_lt_pi hb hb'
  have sc := Real.sin_pos_of_pos_of_lt_pi hc hc'
  have A1 := canon_vecA a b c 0 1 0
  have A2 := canon_vecA a b c 0 0 1
  simp only [one_mul,zero_mul,vecAt_right_zero] at A1
  simp only [one_mul,zero_mul,vecAt_left_zero] at A2
  have B1 := canon_vecB ht 0 0 1
  have B2 := canon_vecB ht 1 0 0
  simp only [one_mul,zero_mul,vecAt_right_zero] at B1
  simp only [one_mul,zero_mul,vecAt_left_zero] at B2
  have C1 := canon_vecC ht 1 0 0
  have C2 := canon_vecC ht 0 1 0
  simp only [one_mul,zero_mul,vecAt_right_zero] at C1
  simp only [one_mul,zero_mul,vecAt_left_zero] at C2
  refine ⟨?_,?_,?_⟩
  · have H := congrArg₂ angleBetween A1 A2
    rw [angleBetween_scale sb sc, angleBetween_scale (mul_pos sb sc) (mul_pos sb sc)] at H
    exact H.trans (incident_angle ha.le ha'.le)
  · have H := congrArg₂ angleBetween B1 B2
    rw [angleBetween_scale sc sa, angleBetween_scale (mul_pos sa sc) (mul_pos sa sc),
      angleBetween_rotate] at H
    exact H.trans (incident_angle hb.le hb'.le)
  · have H := congrArg₂ angleBetween C1 C2
    rw [angleBetween_scale sa sb, angleBetween_scale (mul_pos sa sb) (mul_pos sa sb),
      angleBetween_rotate] at H
    exact H.trans (incident_angle hc.le hc'.le)


def TriangleModelEq (P Q R P' Q' R' : Pt) : Prop :=
  angleAt P Q R = angleAt P' Q' R' ∧
  angleAt Q R P = angleAt Q' R' P' ∧
  angleAt R P Q = angleAt R' P' Q' ∧
  ∀ α β γ : ℝ, GeoFixed P Q R α β γ ↔ GeoFixed P' Q' R' α β γ

lemma TriangleModelEq.symm {P Q R P' Q' R' : Pt}
    (h : TriangleModelEq P Q R P' Q' R') : TriangleModelEq P' Q' R' P Q R :=
  ⟨h.1.symm,h.2.1.symm,h.2.2.1.symm,fun α β γ => (h.2.2.2 α β γ).symm⟩

lemma TriangleModelEq.trans {P Q R P' Q' R' P'' Q'' R'' : Pt}
    (h : TriangleModelEq P Q R P' Q' R') (k : TriangleModelEq P' Q' R' P'' Q'' R'') :
    TriangleModelEq P Q R P'' Q'' R'' :=
  ⟨h.1.trans k.1,h.2.1.trans k.2.1,h.2.2.1.trans k.2.2.1,
    fun α β γ => (h.2.2.2 α β γ).trans (k.2.2.2 α β γ)⟩

lemma model_translate (T P Q R : Pt) :
    TriangleModelEq (addPt T P) (addPt T Q) (addPt T R) P Q R :=
  ⟨angleAt_translate T P Q R, angleAt_translate T Q R P, angleAt_translate T R P Q,
    geo_fixed_translate T P Q R⟩

lemma model_scale {r : ℝ} (hr : 0<r) (P Q R : Pt) :
    TriangleModelEq (scalePt r P) (scalePt r Q) (scalePt r R) P Q R :=
  ⟨angleAt_scale hr P Q R, angleAt_scale hr Q R P, angleAt_scale hr R P Q,
    geo_fixed_scale hr P Q R⟩

lemma model_rotate (θ : ℝ) (P Q R : Pt) :
    TriangleModelEq (rotatePt θ P) (rotatePt θ Q) (rotatePt θ R) P Q R :=
  ⟨angleAt_rotate θ P Q R,angleAt_rotate θ Q R P,angleAt_rotate θ R P Q,
    geo_fixed_rotate θ P Q R⟩

lemma model_flip (P Q R : Pt) :
    TriangleModelEq (flipPt P) (flipPt Q) (flipPt R) P Q R :=
  ⟨angleAt_flip P Q R,angleAt_flip Q R P,angleAt_flip R P Q,geo_fixed_flip P Q R⟩

lemma normalized_model (x y : ℝ) (hy : 0<y) :
    ∃ a b c, Triangle a b c ∧
      TriangleModelEq zeroPt (1,0) (x,y) canonA (canonB c) (canonC a b) := by
  obtain ⟨a,b,c,r,ht,hr,hA,hB,hC⟩ := normalized_is_canonical x y hy
  exact ⟨a,b,c,ht,by simpa only [hA,hB,hC] using model_scale hr canonA (canonB c) (canonC a b)⟩

theorem arbitrary_triangle_model (P Q R : Pt) (ht : Nondegenerate P Q R) :
    ∃ a b c, Triangle a b c ∧
      TriangleModelEq P Q R canonA (canonB c) (canonC a b) := by
  let T : Pt := (-P.1,-P.2)
  have hTP : addPt T P=zeroPt := by apply Prod.ext <;> simp [T,addPt,zeroPt]
  let U := subPt Q P
  let V := subPt R P
  have hTQ : addPt T Q=U := by apply Prod.ext <;> simp [T,addPt,subPt,U] <;> ring
  have hTR : addPt T R=V := by apply Prod.ext <;> simp [T,addPt,subPt,V] <;> ring
  have e0 : TriangleModelEq P Q R zeroPt U V := by
    simpa only [hTP,hTQ,hTR] using (model_translate T P Q R).symm
  have hdet : detPt U V ≠ 0 := ht
  have hU : ¬ (U.1=0 ∧ U.2=0) := by
    intro hh
    exact hdet (by simp [detPt,hh.1,hh.2])
  obtain ⟨θ,r,hr,hxu,hyu⟩ := any_nonzero_polar hU
  have hu : rotatePt (-θ) U=(r,0) := rotate_polar_to_axis hxu hyu
  let W := rotatePt (-θ) V
  have hW : W.2≠0 := by
    intro h0
    apply hdet
    calc
      detPt U V = detPt (rotatePt (-θ) U) W := (det_rotate _ _ _).symm
      _ = 0 := by simp [hu,detPt,h0]
  have hzero : rotatePt (-θ) zeroPt=zeroPt := by simp [rotatePt,zeroPt]
  have e1 : TriangleModelEq zeroPt U V zeroPt (r,0) W := by
    simpa only [hzero,hu,W] using (model_rotate (-θ) zeroPt U V).symm
  let X := scalePt r⁻¹ W
  have hs0 : scalePt r⁻¹ zeroPt=zeroPt := by simp [scalePt,zeroPt]
  have hs1 : scalePt r⁻¹ (r,0)=(1,0) := by simp [scalePt,hr.ne']
  have e2 : TriangleModelEq zeroPt (r,0) W zeroPt (1,0) X := by
    simpa only [hs0,hs1,X] using (model_scale (inv_pos.mpr hr) zeroPt (r,0) W).symm
  have hX : X.2≠0 := mul_ne_zero (inv_ne_zero hr.ne') hW
  have es := e0.trans (e1.trans e2)
  by_cases hp : 0<X.2
  · obtain ⟨a,b,c,ht,hm⟩ := normalized_model X.1 X.2 hp
    have hpair : (X.1,X.2)=X := by apply Prod.ext <;> rfl
    exact ⟨a,b,c,ht,es.trans (hpair ▸ hm)⟩
  · have hn : 0< -X.2 := neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hp) hX)
    have hf0 : flipPt zeroPt=zeroPt := by simp [flipPt,zeroPt]
    have hf1 : flipPt (1,0)=(1,0) := by simp [flipPt]
    have ef : TriangleModelEq zeroPt (1,0) X zeroPt (1,0) (X.1,-X.2) := by
      have hh := (model_flip zeroPt (1,0) X).symm
      rw [hf0,hf1] at hh
      exact hh
    obtain ⟨a,b,c,ht,hm⟩ := normalized_model X.1 (-X.2) hn
    exact ⟨a,b,c,ht,es.trans (ef.trans hm)⟩

lemma triangle_model_angles {P Q R : Pt} {a b c : ℝ} (ht : Triangle a b c)
    (h : TriangleModelEq P Q R canonA (canonB c) (canonC a b)) :
    angleAt P Q R=a ∧ angleAt Q R P=b ∧ angleAt R P Q=c := by
  have hc := canonical_angles ht
  exact ⟨h.1.trans hc.1,h.2.1.trans hc.2.1,h.2.2.1.trans hc.2.2⟩

lemma triangle_model_works {P Q R P' Q' R' : Pt} (h : TriangleModelEq P Q R P' Q' R')
    (α β γ : ℝ) : GeoWorks P Q R α β γ ↔ GeoWorks P' Q' R' α β γ := by
  simp only [GeoWorks,h.2.2.2]

theorem actual_triangle_angle_sum (P Q R : Pt) (ht : Nondegenerate P Q R) :
    Triangle (angleAt P Q R) (angleAt Q R P) (angleAt R P Q) := by
  obtain ⟨a,b,c,ht',hm⟩ := arbitrary_triangle_model P Q R ht
  rcases triangle_model_angles ht' hm with ⟨ha,hb,hc⟩
  simpa only [ha,hb,hc] using ht'

theorem plane_optimal_reverse_arbitrary {P Q R : Pt} {α β γ : ℝ}
    (ht : Nondegenerate P Q R) (hAB : angleAt P Q R≤angleAt Q R P)
    (hBC : angleAt Q R P≤angleAt R P Q)
    (hγ0 : 0≤γ) (hγβ : γ≤β) (hβα : β≤α) :
    PlaneWorks P Q R α β γ ↔ PlaneFixedCover P Q R α β γ := by
  obtain ⟨a,b,c,ht',hm⟩ := arbitrary_triangle_model P Q R ht
  rcases triangle_model_angles ht' hm with ⟨ha,hb,hc⟩
  have hab : a≤b := by simpa only [ha,hb] using hAB
  have hbc : b≤c := by simpa only [hb,hc] using hBC
  exact plane_works_iff_geo.trans
    ((triangle_model_works hm α β γ).trans
      ((euclidean_optimal_reverse ht' hab hbc hγ0 hγβ hβα).trans
        ((hm.2.2.2 α β γ).symm.trans plane_fixed_iff_geo.symm)))

theorem plane_fixed_sine_criterion_arbitrary {P Q R : Pt} {α β γ : ℝ}
    (ht : Nondegenerate P Q R)
    (hα0 : 0≤α) (hβ0 : 0≤β) (hγ0 : 0≤γ)
    (hα : α<angleAt P Q R) (hβ : β<angleAt Q R P) (hγ : γ<angleAt R P Q) :
    PlaneFixedCover P Q R α β γ ↔
      Denom (angleAt P Q R) (angleAt Q R P) (angleAt R P Q) α β γ ≤ Numer α β γ := by
  obtain ⟨a,b,c,ht',hm⟩ := arbitrary_triangle_model P Q R ht
  rcases triangle_model_angles ht' hm with ⟨ha,hb,hc⟩
  rw [ha,hb,hc]
  exact plane_fixed_iff_geo.trans ((hm.2.2.2 α β γ).trans
    ((canonical_geo_fixed_iff ht').trans ((physical_fixed_iff ht').trans
      (fixed_small_iff ht' hα0 hβ0 hγ0
        (by simpa only [ha] using hα)
        (by simpa only [hb] using hβ)
        (by simpa only [hc] using hγ)))))

lemma criterion_max (α β γ : ℝ) :
    Criterion α β γ ↔
      q≤max α (max β γ) ∨ (α<q ∧ β<q ∧ γ<q ∧ Denom q q q α β γ≤Numer α β γ) := by
  unfold Criterion
  rw [le_max_iff,le_max_iff]
  tauto

theorem plane_sharp_threshold_positive (s : ℝ) :
    (∀ α β γ : ℝ, 0<α → 0<β → 0<γ → s≤α+β+γ → PlaneUniversal α β γ) ↔ 2*π/3≤s := by
  constructor
  · intro h
    by_contra! hlt
    let t := if 0<s then s else q
    have ht : 0<t := by dsimp [t]; split <;> (first | assumption | unfold q; positivity)
    have ht' : t<2*π/3 := by dsimp [t]; split <;> (first | assumption | unfold q; linarith [Real.pi_pos])
    have hst : s≤t := by
      dsimp [t]
      split
      · exact le_refl s
      · unfold q; linarith [Real.pi_pos]
    obtain ⟨α,β,γ,ha,hb,hc,he,hN⟩ := plane_positive_counterexample t ht ht'
    exact hN (h α β γ ha hb hc (hst.trans he.ge) canonA (canonB q) (canonC q q)
      (canon_nondegenerate equilateral))
  · intro h α β γ ha hb hc hs
    exact contreras_1998_plane ha.le hb.le hc.le (h.trans hs)

end
end Contreras

#print axioms Contreras.contreras_1998_plane
#print axioms Contreras.plane_sharp_threshold
#print axioms Contreras.plane_sharp_threshold_positive
#print axioms Contreras.plane_positive_counterexample
#print axioms Contreras.plane_universal_equilateral
#print axioms Contreras.plane_universal_sine_criterion
#print axioms Contreras.criterion_max
#print axioms Contreras.plane_fixed_sine_criterion_arbitrary
#print axioms Contreras.plane_optimal_reverse_arbitrary
#print axioms Contreras.canonical_equilateral_lengths
#print axioms Contreras.actual_triangle_angle_sum
#print axioms Contreras.arbitrary_triangle_model
#print axioms Contreras.plane_equal_aperture
#check Contreras.contreras_1998_plane
#check Contreras.plane_sharp_threshold_positive
#check Contreras.plane_universal_equilateral
#check Contreras.plane_universal_sine_criterion
#check Contreras.plane_optimal_reverse_arbitrary
#check Contreras.plane_fixed_sine_criterion_arbitrary

