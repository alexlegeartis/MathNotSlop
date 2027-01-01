import Limit
import Propagate
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
open Set Filter
open scoped Topology
noncomputable section
namespace Alsina
-- Classical absolute continuity/Fundamental theorem of calculus consequence.
-- The entire almost-everywhere formula and continuity are proved here; the
-- general recovery statement is separated, and can be verified via Mathlib AC.
def ContinuousFTC : Prop := ∀ g h : ℝ→ℝ, LocLip g → ContinuousOn h (Ioi 0) →
  (∀ x a, 0<x → HasDerivAt g a x → a=h x) →
  ∀ x, 0<x → HasDerivAt g (h x) x

def H (f : ℝ→ℝ) (x : ℝ) := x*f x
def Hp (f : ℝ→ℝ) (x : ℝ) := f x+x*deriv f x
def second (f : ℝ→ℝ) (k x : ℝ) := -k*deriv f x*(f x-x*deriv f x)
def SecondLaw (f : ℝ→ℝ) (k : ℝ) : Prop :=
  ∀ x,0<x→HasDerivAt (deriv f) (second f k x) x

lemma Sol.secondLaw {f} (S : Sol f) (F : ConvexOn ℝ (Ioi 0) f) (hn : f 1=1)
    (CF : ContinuousFTC) : ∃ k≥0, SecondLaw f k := by
  obtain ⟨k,hk,hT⟩ := S.T_limit F hn
  have Hc : ContinuousOn (deriv f) (Ioi 0) := fun x hx => ((S.deriv_locLip F).contPos hx).continuousWithinAt
  have HH : ContinuousOn (second f k) (Ioi 0) := by
    unfold second
    exact (continuousOn_const.mul Hc).mul (S.cont.sub (continuousOn_id.mul Hc))
  refine ⟨k,hk,CF _ _ (S.deriv_locLip F) HH (fun x a hx ha => ?_)⟩
  exact S.second_at_diff F hn hT hx ha

lemma Sol.H_deriv {f} (S : Sol f) (F : ConvexOn ℝ (Ioi 0) f) {x : ℝ} (hx : 0<x) :
    HasDerivAt (H f) (Hp f x) x := by
  change HasDerivAt (fun t => t*f t) (f x+x*deriv f x) x
  simpa [Pi.mul_def] using (hasDerivAt_id x).mul (S.hasDeriv F hx)
lemma Sol.Hp_deriv {f} (S : Sol f) (F : ConvexOn ℝ (Ioi 0) f) {k : ℝ}
    (HL : SecondLaw f k) {x : ℝ} (hx : 0<x) :
    HasDerivAt (Hp f) (2*deriv f x+x*second f k x) x := by
  change HasDerivAt (fun t => f t+t*deriv f t) _ _
  have E := (S.hasDeriv F hx).add ((hasDerivAt_id x).mul (HL x hx))
  change HasDerivAt (fun t => f t+t*deriv f t) (deriv f x+(1*deriv f x+x*second f k x)) x at E
  rw [show deriv f x+(1*deriv f x+x*second f k x)=2*deriv f x+x*second f k x by ring] at E
  exact E
lemma Sol.Hp_critical {f} (S : Sol f) (F : ConvexOn ℝ (Ioi 0) f) {k : ℝ}
    (HL : SecondLaw f k) {x : ℝ} (hx : 0<x) (hcrit : Hp f x=0) :
    HasDerivAt (Hp f) (2*deriv f x*(1-k*H f x)) x := by
  have E := S.Hp_deriv F HL hx
  unfold Hp at hcrit
  have HH : f x-x*deriv f x=2*f x := by linarith
  unfold second at E
  rw [HH] at E
  convert E using 1 <;> unfold H <;> ring

-- Strict right-side variation at a stationary point. Derived using the
-- differentiability remainder for its derivative and ordinary MVT.
lemma right_increase {h p : ℝ→ℝ} {x a : ℝ} (hx : 0<x)
    (Hder : ∀ t,0<t→HasDerivAt h (p t) t)
    (Hp : HasDerivAt p a x) (hpx : p x=0) (ha : 0<a) :
    ∃ δ>0, ∀ t,0<t→t<δ→h x<h (x+t) := by
  obtain ⟨δ,hδ,Hδ⟩ := diff_est Hp (show 0<a/2 by positivity)
  refine ⟨δ,hδ,fun t ht htδ => ?_⟩
  have Hc : ContinuousOn h (Icc x (x+t)) := fun u hu => (Hder u (hx.trans_le hu.1)).continuousAt.continuousWithinAt
  obtain ⟨w,hw,HE⟩ := exists_hasDerivAt_eq_slope h p (show x<x+t by linarith) Hc
    (fun u hu => Hder u (hx.trans hu.1))
  have hs : 0<w-x := sub_pos.mpr hw.1
  have H := abs_le.mp (Hδ (w-x) (by rw [abs_of_pos hs]; linarith [hw.2]))
  rw [show x+(w-x)=w by ring,hpx,sub_zero,abs_of_pos hs] at H
  have Hpos : 0<p w := by nlinarith only [H.1,mul_pos (show 0<a/2 by positivity) hs]
  rw [show x+t-x=t by ring] at HE
  have E := (eq_div_iff ht.ne').mp HE
  linarith [mul_pos Hpos ht]
lemma right_decrease {h p : ℝ→ℝ} {x a : ℝ} (hx : 0<x)
    (Hder : ∀ t,0<t→HasDerivAt h (p t) t)
    (Hp : HasDerivAt p a x) (hpx : p x=0) (ha : a<0) :
    ∃ δ>0, ∀ t,0<t→t<δ→h (x+t)<h x := by
  have D : ∀ t,0<t→HasDerivAt (fun t=>-h t) (-p t) t := fun t ht => by simpa [Pi.neg_def] using (Hder t ht).neg
  have P : HasDerivAt (fun t=>-p t) (-a) x := by simpa [Pi.neg_def] using Hp.neg
  obtain ⟨δ,hδ,H⟩ := right_increase (h:=fun t=>-h t) (p:=fun t=>-p t) hx D P (by simp [hpx]) (neg_pos.mpr ha)
  exact ⟨δ,hδ,fun t ht htδ => neg_lt_neg_iff.mp (H t ht htδ)⟩

lemma Sol.H_endpoints {f} (S : Sol f) (hn : f 1=1) : H f 1=1 ∧ H f 2=1 := by
  constructor
  · simp [H,hn]
  · have E := S.one_step hn (y:=1) zero_lt_one
    rw [hn] at E
    unfold H
    norm_num at E
    linarith
lemma Sol.H_pos {f} (S : Sol f) {x : ℝ} (hx : 0<x) : 0<H f x := mul_pos hx (S.pos x hx)
lemma Sol.H_cont {f} (S : Sol f) : ContinuousOn (H f) (Icc (1:ℝ) 2) := by
  change ContinuousOn (fun t=>t*f t) _
  exact continuousOn_id.mul (S.cont.mono (fun _ hx => zero_lt_one.trans_le hx.1))

lemma Sol.min_forces_k_gt {f} (S : Sol f) (F : ConvexOn ℝ (Ioi 0) f) (hn : f 1=1)
    {k : ℝ} (hk : 0≤k) (HL : SecondLaw f k)
    (E : ∃ x∈Icc (1:ℝ) 2, H f x<1) : 1<k := by
  obtain ⟨x,hx,hxv⟩ := E
  obtain ⟨y,hy,hmin⟩ := isCompact_Icc.exists_isMinOn ⟨x,hx⟩ S.H_cont
  have Hy : H f y<1 := (hmin hx).trans_lt hxv
  have Hends := S.H_endpoints hn
  have hy1 : 1<y := lt_of_le_of_ne hy.1 (by intro h; rw [←h,Hends.1] at Hy; exact (lt_irrefl _ Hy))
  have hy2 : y<2 := lt_of_le_of_ne hy.2 (by intro h; rw [h,Hends.2] at Hy; exact (lt_irrefl _ Hy))
  have hy0 := zero_lt_one.trans hy1
  have hcrit : Hp f y=0 := (hmin.isLocalMin (Icc_mem_nhds hy1 hy2)).hasDerivAt_eq_zero (S.H_deriv F hy0)
  by_contra hnK
  have hk1 : k≤1 := le_of_not_gt hnK
  have hhpos := S.H_pos hy0
  have hsg : 0<1-k*H f y := by nlinarith only [mul_le_mul_of_nonneg_right hk1 hhpos.le,Hy]
  have hsecond : 2*deriv f y*(1-k*H f y)<0 := mul_neg_of_neg_of_pos (by linarith [S.deriv_neg F hy0]) hsg
  obtain ⟨δ,hδ,HD⟩ := right_decrease hy0 (fun _ h => S.H_deriv F h)
    (S.Hp_critical F HL hy0 hcrit) hcrit hsecond
  let t := min δ (2-y)/2
  have ht : 0<t := by dsimp [t]; exact half_pos (lt_min hδ (sub_pos.mpr hy2))
  have htδ : t<δ := by dsimp [t]; linarith [min_le_left δ (2-y)]
  have hyt : y+t∈Icc (1:ℝ) 2 := ⟨by linarith,by dsimp [t]; linarith [min_le_right δ (2-y)]⟩
  exact (not_lt_of_ge (hmin hyt)) (HD t ht htδ)

lemma Sol.max_forces_k_lt {f} (S : Sol f) (F : ConvexOn ℝ (Ioi 0) f) (hn : f 1=1)
    {k : ℝ} (HL : SecondLaw f k)
    (E : ∃ x∈Icc (1:ℝ) 2, 1<H f x) : k<1 := by
  obtain ⟨x,hx,hxv⟩ := E
  obtain ⟨y,hy,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨x,hx⟩ S.H_cont
  have Hy : 1<H f y := hxv.trans_le (hmax hx)
  have Hends := S.H_endpoints hn
  have hy1 : 1<y := lt_of_le_of_ne hy.1 (by intro h; rw [←h,Hends.1] at Hy; exact (lt_irrefl _ Hy))
  have hy2 : y<2 := lt_of_le_of_ne hy.2 (by intro h; rw [h,Hends.2] at Hy; exact (lt_irrefl _ Hy))
  have hy0 := zero_lt_one.trans hy1
  have hcrit : Hp f y=0 := (hmax.isLocalMax (Icc_mem_nhds hy1 hy2)).hasDerivAt_eq_zero (S.H_deriv F hy0)
  by_contra hnK
  have hk1 : 1≤k := le_of_not_gt hnK
  have hhpos := S.H_pos hy0
  have hsg : 1-k*H f y<0 := by nlinarith only [mul_le_mul_of_nonneg_right hk1 hhpos.le,Hy]
  have hsecond : 0<2*deriv f y*(1-k*H f y) := mul_pos_of_neg_of_neg (by linarith [S.deriv_neg F hy0]) hsg
  obtain ⟨δ,hδ,HD⟩ := right_increase hy0 (fun _ h => S.H_deriv F h)
    (S.Hp_critical F HL hy0 hcrit) hcrit hsecond
  let t := min δ (2-y)/2
  have ht : 0<t := by dsimp [t]; exact half_pos (lt_min hδ (sub_pos.mpr hy2))
  have htδ : t<δ := by dsimp [t]; linarith [min_le_left δ (2-y)]
  have hyt : y+t∈Icc (1:ℝ) 2 := ⟨by linarith,by dsimp [t]; linarith [min_le_right δ (2-y)]⟩
  exact (not_lt_of_ge (hmax hyt)) (HD t ht htδ)

lemma Sol.k_eq_one {f} (S : Sol f) (F : ConvexOn ℝ (Ioi 0) f) (hn : f 1=1)
    {k : ℝ} (hk : 0≤k) (HL : SecondLaw f k) : k=1 := by
  have hcrit : Hp f 1=0 := by simp [Hp,hn,S.deriv_one F hn]
  have h2 := S.Hp_critical F HL zero_lt_one hcrit
  rw [(S.H_endpoints hn).1,S.deriv_one F hn] at h2
  rcases lt_trichotomy k 1 with h|h|h
  · exfalso
    obtain ⟨δ,hδ,HD⟩ := right_decrease zero_lt_one (fun _ ht => S.H_deriv F ht) h2 hcrit (by linarith)
    let t := min 1 δ/2
    have ht : 0<t := by dsimp [t]; positivity
    have htδ : t<δ := by dsimp [t]; linarith [min_le_right (1:ℝ) δ]
    have ht1 : t≤1 := by dsimp [t]; linarith [min_le_left (1:ℝ) δ]
    have H := HD t ht htδ
    rw [(S.H_endpoints hn).1] at H
    exact (not_lt_of_ge h.le) (S.min_forces_k_gt F hn hk HL ⟨1+t,⟨by linarith,by linarith⟩,H⟩)
  · exact h
  · exfalso
    obtain ⟨δ,hδ,HD⟩ := right_increase zero_lt_one (fun _ ht => S.H_deriv F ht) h2 hcrit (by linarith)
    let t := min 1 δ/2
    have ht : 0<t := by dsimp [t]; positivity
    have htδ : t<δ := by dsimp [t]; linarith [min_le_right (1:ℝ) δ]
    have ht1 : t≤1 := by dsimp [t]; linarith [min_le_left (1:ℝ) δ]
    have H := HD t ht htδ
    rw [(S.H_endpoints hn).1] at H
    exact (not_lt_of_ge h.le) (S.max_forces_k_lt F hn HL ⟨1+t,⟨by linarith,by linarith⟩,H⟩)

lemma Sol.base {f} (S : Sol f) (F : ConvexOn ℝ (Ioi 0) f) (hn : f 1=1)
    {k : ℝ} (hk : 0≤k) (HL : SecondLaw f k) :
    ∀ x,1≤x→x≤2→x*f x=1 := by
  have K := S.k_eq_one F hn hk HL
  intro x hx hx'
  change H f x=1
  rcases lt_trichotomy (H f x) 1 with h|h|h
  · exfalso
    have H := S.min_forces_k_gt F hn hk HL ⟨x,⟨hx,hx'⟩,h⟩
    linarith
  · exact h
  · exfalso
    have H := S.max_forces_k_lt F hn HL ⟨x,⟨hx,hx'⟩,h⟩
    linarith

theorem alsina_given_ftc (C : ConvexFTC) (CF : ContinuousFTC) {f : ℝ→ℝ} (S : Sol f) :
    ∃ c : ℝ, 0<c ∧ ∀ x, 0<x → f x=c/x := by
  obtain ⟨a,ha,hfa⟩ := S.fixed_exists
  have N := norm_sol S ha
  have hn := norm_fixed ha hfa
  have F := N.convex C
  obtain ⟨k,hk,HL⟩ := N.secondLaw F hn CF
  have P := N.propagate_product hn (N.base F hn hk HL)
  refine ⟨a^2,by positivity,fun x hx => ?_⟩
  have E := P (x/a) (div_pos hx ha)
  unfold norm at E
  rw [show a*(x/a)=x by field_simp] at E
  apply (eq_div_iff hx.ne').2
  field_simp at E
  nlinarith
end Alsina
