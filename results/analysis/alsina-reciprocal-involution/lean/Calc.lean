import Core
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
open Set Filter MeasureTheory Asymptotics
open scoped Topology
noncomputable section
namespace Alsina
def LocLip (f : ℝ→ℝ) : Prop :=
  ∀ a b, 0<a → a≤b → ∃ C : ℝ, 0≤C ∧ ∀ x y, a≤x → x≤y → y≤b → |f y-f x|≤C*(y-x)

lemma diff_est {f : ℝ→ℝ} {x g : ℝ} (H : HasDerivAt f g x) {ε : ℝ} (he : 0<ε) :
    ∃ δ : ℝ, 0<δ ∧ ∀ t, |t|<δ → |f (x+t)-f x-g*t|≤ε*|t| := by
  have E := (hasDerivAt_iff_isLittleO_nhds_zero.mp H).bound he
  obtain ⟨δ,hd,hδ⟩ := Metric.eventually_nhds_iff.mp E
  refine ⟨δ,hd,fun t ht => ?_⟩
  have h := hδ (show dist t (0:ℝ)<δ by simpa [Real.dist_eq] using ht)
  simpa [Real.norm_eq_abs,smul_eq_mul,mul_comm] using h

lemma diff_est_converse {f : ℝ→ℝ} {x g : ℝ}
    (H : ∀ ε>0, ∃ δ>0, ∀ t, |t|<δ → |f (x+t)-f x-g*t|≤ε*|t|) :
    HasDerivAt f g x := by
  apply hasDerivAt_iff_isLittleO_nhds_zero.mpr
  apply IsLittleO.of_bound
  intro ε he
  obtain ⟨δ,hd,hδ⟩ := H ε he
  apply Metric.eventually_nhds_iff.mpr
  refine ⟨δ,hd,fun t ht => ?_⟩
  have h := hδ t (by simpa [Real.dist_eq] using ht)
  simpa [Real.norm_eq_abs,smul_eq_mul,mul_comm] using h

lemma diff_bound {f : ℝ→ℝ} {x g : ℝ} (H : HasDerivAt f g x) :
    ∃ δ>0, ∀ t, |t|<δ → |f (x+t)-f x|≤(|g|+1)*|t| := by
  obtain ⟨δ,hd,hδ⟩ := diff_est H zero_lt_one
  refine ⟨δ,hd,fun t ht => ?_⟩
  calc
    |f (x+t)-f x| = |(f (x+t)-f x-g*t)+g*t| := by congr 1; ring
    _ ≤ |f (x+t)-f x-g*t|+|g*t| := abs_add_le ..
    _ ≤ (|g|+1)*|t| := by rw [abs_mul]; linarith [hδ t ht]

lemma mono_dense {f : ℝ→ℝ} (H : MonotoneOn f (Ioi 0)) {a b : ℝ} (ha : 0<a) (hab : a<b) :
    ∃ x ∈ Ioo a b, ∃ g, HasDerivAt f g x := by
  have H' := H.ae_differentiableWithinAt_of_mem
  have hA : ∀ᵐ x ∂volume.restrict (Ioo a b), DifferentiableAt ℝ f x := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [H'] with x hx hI
    have hp : 0<x := ha.trans hI.1
    exact (hx hp).differentiableAt (Ioi_mem_nhds hp)
  have hn : volume (Ioo a b) ≠ 0 := by simp [Real.volume_Ioo,hab]
  obtain ⟨x,hx,hD⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hn hA
  exact ⟨x,hx,deriv f x,hD.hasDerivAt⟩
lemma anti_dense {f : ℝ→ℝ} (H : AntitoneOn f (Ioi 0)) {a b : ℝ} (ha : 0<a) (hab : a<b) :
    ∃ x ∈ Ioo a b, ∃ g, HasDerivAt f g x := by
  obtain ⟨x,hx,g,hg⟩ := mono_dense (f:=fun t => -f t) (fun x hx y hy hxy => neg_le_neg (H hx hy hxy)) ha hab
  exact ⟨x,hx,-g,by simpa [Pi.neg_def] using hg.neg⟩

lemma Sol.antiOn {f} (S : Sol f) : AntitoneOn f (Ioi 0) := fun x hx y hy hxy => S.anti x y hx hxy

-- Finite lattice comparison: arbitrary x₀<x can be joined exactly by n steps.
lemma Sol.lattice_between {f} (S : Sol f) {x₀ x s : ℝ} (hx₀ : 0<x₀) (hx : 0<x)
    (hs : 0<s) (n : ℕ) (H : (n:ℝ)*s=f x₀-f x) : D f s x₀≤D f s x := by
  have K := S.lattice hx hs n
  rw [H,show f x+(f x₀-f x)=f x₀ by ring,S.inv x₀ hx₀] at K
  exact K

lemma choose_step {d y : ℝ} (hy : 0<y) (hd : y≤d) :
    ∃ n : ℕ, ∃ s : ℝ, y≤s ∧ s≤2*y ∧ (n:ℝ)*s=d := by
  have hdy : 1≤d/y := (le_div_iff₀ hy).2 (by simpa using hd)
  let n := ⌊d/y⌋₊
  have hn : 1≤n := (Nat.one_le_floor_iff _).2 hdy
  have hnR : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hN := Nat.floor_le (show 0≤d/y by linarith)
  have hN' := Nat.lt_floor_add_one (d/y)
  change (n:ℝ)≤d/y at hN
  change d/y<(n:ℝ)+1 at hN'
  let s := d/(n:ℝ)
  refine ⟨n,s,?_,?_,?_⟩
  · apply (le_div_iff₀ hnR).2
    simpa [mul_comm] using (le_div_iff₀ hy).mp hN
  · apply (div_le_iff₀ hnR).2
    have H := (lt_div_iff₀ hy).mp (show (0:ℝ)<d/y from lt_of_lt_of_le zero_lt_one hdy)
    have H' := (div_lt_iff₀ hy).mp hN'
    have h1 : (1:ℝ)≤n := by exact_mod_cast hn
    nlinarith only [H',mul_le_mul_of_nonneg_right h1 hy.le]
  · dsimp [s]; field_simp

lemma Sol.locLip {f} (S : Sol f) : LocLip f := by
  intro a b ha hab
  obtain ⟨x₀,hx₀,g,hg⟩ := anti_dense S.antiOn (show 0<a/2 by positivity) (show a/2<a by linarith)
  have hx0 : 0<x₀ := (show 0<a/2 by positivity).trans hx₀.1
  obtain ⟨δ,hδ,Hδ⟩ := diff_bound hg
  let d₀ := f x₀-f a
  have hd0 : 0<d₀ := sub_pos.mpr (S.strict hx0 hx₀.2)
  let η := min d₀ (δ/2)
  have hη : 0<η := lt_min hd0 (by positivity)
  let C := max (2*(|g|+1)) (f a/η)
  have C0 : 0≤C := (by positivity : 0≤2*(|g|+1)).trans (le_max_left ..)
  refine ⟨C,C0,fun x y hax hxy hyb => ?_⟩
  have hx := ha.trans_le hax
  have hy := hx.trans_le hxy
  have hfxy := S.anti x y hx hxy
  rw [abs_of_nonpos (sub_nonpos.mpr hfxy),neg_sub]
  by_cases h : x=y
  · simp [h]
  let r := y-x
  have hr : 0<r := sub_pos.mpr (lt_of_le_of_ne hxy h)
  by_cases hsmall : r<η
  · let Δ := f x₀-f x
    have hΔ : d₀≤Δ := by dsimp [d₀,Δ]; linarith [S.anti a x ha hax]
    obtain ⟨n,s,hrs,hsr,hEq⟩ := choose_step hr ((hsmall.le.trans (min_le_left ..)).trans hΔ)
    have hs := hr.trans_le hrs
    have hD := S.lattice_between hx0 hx hs n hEq
    have hsδ : s<δ := by linarith [hsr,hsmall.trans_le (min_le_right d₀ (δ/2))]
    have hB := Hδ s (by simpa [abs_of_pos hs] using hsδ)
    have hanti := S.anti x₀ (x₀+s) hx0 (by linarith)
    rw [abs_of_nonpos (sub_nonpos.mpr hanti),abs_of_pos hs] at hB
    have Hxy := S.anti y (x+s) hy (by dsimp [r] at hrs; linarith)
    unfold D at hD
    have H1 := mul_le_mul_of_nonneg_left hsr (show 0≤|g|+1 by positivity)
    have H2 := mul_le_mul_of_nonneg_right (show 2*(|g|+1)≤C from le_max_left ..) hr.le
    change f x-f y≤C*r
    nlinarith only [hD,hB,Hxy,H1,H2]
  · have H := S.pos y hy
    have H' := S.anti a x ha hax
    have HC := mul_le_mul_of_nonneg_left (le_of_not_gt hsmall)
      (div_nonneg (S.pos a ha).le hη.le)
    have HH : (f a/η)*η=f a := by field_simp
    rw [HH] at HC
    change f x-f y≤C*r
    linarith [mul_le_mul_of_nonneg_right (show f a/η≤C from le_max_right ..) hr.le]

lemma Sol.deriv_order {f} (S : Sol f) {x₀ x g₀ g : ℝ}
    (hx₀ : 0<x₀) (hxx : x₀<x) (h₀ : HasDerivAt f g₀ x₀) (h : HasDerivAt f g x) : g₀≤g := by
  by_contra hn
  have hlt : g<g₀ := lt_of_not_ge hn
  let ε := (g₀-g)/3
  have hε : 0<ε := by dsimp [ε]; linarith
  obtain ⟨δ₀,hδ₀,H₀⟩ := diff_est h₀ hε
  obtain ⟨δ,hδ,H⟩ := diff_est h hε
  let Δ := f x₀-f x
  have hΔ : 0<Δ := sub_pos.mpr (S.strict hx₀ hxx)
  let b := min δ₀ δ
  have hb : 0<b := lt_min hδ₀ hδ
  obtain ⟨n,hn⟩ := exists_nat_gt (Δ/b)
  have hnR : (0:ℝ)<n := (div_pos hΔ hb).trans hn
  let s := Δ/(n:ℝ)
  have hs : 0<s := div_pos hΔ hnR
  have hsb : s<b := by
    apply (div_lt_iff₀ hnR).2
    simpa [mul_comm] using (div_lt_iff₀ hb).mp hn
  have hEq : (n:ℝ)*s=Δ := by dsimp [s]; field_simp
  have hD := S.lattice_between hx₀ (hx₀.trans hxx) hs n hEq
  have K0 := abs_le.mp (H₀ s (by rw [abs_of_pos hs]; exact hsb.trans_le (min_le_left ..)))
  have K := abs_le.mp (H s (by rw [abs_of_pos hs]; exact hsb.trans_le (min_le_right ..)))
  rw [abs_of_pos hs] at K0 K
  unfold D at hD
  have he : 0<g₀-g-2*ε := by dsimp [ε]; linarith
  nlinarith only [hD,K0.1,K.2,mul_pos he hs]

-- Classical FTC consequence of local absolute continuity (external known input):
-- a locally Lipschitz real function with ordered derivatives at differentiability
-- points is convex on its interval. The hypothesis is derived above.
def ConvexFTC : Prop := ∀ f : ℝ→ℝ, LocLip f →
  (∀ a b u v, 0<a → a<b → HasDerivAt f u a → HasDerivAt f v b → u≤v) →
  ConvexOn ℝ (Ioi 0) f
lemma Sol.convex {f} (S : Sol f) (C : ConvexFTC) : ConvexOn ℝ (Ioi 0) f :=
  C _ S.locLip (fun _ _ _ _ ha hab hu hv => S.deriv_order ha hab hu hv)
end Alsina
