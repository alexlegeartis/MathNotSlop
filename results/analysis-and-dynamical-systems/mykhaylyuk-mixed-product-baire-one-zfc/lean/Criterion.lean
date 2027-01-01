import Local
import GlueLimit

open Set Filter Topology
open scoped BigOperators
namespace Mykh
noncomputable section
variable {ι : Type*} [LinearOrder ι]
/-- The finite-coordinate Baire-one criterion for the full algebraic
weak topology; no bounding-number hypothesis. Only ordinary finite
dimensional polynomial approximation is supplied as a known input. -/
theorem criterion (prior : WeierstrassInput ι) (hc : ∀ β : ι, Countable (Iic β)) (t : ι→ℝ)
    (ht : Function.Injective t) (htb : ∀ i, t i∈Ioo (0:ℝ) 1) (f : E ι→ℝ) :
    BaireOne f ↔ localBaire f := by
  constructor
  · exact local_of_global
  intro hf
  classical
  choose deg c hsup hdeg hlim using fun A => local_supported prior f hf A
  let C : ℕ→Finset ι→Words ι := fun n A => c A n
  let degree : ℕ→Finset ι→ℕ := fun n A => deg A n
  have Hsup (n : ℕ) : Supported (C n) := fun A d β v h => hsup A n d β v h
  have Hdeg : ∀ n A d, degree n A ≤ d → ∀ β v, C n A d β v=0 :=
    fun n A d h β v => hdeg A n d h β v
  let P : ℕ→ℕ→E ι→ℝ := fun n D => PolyD D (f 0) (glue (C n))
  have hQ : ∀ n D, ∃ Q : ℕ→E ι→ℝ, (∀ m, Continuous (Q m)) ∧ UA Q (P n D) :=
    fun n D => polyD_approx hc t ht htb D (f 0) (glue (C n))
  choose Q hQc hQU using hQ
  have hrate : ∀ (A : Finset ι) (R n D : ℕ), ∃ M : ℕ, ∀ m≥M,
      ∀ a∈ann A R, |Q n D m a-P n D a| ≤ (1:ℝ)/((n:ℝ)+1) := by
    intro A R n D
    exact eventually_atTop.1 (hQU n D A R _ (by positivity))
  choose rate hRate using hrate
  obtain ⟨U,hUc,hU2,hUdom⟩ := adaptive rate hc t ht
  let H : ℕ→ℕ→E ι→ℝ := fun n D => interp (Q n D) (U n D)
  have Hc (n D : ℕ) : Continuous (H n D) :=
    interp_cont (Q n D) (U n D) (hQc n D) (hUc n D)
  obtain ⟨V,hVc,hV2,hVdom⟩ := adaptive
    (fun A R n D => A.powerset.sup (degree n)) hc t ht
  let F : ℕ→E ι→ℝ := fun n => interp (H n) (V n 0)
  refine ⟨F,fun n => interp_cont (H n) (V n 0) (Hc n) (hVc n 0),?_⟩
  intro a
  obtain ⟨R,hR,ha⟩ := covered a
  obtain ⟨N,hN⟩ := hUdom (support a) R hR
  obtain ⟨M,hM⟩ := hVdom (support a) R hR
  let T : ℕ→ℝ := fun n => f 0 +
    ∑ A∈(support a).powerset, ∑ d∈Finset.range (degree n A), HPoly d (C n A d) a
  have hTarget : Tendsto T atTop (𝓝 (f a)) := by
    have Hlim : Tendsto (fun n => ∑ A∈(support a).powerset,
        ∑ d∈Finset.range (degree n A),HPoly d (C n A d) a) atTop
        (𝓝 (∑ A∈(support a).powerset, (mobius f A a - if A=∅ then f 0 else 0))) :=
      tendsto_finsetSum _ (fun A hA => hlim A a (Finset.mem_powerset.mp hA))
    have hh := Hlim.const_add (f 0)
    have hSum : (∑ A∈(support a).powerset, if A=∅ then f 0 else 0) = f 0 := by
      rw [Finset.sum_ite_eq']
      simp
    rw [Finset.sum_sub_distrib,mobius_sum f a,hSum,add_sub_cancel] at hh
    exact hh
  have hErr : ∀ᶠ n in atTop, ‖F n a-T n‖ ≤ (1:ℝ)/((n:ℝ)+1) := by
    filter_upwards [eventually_ge_atTop N,eventually_ge_atTop M] with n hn hm
    have H0 (D : ℕ) : |H n D a-P n D a| ≤ (1:ℝ)/((n:ℝ)+1) :=
      interp_bound (Q n D) (U n D) a (rate (support a) R n D) (P n D a)
        ((1:ℝ)/((n:ℝ)+1)) (hN n hn D a ha) (by positivity)
        (fun m h => hRate _ _ _ _ m h a ha)
    have hd (D : ℕ) (hD : (support a).powerset.sup (degree n) ≤ D) : P n D a = T n := by
      unfold P PolyD T
      rw [glue_truncate (C n) (Hsup n) (degree n) (Hdeg n) a D
        (fun A hA => (Finset.le_sup (f:=degree n) hA).trans hD)]
    have hb := interp_bound (H n) (V n 0) a ((support a).powerset.sup (degree n)) (T n)
      ((1:ℝ)/((n:ℝ)+1)) (hM n hm 0 a ha) (by positivity) (fun D hD => by
        rw [← hd D hD]
        exact H0 D)
    simpa only [Real.norm_eq_abs,F] using hb
  have h0 := squeeze_zero_norm' hErr (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
  have h1 := h0.add hTarget
  simpa only [sub_add_cancel,zero_add] using h1
end
end Mykh
