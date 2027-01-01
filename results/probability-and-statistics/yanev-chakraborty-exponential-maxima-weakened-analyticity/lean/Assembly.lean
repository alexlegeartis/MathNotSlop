import Taylor
import Pdf
open MeasureTheory Set Filter
noncomputable section
namespace Maxima

def slope (f : ℝ → ℝ) (A : ℝ) : ℝ := derivWithin f (Icc 0 A) 0 / f 0

def OneSign (f g : ℝ → ℝ) (B : ℝ) : Prop :=
  (∀ t ∈ Icc (0:ℝ) B, g t ≤ f t) ∨ (∀ t ∈ Icc (0:ℝ) B, f t ≤ g t)

theorem expo_diff (p a : ℝ) (K : ℕ) : ContDiff ℝ K (expo p a) := by
  unfold expo
  exact contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))

theorem expo_deriv_zero (p a : ℝ) : HasDerivAt (expo p a) (p*a) 0 := by
  unfold expo
  simpa using (((hasDerivAt_id (0:ℝ)).const_mul a).exp.const_mul p)

theorem clip_diff {f : ℝ → ℝ} {A : ℝ} (hA : 0 < A) {K : ℕ}
    (hf : ContDiffOn ℝ K f (Icc 0 A)) :
    ContDiffOn ℝ K (clip A f) (Icc 0 A) :=
  hf.congr (fun t ht => (clip_eq f t ht).symm)

theorem clip_deriv {f : ℝ → ℝ} {A : ℝ} (hA : 0 < A) :
    derivWithin (clip A f) (Icc 0 A) 0 = derivWithin f (Icc 0 A) 0 :=
  (derivWithin_congr (fun t ht => clip_eq f t ht) (clip_eq f 0 ⟨le_rfl,hA.le⟩)).symm

theorem clip_id {m r : ℕ} (hm : 1 ≤ m) {f : ℝ → ℝ} {A B : ℝ}
    (hB : ((m+r:ℕ):ℝ)*B ≤ A) (hi : IdAt m r f B) :
    IdAt m r (clip A f) B := by
  intro z hz hzb
  have hh : 1 ≤ ((m+r:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ m+r by omega)
  have hzA : ((m+r:ℕ):ℝ)*z ≤ A :=
    (mul_le_mul_of_nonneg_left hzb (Nat.cast_nonneg _)).trans hB
  have hzA' : z≤A := by nlinarith
  rw [← down_congr hm (clip_eq f) r hz.le hzA, ← cube_congr (m+r) (clip_eq f) hz.le hzA']
  exact hi z hz hzb

theorem zero_coeffs {f g : ℝ → ℝ} {A : ℝ} (hA : 0 < A) {K : ℕ}
    (hK : 1 ≤ K) (hf : ContDiffOn ℝ K f (Icc 0 A))
    (hg : ContDiffOn ℝ K g (Icc 0 A)) (h0 : f 0=g 0)
    (h1 : derivWithin f (Icc 0 A) 0=derivWithin g (Icc 0 A) 0) :
    coeff (fun t=>f t-g t) (Icc 0 A) 0=0 ∧ coeff (fun t=>f t-g t) (Icc 0 A) 1=0 := by
  have hmem : (0:ℝ) ∈ Icc 0 A := ⟨le_rfl,hA.le⟩
  have hh := ((hf.differentiableOn (by exact_mod_cast (show K≠0 by omega)) 0 hmem).hasDerivWithinAt).sub
    ((hg.differentiableOn (by exact_mod_cast (show K≠0 by omega)) 0 hmem).hasDerivWithinAt)
  have hD : derivWithin (fun t=>f t-g t) (Icc 0 A) 0 = derivWithin f (Icc 0 A) 0-derivWithin g (Icc 0 A) 0 := hh.derivWithin ((uniqueDiffOn_Icc hA).uniqueDiffWithinAt hmem)
  constructor
  · simp [coeff,h0]
  · simp [coeff,hD,h1]

theorem finite_germ {m : ℕ} (hm : 1 ≤ m) (r : ℕ) {f : ℝ → ℝ}
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (hp : 0 < f 0)
    (hfd : ContDiffOn ℝ (Cut (m+r+1)) f (Icc 0 A))
    (hs : OneSign f (expo (f 0) (slope f A)) B)
    (id : RawId m (r+1) f) :
    ∃ S, 0 < S ∧ LocalAE f (expo (f 0) (slope f A)) S := by
  let d := m+r+1
  let K := Cut d
  let F := clip A f
  let G := expo (f 0) (slope f A)
  let L := min B (A/(d:ℝ))
  have hd : 0 < (d:ℝ) := by positivity
  have hL : 0 < L := by dsimp [L]; positivity
  have hLd : (d:ℝ)*L ≤ A := by
    exact (le_div_iff₀ hd).mp (min_le_right B (A/(d:ℝ))) |> (fun h => by simpa only [mul_comm] using h)
  have hLB : L ≤ B := min_le_left _ _
  have hLA : L ≤ A := by
    have hh : 1 ≤ (d:ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
    nlinarith
  have hFC := clip_cont hA.le hfd.continuousOn
  have hGC := expo_cont (f 0) (slope f A)
  have hFd : ContDiffOn ℝ K F (Icc 0 A) := clip_diff hA hfd
  have hGd : ContDiffOn ℝ K G (Icc 0 A) := (expo_diff _ _ _).contDiffOn
  have hF0 : F 0=f 0 := (clip_eq f 0 ⟨le_rfl,hA.le⟩).symm
  have hG0 : G 0=f 0 := by simp [G,expo]
  have hG1 : derivWithin G (Icc 0 A) 0 = derivWithin f (Icc 0 A) 0 := by
    have hh := (expo_deriv_zero (f 0) (slope f A)).hasDerivWithinAt.derivWithin
        ((uniqueDiffOn_Icc hA).uniqueDiffWithinAt (show (0:ℝ)∈Icc 0 A from ⟨le_rfl,hA.le⟩))
    change derivWithin G (Icc 0 A) 0 = (f 0)*slope f A at hh
    rw [hh,slope]; field_simp
  have hF1 : derivWithin F (Icc 0 A) 0 = derivWithin f (Icc 0 A) 0 := clip_deriv hA
  have idF : IdAt m (r+1) F L := clip_id hm hLd (raw_to_id hm id L)
  have idG : IdAt m (r+1) G L := expo_id m (r+1) hm _ _ _
  have hk : 1 ≤ K := (by omega : 1 ≤ 2).trans (cutoff_ge d)
  have hfg0 : F 0=G 0 := hF0.trans hG0.symm
  have hfg1 : derivWithin F (Icc 0 A) 0=derivWithin G (Icc 0 A) 0 := hF1.trans hG1.symm
  have hfg (S : ℝ) (hSL : S ≤ L) (hh : LocalAE F G S) : LocalAE f G S := by
    filter_upwards [hh,ae_restrict_mem measurableSet_Icc] with t ht ht'
    exact (clip_eq f t ⟨ht'.1,ht'.2.trans (hSL.trans hLA)⟩).trans ht
  rcases hs with ho|ho
  · have hord (t : ℝ) (ht : t∈Icc (0:ℝ) L) : G t ≤ F t := by
      exact (ho t ⟨ht.1,ht.2.trans hLB⟩).trans_eq (clip_eq f t ⟨ht.1,ht.2.trans hLA⟩)
    have hcoeff := zero_coeffs hA hk hFd hGd hfg0 hfg1
    have tay := taylor_all hA (hFd.sub hGd)
    obtain ⟨S,hS,hSL,hEq⟩ := signed_germ hm r hFC hGC hp hF0 hG0 hL hord idF idG hcoeff.1 hcoeff.2 tay
    exact ⟨S,hS,hfg S hSL hEq⟩
  · have hord (t : ℝ) (ht : t∈Icc (0:ℝ) L) : F t ≤ G t := by
      exact (clip_eq f t ⟨ht.1,ht.2.trans hLA⟩).symm.trans_le (ho t ⟨ht.1,ht.2.trans hLB⟩)
    have hcoeff := zero_coeffs hA hk hGd hFd hfg0.symm hfg1.symm
    have tay := taylor_all hA (hGd.sub hFd)
    obtain ⟨S,hS,hSL,hEq⟩ := signed_germ hm r hGC hFC hp hG0 hF0 hL hord idG idF hcoeff.1 hcoeff.2 tay
    exact ⟨S,hS,hfg S hSL hEq.symm⟩

theorem raw_characterization (titch : TitchmarshPrior) {m : ℕ} (hm : 1 ≤ m) (r : ℕ)
    {f : ℝ → ℝ} (pdf : Pdf f) (hp : 0 < f 0)
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hf : ContDiffOn ℝ (Cut (m+r+1)) f (Icc 0 A))
    (hs : OneSign f (expo (f 0) (slope f A)) B)
    (ident : RawId m (r+1) f) :
    f =ᵐ[volume.restrict (Ici (0:ℝ))] (fun x=>f 0*Real.exp (-(f 0)*x)) := by
  obtain ⟨S,hS,hlocal⟩ := finite_germ hm r hA hB hp hf hs ident
  have hglobal := propagate titch hm r (pdf_loc pdf) hp hS ident hlocal
  have hrate := normalize_expo pdf hp hglobal
  rw [hrate] at hglobal
  exact hglobal

end Maxima
