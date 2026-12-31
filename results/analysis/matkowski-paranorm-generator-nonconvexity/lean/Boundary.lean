import Functional
import Mathlib.Analysis.Real.Sqrt
noncomputable section
namespace Matk
open Set Filter
open scoped Topology

-- Known result verbatim in scope: Example 2.3 gives joint concavity of
-- the addition map for the specific unperturbed f0 on positive arguments.
def BaseAddition (z : Vec) : ℝ := f0 (invG f0_good z.1+invG f0_good z.2)
def ClassicalBaseConcavity : Prop :=
  ConcaveOn ℝ {z : Vec | 0<z.1 ∧ 0<z.2} BaseAddition

theorem positive_midpoint (prior : ClassicalBaseConcavity) {s1 t1 s2 t2 : ℝ}
    (hs1 : 0<s1) (ht1 : 0<t1) (hs2 : 0<s2) (ht2 : 0<t2) :
    (D0 s1 t1+D0 s2 t2)/2 ≤ D0 ((s1+s2)/2) ((t1+t2)/2) := by
  have hh:=prior.2 (x:=(s1,t1)) (y:=(s2,t2)) ⟨hs1,ht1⟩ ⟨hs2,ht2⟩
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ)+1/2=1)
  change (1/2:ℝ)*f0 (invG f0_good s1+invG f0_good t1)+(1/2:ℝ)*f0 (invG f0_good s2+invG f0_good t2) ≤ f0 (invG f0_good ((1/2:ℝ)*s1+(1/2:ℝ)*s2)+invG f0_good ((1/2:ℝ)*t1+(1/2:ℝ)*t2)) at hh
  rw [show (1/2:ℝ)*s1+(1/2:ℝ)*s2=(s1+s2)/2 by ring,
      show (1/2:ℝ)*t1+(1/2:ℝ)*t2=(t1+t2)/2 by ring] at hh
  unfold D0 D
  linarith

-- Explicit inverse of the base generator establishes continuity also
-- at boundary 0, rather than broadening the external prior silently.
def qexp (s : ℝ) := (s+Real.sqrt (s^2+4*s))/2
theorem qexp_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ qexp s := by unfold qexp; positivity
theorem qexp_correct {s : ℝ} (hs : 0 ≤ s) : invG f0_good s=qexp s := by
  have hq:=qexp_nonneg hs
  have hqs : f0 (qexp s)=s := by
    unfold f0
    apply (div_eq_iff (by positivity : 1+qexp s≠0)).2
    have hh := Real.sq_sqrt (show 0 ≤ s^2+4*s by positivity)
    unfold qexp
    nlinarith
  exact f0_good.inject (inv_nonneg _ _) hq (by rw [g_inv f0_good hs,hqs])
theorem qexp_cont : Continuous qexp := by unfold qexp; fun_prop

theorem D0_tendsto {α : Type*} {l : Filter α} {u v : α→ℝ} {s t : ℝ}
    (hu : Tendsto u l (𝓝 s)) (hv : Tendsto v l (𝓝 t))
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hpos : ∀ᶠ n in l,0 ≤ u n ∧ 0 ≤ v n) :
    Tendsto (fun n=>D0 (u n) (v n)) l (𝓝 (D0 s t)) := by
  have h1 : Tendsto (fun n=>qexp (u n)) l (𝓝 (qexp s)) := qexp_cont.continuousAt.tendsto.comp hu
  have h2 : Tendsto (fun n=>qexp (v n)) l (𝓝 (qexp t)) := qexp_cont.continuousAt.tendsto.comp hv
  have hq : 0 ≤ qexp s+qexp t := add_nonneg (qexp_nonneg hs) (qexp_nonneg ht)
  have hc : ContinuousAt f0 (qexp s+qexp t) := by
    unfold f0
    exact (continuousAt_id.pow 2).div (continuousAt_const.add continuousAt_id) (by positivity)
  have hh := ((hc.tendsto.comp (h1.add h2)).sub hu).sub hv
  have he : D0 s t=f0 (qexp s+qexp t)-s-t := by unfold D0 D; rw [qexp_correct hs,qexp_correct ht]
  rw [he]
  apply hh.congr'
  filter_upwards [hpos] with n hn
  unfold D0 D
  rw [qexp_correct hn.1,qexp_correct hn.2]; rfl

def δ (n : ℕ) : ℝ := (1+(n:ℝ))⁻¹
theorem δ_pos (n : ℕ) : 0<δ n := by unfold δ; positivity
theorem δ_limit : Tendsto δ atTop (𝓝 0) := by
  unfold δ
  exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)
theorem δ_shift (s : ℝ) : Tendsto (fun n=>s+δ n) atTop (𝓝 s) := by
  have hc : Tendsto (fun _ : ℕ=>s) atTop (𝓝 s) := tendsto_const_nhds
  simpa using hc.add δ_limit

theorem closed_midpoint (prior : ClassicalBaseConcavity) : BaseMidpointConcavity := by
  intro s1 t1 s2 t2 hs1 ht1 hs2 ht2
  have hL1 := D0_tendsto (δ_shift s1) (δ_shift t1) hs1 ht1
    (Eventually.of_forall fun n=>⟨by linarith [δ_pos n],by linarith [δ_pos n]⟩)
  have hL2 := D0_tendsto (δ_shift s2) (δ_shift t2) hs2 ht2
    (Eventually.of_forall fun n=>⟨by linarith [δ_pos n],by linarith [δ_pos n]⟩)
  have hL : Tendsto (fun n=>(D0 (s1+δ n) (t1+δ n)+D0 (s2+δ n) (t2+δ n))/2) atTop
      (𝓝 ((D0 s1 t1+D0 s2 t2)/2)) := (hL1.add hL2).div_const 2
  have hs : 0 ≤ (s1+s2)/2 := by positivity
  have ht : 0 ≤ (t1+t2)/2 := by positivity
  have hR:=D0_tendsto (δ_shift ((s1+s2)/2)) (δ_shift ((t1+t2)/2)) hs ht
    (Eventually.of_forall fun n=>⟨by linarith [δ_pos n],by linarith [δ_pos n]⟩)
  apply le_of_tendsto_of_tendsto' hL hR
  intro n
  have hh:=positive_midpoint prior (show 0<s1+δ n by linarith [δ_pos n])
    (show 0<t1+δ n by linarith [δ_pos n]) (show 0<s2+δ n by linarith [δ_pos n])
    (show 0<t2+δ n by linarith [δ_pos n])
  rwa [show ((s1+δ n)+(s2+δ n))/2=(s1+s2)/2+δ n by ring,
       show ((t1+δ n)+(t2+δ n))/2=(t1+t2)/2+δ n by ring] at hh

#print axioms Matk.positive_midpoint
#print axioms Matk.qexp_correct
#print axioms Matk.closed_midpoint
