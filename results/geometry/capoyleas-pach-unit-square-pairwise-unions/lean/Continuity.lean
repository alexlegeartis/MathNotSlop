import Algebra
import Mathlib.Tactic.FunProp

noncomputable section
namespace Squares
open Filter
open scoped Topology

theorem positive_nearby {P : ℝ → Prop} (h : ∀ᶠ v in 𝓝 (0:ℝ), P v) :
    ∃ v, 0<v ∧ P v := by
  obtain ⟨ε,hε,hball⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨ε/2, by positivity, hball ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity : 0<ε/2)]
  linarith

theorem good_near_eventually (F : ℝ → Config) (ε : ℝ)
    (ha : ContinuousAt (fun v => (F v).a) 0)
    (hb : ContinuousAt (fun v => (F v).b) 0)
    (hc : ContinuousAt (fun v => (F v).c) 0)
    (hd : ContinuousAt (fun v => (F v).d) 0)
    (hg : (F 0).good) (hn : (F 0).near ε) :
    ∀ᶠ v in 𝓝 (0:ℝ), (F v).good ∧ (F v).near ε := by
  rcases hg with ⟨ga,gb,gc,gd,gab,gcd⟩
  rcases hn with ⟨nab,ncd⟩
  have c0 : ContinuousAt (fun _ : ℝ => (0:ℝ)) 0 := continuousAt_const
  have c1 : ContinuousAt (fun _ : ℝ => (1:ℝ)) 0 := continuousAt_const
  have ce : ContinuousAt (fun _ : ℝ => ε) 0 := continuousAt_const
  have e1 := c0.eventually_lt ha ga
  have e2 := c0.eventually_lt hb gb
  have e3 := c0.eventually_lt hc gc
  have e4 := c0.eventually_lt hd gd
  have e5 := (ha.add hb).eventually_lt c1 gab
  have e6 := (hc.add hd).eventually_lt c1 gcd
  have e7 := (ha.add hb).eventually_lt ce nab
  have e8 := (hc.add hd).eventually_lt ce ncd
  filter_upwards [e1,e2,e3,e4,e5,e6,e7,e8] with v j1 j2 j3 j4 j5 j6 j7 j8
  exact ⟨⟨j1,j2,j3,j4,j5,j6⟩,⟨j7,j8⟩⟩

theorem perturb_continuity {s : ℝ} (hs : 0<s) (ht : 2*s<1) :
    ContinuousAt (fun v => (perturb s v).a) 0 ∧
    ContinuousAt (fun v => (perturb s v).b) 0 ∧
    ContinuousAt (fun v => (perturb s v).c) 0 ∧
    ContinuousAt (fun v => (perturb s v).d) 0 := by
  have hB : ContinuousAt (pertB s) 0 := by
    unfold pertB; fun_prop
  have hB0 : pertB s 0 ≠ 0 := by unfold pertB; linarith
  have hD : ContinuousAt (pertD s) 0 := continuousAt_const.div hB hB0
  have hb : ContinuousAt (pb s) 0 := continuousAt_const.sub hB
  have hd : ContinuousAt (pd s) 0 := continuousAt_const.sub hD
  have hP : ContinuousAt (prodBD s) 0 := hb.mul hd
  have hP0 : prodBD s 0 ≠ 0 := by
    rw [prodBD_zero (by linarith)]
    positivity
  have hx : ContinuousAt (fun v => 1+4*target s/prodBD s v) 0 :=
    continuousAt_const.add (continuousAt_const.div hP hP0)
  have hy : ContinuousAt (fun v => Real.sqrt (1+4*target s/prodBD s v)) 0 :=
    Real.continuous_sqrt.continuousAt.comp hx
  have hK : ContinuousAt (K s) 0 := (continuousAt_const.add hy).div_const 2
  exact ⟨continuousAt_const.sub (hb.mul hK),hb,continuousAt_const.sub (hd.mul hK),hd⟩

theorem base_good {s : ℝ} (hs : 0<s) (ht : 2*s<1) : (base s).good := by
  unfold base Config.good; dsimp
  exact ⟨hs,hs,hs,hs,by linarith,by linarith⟩

theorem base_near {s ε : ℝ} (ht : 2*s<ε) : (base s).near ε := by
  unfold base Config.near; dsimp
  exact ⟨by linarith,by linarith⟩

theorem perturb_near {s ε : ℝ} (hs : 0<s) (ht : 2*s<1) (he : 2*s<ε) :
    ∃ v, 0<v ∧ (perturb s v).good ∧ (perturb s v).near ε := by
  rcases perturb_continuity hs ht with ⟨ha,hb,hc,hd⟩
  apply positive_nearby
  apply good_near_eventually (perturb s) ε ha hb hc hd
  · rw [perturb_zero hs ht]; exact base_good hs ht
  · rw [perturb_zero hs ht]; exact base_near he

end Squares
