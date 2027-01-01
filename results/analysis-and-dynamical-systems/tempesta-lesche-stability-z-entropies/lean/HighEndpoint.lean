import HighNorm
import Mathlib.Topology.UniformSpace.HeineCantor

namespace ZE
open Set Filter
open scoped BigOperators Topology

/-- Boundedness below on positive reals is equivalent to finite L(0+)
    by monotonicity. The exact limit and extension are proved below. -/
def FiniteEndpoint (G:GroupLog) : Prop:=BddBelow (G.L '' Ioi 0)
noncomputable def lower (G:GroupLog) : ℝ:=sInf (G.L '' Ioi 0)
noncomputable def F (G:GroupLog) (α z:ℝ) : ℝ:=if 0<z then G.L (z^α) else lower G

lemma lower_le_L (G:GroupLog) (B:FiniteEndpoint G) {x:ℝ} (hx:0<x) :
    lower G≤G.L x:=csInf_le B ⟨x,hx,rfl⟩
lemma lower_neg (G:GroupLog) (B:FiniteEndpoint G) : lower G<0:=
  (lower_le_L G B (by norm_num : (0:ℝ)<1/2)).trans_lt (L_neg (by norm_num) (by norm_num))

lemma near_lower (G:GroupLog) {ε:ℝ} (hε:0<ε) :
    ∃ x:ℝ,0<x ∧ G.L x<lower G+ε:=by
  have H:(G.L '' Ioi (0:ℝ)).Nonempty:=⟨G.L 1,1,(show (1:ℝ)∈Ioi 0 by norm_num),rfl⟩
  have hlt : sInf (G.L '' Ioi (0:ℝ)) < lower G+ε:=by change lower G < lower G+ε;linarith
  obtain ⟨_,⟨x,hx,rfl⟩,hh⟩:=exists_lt_of_csInf_lt H hlt
  exact ⟨x,hx,hh⟩

lemma lower_tendsto (G:GroupLog) (B:FiniteEndpoint G) :
    Tendsto G.L (𝓝[>] (0:ℝ)) (𝓝 (lower G)):=by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨x,hx,hL⟩:=near_lower G hε
  have H:(Ioo (0:ℝ) x)∈𝓝[>] (0:ℝ):=Ioo_mem_nhdsGT hx
  filter_upwards [H] with y hy
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (lower_le_L G B hy.1))]
  have I:=G.strictMono_pos.monotoneOn hy.1 hx hy.2.le
  linarith

lemma F_bounds (G:GroupLog) (B:FiniteEndpoint G) {α z:ℝ} (ha:0<α) (hz:0≤z) (hz1:z≤1) :
    lower G≤F G α z ∧ F G α z≤0:=by
  unfold F
  split
  · rename_i h
    exact ⟨lower_le_L G B (Real.rpow_pos_of_pos h _),
      L_nonpos (Real.rpow_pos_of_pos h _) (Real.rpow_le_one hz hz1 ha.le)⟩
  · exact ⟨le_rfl,(lower_neg G B).le⟩

lemma F_continuous (G:GroupLog) (B:FiniteEndpoint G) {α:ℝ} (ha:0<α) :
    ContinuousOn (F G α) (Icc 0 1):=by
  intro z hz
  have hz0:0≤z:=hz.1
  rcases hz0.eq_or_lt with he|hpos
  · subst z
    apply Metric.continuousWithinAt_iff.mpr
    intro ε hε
    obtain ⟨x,hx,hL⟩:=near_lower G hε
    let δ:=x^(1/α)
    have hδ:0<δ:=Real.rpow_pos_of_pos hx _
    refine ⟨δ,hδ,?_⟩
    intro y hy hd
    rw [Real.dist_eq,sub_zero,abs_of_nonneg hy.1] at hd
    have H:=F_bounds G B ha hy.1 hy.2
    have E:F G α 0=lower G:=by simp [F]
    rw [Real.dist_eq,E,abs_of_nonneg (sub_nonneg.mpr H.1)]
    by_cases h:0<y
    · have hY: y^α<x:=by
        have I:=Real.rpow_lt_rpow hy.1 hd ha
        change y^α<(x^(1/α))^α at I
        rw [←Real.rpow_mul hx.le,show 1/α*α=1 by field_simp,Real.rpow_one] at I
        exact I
      have hh:=G.strictMono_pos.monotoneOn (Real.rpow_pos_of_pos h _) hx hY.le
      unfold F
      rw [if_pos h]
      linarith
    · have hy0:y=0:=le_antisymm (le_of_not_gt h) hy.1
      rw [hy0,E,sub_self]
      exact hε
  · have C₁:ContinuousAt (fun x:ℝ=>x^α) z:=Real.continuousAt_rpow_const _ _ (Or.inr ha.le)
    have C₂:ContinuousAt G.L (z^α):=G.continuous_pos.continuousAt
      (isOpen_Ioi.mem_nhds (Real.rpow_pos_of_pos hpos α))
    have C:ContinuousAt (fun x:ℝ=>G.L (x^α)) z:=by
      exact C₂.tendsto.comp C₁.tendsto
    apply ContinuousAt.continuousWithinAt
    apply C.congr
    filter_upwards [Ioi_mem_nhds hpos] with y hy
    simp [F,show 0<y from hy]

noncomputable def Fvalues (G:GroupLog) (α t:ℝ) : Set ℝ:=
  {r|∃ u∈Icc (0:ℝ) 1,∃ v∈Icc (0:ℝ) 1,|u-v|≤t ∧ |F G α u-F G α v|=r}
noncomputable def Fmod (G:GroupLog) (α t:ℝ) : ℝ:=sSup (Fvalues G α t)

lemma Fvalues_nonempty (G:GroupLog) (α:ℝ) {t:ℝ} (ht:0≤t) : (Fvalues G α t).Nonempty:=by
  refine ⟨0,0,by norm_num,0,by norm_num,?_ ,?_⟩ <;> simpa using ht

lemma Fvalues_bdd (G:GroupLog) (B:FiniteEndpoint G) {α:ℝ} (ha:0<α) (t:ℝ) :
    BddAbove (Fvalues G α t):=by
  refine ⟨-lower G,?_⟩
  rintro r ⟨u,hu,v,hv,ht,rfl⟩
  have H:=F_bounds G B ha hu.1 hu.2
  have J:=F_bounds G B ha hv.1 hv.2
  exact abs_le.mpr ⟨by linarith [H.1,H.2,J.1,J.2],by linarith [H.1,H.2,J.1,J.2]⟩
lemma Fmod_le (G:GroupLog) {α t B:ℝ} (ht:0≤t)
    (H:∀ u∈Icc (0:ℝ) 1,∀ v∈Icc (0:ℝ) 1,|u-v|≤t → |F G α u-F G α v|≤B) :
    Fmod G α t≤B:=by
  apply csSup_le (Fvalues_nonempty G α ht)
  rintro r ⟨u,hu,v,hv,ht,rfl⟩
  exact H u hu v hv ht
lemma Fdiff_le_mod (G:GroupLog) (B:FiniteEndpoint G) {α t u v:ℝ} (ha:0<α)
    (hu:u∈Icc 0 1) (hv:v∈Icc 0 1) (ht:|u-v|≤t) :
    |F G α u-F G α v|≤Fmod G α t:=le_csSup (Fvalues_bdd G B ha t) ⟨u,hu,v,hv,ht,rfl⟩

lemma Fmod_nonneg (G:GroupLog) (B:FiniteEndpoint G) {α t:ℝ} (ha:0<α) (ht:0≤t) :
    0≤Fmod G α t:=by
  have H:=Fdiff_le_mod G B ha (show (0:ℝ)∈Icc 0 1 by norm_num) (show (0:ℝ)∈Icc 0 1 by norm_num)
    (show |(0:ℝ)-0|≤t by simpa using ht)
  simpa using H

lemma Fmod_small (G:GroupLog) (B:FiniteEndpoint G) {α:ℝ} (ha:0<α) {ε:ℝ} (hε:0<ε) :
    ∃ δ:ℝ,0<δ ∧ Fmod G α δ≤ε:=by
  have U:=Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (F_continuous G B ha))
  obtain ⟨δ,hδ,H⟩:=U ε hε
  refine ⟨δ/2,by positivity,?_⟩
  apply Fmod_le G (by positivity)
  intro u hu v hv ht
  have I:=H u hu v hv (show dist u v<δ by rw [Real.dist_eq];linarith)
  simpa [Real.dist_eq] using I.le
end ZE
