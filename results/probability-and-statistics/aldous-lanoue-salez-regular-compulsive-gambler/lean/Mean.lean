import WordAverage
import RunGain
import Mathlib.Analysis.SpecificLimits.Basic

open Finset Filter Topology
open scoped BigOperators
namespace ALS

noncomputable def rootMean : ℝ :=
  ∑ a : RootIdx, if a.2.2.val < a.1.val+1 then (1/2:ℝ)^(a.1.val+2) else 0
noncomputable def baseMean (N : ℕ) : ℝ :=
  ∑ a : Fin 11 × Bool, (1/2:ℝ)^(a.1.val+3)*q (a.1.val+1) *
    ∑ j ∈ range N, tbar (a.1.val+1)^j
noncomputable def gainMean (N : ℕ) : ℝ :=
  ∑ a : Fin 5 × Fin 4 × Bool,
    (1/2:ℝ)^(a.1.val+1+(a.2.1.val+1)+2)*p (a.1.val+1)^(a.2.1.val+1) *
      ((∑ j ∈ range N,tbar (a.1.val+2)^j) - ∑ j ∈ range N,tbar (a.1.val+1)^j)

noncomputable def totalMean (N : ℕ) : ℝ := rootMean+baseMean N+gainMean N

theorem avg_wordLower (N : ℕ) : avgWord (fun w : Fin (N+16)→Bool=>wordLower N w)=totalMean N := by
  letI : NeZero (N+16) := ⟨by omega⟩
  let hm : N+16≤N+16 := le_rfl
  change expectation (fairLaw (N+16)) (fun w=>∑ z:Contrib N,wordTerm w z)=_
  rw [exp_sum]
  change (∑ z:Contrib N,avgWord (fun w:Fin (N+16)→Bool=>wordTerm w z))=_
  unfold totalMean rootMean baseMean gainMean
  simp only [Contrib,Fintype.sum_sum_type]
  have hr : (∑ a : RootIdx, avgWord (fun w:Fin (N+16)→Bool=>wordTerm w (.inl a : Contrib N))) = 
      ∑ a : RootIdx, if a.2.2.val<a.1.val+1 then (1/2:ℝ)^(a.1.val+2) else 0 := by
    apply sum_congr rfl
    rintro ⟨l,c,i⟩ _
    exact avg_root_term hm l c i
  rw [hr]
  have hb : (∑ a : BaseIdx N, avgWord (fun w:Fin (N+16)→Bool=>wordTerm w (.inr (.inl a) : Contrib N))) =
      baseMean N := by
    unfold BaseIdx baseMean
    simp only [Fintype.sum_prod_type,Fintype.sum_bool]
    apply sum_congr rfl
    intro l hl
    simp_rw [avg_base_term hm,← Finset.mul_sum,Fin.sum_univ_eq_sum_range]
  have hg : (∑ a : GainIdx N, avgWord (fun w:Fin (N+16)→Bool=>wordTerm w (.inr (.inr a) : Contrib N))) =
      gainMean N := by
    unfold GainIdx gainMean
    simp only [Fintype.sum_prod_type,Fintype.sum_bool]
    apply sum_congr rfl
    intro l hl
    apply sum_congr rfl
    intro k hk
    simp_rw [avg_gain_term hm,← Finset.mul_sum,Finset.sum_sub_distrib,Fin.sum_univ_eq_sum_range]
  rw [hb,hg]
  unfold baseMean gainMean
  ring

theorem tbar_range (l : ℕ) : 0≤tbar l ∧ tbar l<1 := by
  have hp : (0:ℝ)<(l:ℝ)+1 := by positivity
  have hq : q l<1 := by unfold q; exact (div_lt_one hp).2 (by linarith)
  have hn : 0≤q l := by unfold q; positivity
  unfold tbar; constructor <;> linarith

theorem tbar_ne (l : ℕ) : 2*((l:ℝ)+1)*(1-tbar l)=1 := by
  unfold tbar q
  have hn : (l:ℝ)+1≠0 := by positivity
  field_simp
  ring

theorem tendsto_geom (l : ℕ) :
    Tendsto (fun N:ℕ=>∑ j∈range N,tbar l^j) atTop (𝓝 (2*((l:ℝ)+1))) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (tbar_range l).1 (tbar_range l).2
  have hh := (tendsto_const_nhds (x:=(1:ℝ))).sub h
  have H := (tendsto_const_nhds (x:=2*((l:ℝ)+1))).mul hh
  simp only [sub_zero,mul_one] at H
  exact H.congr (fun N=>(RunGain.clock_sum (tbar l) _ (tbar_ne l) N).symm)

noncomputable def baseLim : ℝ :=
  ∑ a : Fin 11 × Bool, (1/2:ℝ)^(a.1.val+3)*q (a.1.val+1) * (2*((a.1.val+1:ℕ):ℝ)+2)
noncomputable def gainLim : ℝ :=
  ∑ a : Fin 5 × Fin 4 × Bool,
    (1/2:ℝ)^(a.1.val+1+(a.2.1.val+1)+2)*p (a.1.val+1)^(a.2.1.val+1) * 2
noncomputable def C : ℝ := rootMean+baseLim+gainLim

theorem base_limit : Tendsto baseMean atTop (𝓝 baseLim) := by
  unfold baseMean baseLim
  apply tendsto_finsetSum
  intro a _
  have h := (tendsto_const_nhds (x:=(1/2:ℝ)^(a.1.val+3)*q (a.1.val+1))).mul (tendsto_geom (a.1.val+1))
  convert h using 2 <;> ring

theorem gain_limit : Tendsto gainMean atTop (𝓝 gainLim) := by
  unfold gainMean gainLim
  apply tendsto_finsetSum
  intro a _
  have h := (tendsto_geom (a.1.val+2)).sub (tendsto_geom (a.1.val+1))
  have hh := (tendsto_const_nhds (x:=(1/2:ℝ)^(a.1.val+1+(a.2.1.val+1)+2)*p (a.1.val+1)^(a.2.1.val+1))).mul h
  have hEq : 2*((↑(a.1.val+2):ℝ)+1)-2*((↑(a.1.val+1):ℝ)+1)=2 := by push_cast; ring
  rw [hEq] at hh
  exact hh

theorem mean_limit : Tendsto totalMean atTop (𝓝 C) := by
  unfold totalMean C
  exact ((tendsto_const_nhds (x:=rootMean)).add base_limit).add gain_limit

theorem rootMean_eq : rootMean=∑ l:Fin 11, 2*((l.val+1:ℕ):ℝ)*(1/2:ℝ)^(l.val+2) := by
  classical
  unfold rootMean
  simp only [Fintype.sum_prod_type,Fintype.sum_bool]
  apply sum_congr rfl
  intro l hl
  have h : (∑ i:Fin 11, if i.val<l.val+1 then (1/2:ℝ)^(l.val+2) else 0)=
      ((l.val+1:ℕ):ℝ)*(1/2:ℝ)^(l.val+2) := by
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    have he : univ.filter (fun i:Fin 11=>i.val<l.val+1)=roots 11 (l.val+1) := by
      ext i
      simp [mem_roots]
    rw [he,roots_card (by omega)]
  rw [h]
  ring

theorem constant_strict : (2130794773:ℝ)/1000000000<C/2 := by
  unfold C baseLim gainLim
  rw [rootMean_eq]
  norm_num [Fintype.sum_prod_type,Fintype.sum_bool,Fin.sum_univ_succ,q,p]

end ALS
