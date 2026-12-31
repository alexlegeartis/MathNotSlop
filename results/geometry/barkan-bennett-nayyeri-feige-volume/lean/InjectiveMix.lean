import HilbertTarget
import GeneralMetric
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Topology.Instances.Matrix
namespace BBN
open Matrix Set
open scoped RealInnerProductSpace

variable {Y : Type*} [MetricSpace Y]

theorem finite_injective_scalar [Fintype Y] : ∃ h : Y→ℝ, Contract h ∧ Function.Injective h := by
  obtain ⟨ε,hε,hsep⟩ := finite_separation (Y:=Y)
  let N := Fintype.card Y
  let e := Fintype.equivFin Y
  let a := ε/(N+1:ℝ)
  have ha : 0<a := div_pos hε (by positivity)
  let h : Y→ℝ := fun x=>a*(e x).val
  have hb (x : Y) : 0≤h x ∧ h x≤ε := by
    have H : ((e x).val:ℝ)<(N:ℝ) := by exact_mod_cast (e x).isLt
    refine ⟨by unfold h; positivity,?_⟩
    change a*((e x).val:ℝ)≤ε
    calc
      _ ≤ a*(N+1:ℝ) := mul_le_mul_of_nonneg_left (by linarith) ha.le
      _ = ε := by unfold a; field_simp
  refine ⟨h,?_,?_⟩
  · intro x y
    by_cases hxy : x=y
    · subst y; simp
    · rw [Real.dist_eq,abs_le]
      have H := hsep x y hxy
      constructor <;> linarith [(hb x).1,(hb x).2,(hb y).1,(hb y).2]
  · intro x y hxy
    apply e.injective
    apply Fin.ext
    have H : a*((e x).val:ℝ)=a*((e y).val:ℝ) := hxy
    exact_mod_cast (mul_left_cancel₀ (ne_of_gt ha) H)

abbrev MixSpace (d : Nat) := WithLp 2 (ED d × ℝ)

noncomputable def mixMap {d : Nat} (f : Y→ED d) (h : Y→ℝ) (t : ℝ) (x : Y) : MixSpace d :=
    WithLp.toLp 2 ((1-t) • f x,t • h x)

theorem mix_dist_sq {d : Nat} (f : Y→ED d) (h : Y→ℝ) (t : ℝ) (x y : Y) :
    dist (mixMap f h t x) (mixMap f h t y)^2 =
       (1-t)^2*dist (f x) (f y)^2 + t^2*dist (h x) (h y)^2 := by
  rw [dist_eq_norm,WithLp.prod_norm_sq_eq_of_L2]
  simp only [WithLp.sub_fst,WithLp.sub_snd,mixMap,WithLp.toLp_fst,WithLp.toLp_snd,
    ←smul_sub,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,dist_eq_norm]

theorem mix_contract {d : Nat} (f : Y→ED d) (h : Y→ℝ) (hf : Contract f) (hh : Contract h)
    (t : ℝ) (ht0 : 0≤t) (ht1 : t≤1) : Contract (mixMap f h t) := by
  intro x y
  apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
  rw [mix_dist_sq]
  have Hf := pow_le_pow_left₀ dist_nonneg (hf x y) 2
  have Hh := pow_le_pow_left₀ dist_nonneg (hh x y) 2
  have A := mul_le_mul_of_nonneg_left Hf (sq_nonneg (1-t))
  have B := mul_le_mul_of_nonneg_left Hh (sq_nonneg t)
  have ht : (1-t)^2+t^2≤1 := by nlinarith [mul_nonneg ht0 (sub_nonneg.mpr ht1)]
  have C := mul_le_mul_of_nonneg_right ht (sq_nonneg (dist x y))
  nlinarith

theorem mix_injective {d : Nat} (f : Y→ED d) (h : Y→ℝ) (hh : Function.Injective h)
    (t : ℝ) (ht : 0<t) : Function.Injective (mixMap f h t) := by
  intro x y he
  apply hh
  have H := congrArg (fun v : MixSpace d=>v.snd) he
  change t*h x=t*h y at H
  exact mul_left_cancel₀ (ne_of_gt ht) H

theorem mix_gram {d : Nat} (f : Y→ED d) (h : Y→ℝ) (s : Fin (d+1)→Y) (t : ℝ)
    (i j : Fin d) : (Matrix.gram ℝ (edges (mixMap f h t ∘ s))) i j =
      (1-t)^2*(Matrix.gram ℝ (edges (f ∘ s))) i j+t^2*(Matrix.gram ℝ (edges (h ∘ s))) i j := by
  simp only [Matrix.gram_apply,edges,Function.comp_apply,WithLp.prod_inner_apply,WithLp.ofLp_fst,WithLp.ofLp_snd,
    WithLp.sub_fst,WithLp.sub_snd,mixMap,WithLp.toLp_fst,WithLp.toLp_snd,←smul_sub,real_inner_smul_left,real_inner_smul_right]
  ring

theorem continuous_mix_volume {d : Nat} (f : Y→ED d) (h : Y→ℝ) (s : Fin (d+1)→Y) :
    Continuous (fun t : ℝ=>volume (mixMap f h t ∘ s)) := by
  unfold volume rawVolume
  apply Continuous.div_const
  apply Real.continuous_sqrt.comp
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i j
  simp_rw [mix_gram]
  fun_prop

theorem mix_zero_volume {d : Nat} (f : Y→ED d) (h : Y→ℝ) (s : Fin (d+1)→Y) :
    volume (mixMap f h 0 ∘ s)=volume (f ∘ s) := by
  apply volume_eq_of_gram_eq
  ext i j
  rw [mix_gram]
  simp

noncomputable def injectiveL2Values (d : Nat) (s : Fin (d+1)→Y) : Set ℝ :=
    {v | ∃ f : Y→L2, Contract f ∧ Function.Injective f ∧ v=volume (f ∘ s)}

noncomputable def injectiveL2AV (d : Nat) (s : Fin (d+1)→Y) : ℝ :=
    sSup (injectiveL2Values d s)

theorem injectiveL2_subset (d : Nat) (s : Fin (d+1)→Y) :
    injectiveL2Values d s⊆L2Values d s := by
  rintro v ⟨f,hf,_,rfl⟩
  exact ⟨f,hf,rfl⟩

theorem injective_mix_member {d : Nat} (f : Y→ED d) (h : Y→ℝ) (hf : Contract f) (hh : Contract h)
    (hinj : Function.Injective h) (s : Fin (d+1)→Y) (t : ℝ) (ht0 : 0<t) (ht1 : t≤1) :
    volume (mixMap f h t ∘ s)∈injectiveL2Values d s := by
  let A := finiteToL2 (MixSpace d)
  let g : Y→L2 := A ∘ mixMap f h t
  refine ⟨g,?_,A.injective.comp (mix_injective f h hinj t ht0),?_⟩
  · intro x y
    exact by simpa [g,A.isometry.dist_eq] using mix_contract f h hf hh t ht0.le ht1 x y
  · exact (volume_linearIsometry A (mixMap f h t ∘ s)).symm

theorem injectiveL2AV_eq [Fintype Y] (d : Nat) (hd : 0<d) (s : Fin (d+1)→Y) :
    injectiveL2AV d s=AV d s := by
  obtain ⟨h,hh,hinj⟩ := finite_injective_scalar (Y:=Y)
  have hb : BddAbove (injectiveL2Values d s) := by
    apply BddAbove.mono (injectiveL2_subset d s)
    rw [L2Values_eq d hd]
    exact ambient_bdd d hd s
  apply le_antisymm
  · unfold injectiveL2AV
    apply csSup_le
    · exact ⟨_,injective_mix_member (fun _=>0) h (contract_const _) hh hinj s 1 (by norm_num) (by norm_num)⟩
    · rintro v ⟨f,hf,_,rfl⟩
      exact arbitrary_volume_le_AV d hd s f hf
  · apply AV_le
    intro f hf
    let V := fun t : ℝ=>volume (mixMap f h t ∘ s)
    have hV : Continuous V := continuous_mix_volume f h s
    have hzero : V 0=volume (f ∘ s) := mix_zero_volume f h s
    have hbnd (t : ℝ) (ht0 : 0<t) (ht1 : t≤1) : V t ≤ injectiveL2AV d s :=
      le_csSup hb (injective_mix_member f h hf hh hinj s t ht0 ht1)
    rw [←hzero]
    by_contra! H
    obtain ⟨δ,hδ,hclose⟩ := Metric.continuousAt_iff.mp (hV.continuousAt (x:=0))
      (V 0-injectiveL2AV d s) (sub_pos.mpr H)
    let t := min (δ/2) (1/2)
    have ht0 : 0<t := lt_min (by positivity) (by norm_num)
    have ht1 : t≤1 := (min_le_right _ _).trans (by norm_num)
    have htd : dist t 0<δ := by
      rw [Real.dist_eq,sub_zero,abs_of_pos ht0]
      exact (min_le_left _ _).trans_lt (by linarith)
    have hc := hclose htd
    rw [Real.dist_eq] at hc
    linarith [(abs_lt.mp hc).1,hbnd t ht0 ht1]

theorem injectiveL2AV_eq_L2AV [Fintype Y] (d : Nat) (hd : 0<d) (s : Fin (d+1)→Y) :
    injectiveL2AV d s=L2AV d s := by rw [injectiveL2AV_eq d hd,L2AV_eq d hd]

#print axioms injectiveL2AV_eq
end BBN
