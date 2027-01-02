import Core
import Mathlib.Topology.ContinuousMap.Compact
namespace NearIso
open Set Filter Topology
abbrev I := Icc (0:ℝ) 1
noncomputable def t0 : I := ⟨0,by norm_num⟩
noncomputable def t1 : I := ⟨1,by norm_num⟩
noncomputable def move (t : I) (x : X) : X := by
  classical
  exact if x = z 0 then base t else if H : ∃ n : ℕ, x = z (n+1) then z H.choose else x
@[simp] lemma move_zero (t : I) : move t (z 0) = base t := by simp [move]
lemma move_succ (t : I) (n : ℕ) : move t (z (n+1)) = z n := by
  classical
  have H0 : z (n+1) ≠ z 0 := fun h => by have E:=z_inj h; omega
  have H : ∃ j : ℕ, z (n+1)=z (j+1) := ⟨n,rfl⟩
  have E : H.choose = n := by have H' := z_inj H.choose_spec; omega
  simp [move,H0,H,E]
lemma move_fixed (t : I) (x : X) (hx : x ∉ range z) : move t x = x := by
  classical
  have H0 : x ≠ z 0 := fun E => hx ⟨0,E.symm⟩
  have H : ¬∃ n : ℕ, x = z (n+1) := by rintro ⟨n,e⟩; exact hx ⟨n+1,e.symm⟩
  simp [move,H0,H]
lemma move_base (s t : I) : move t (base s) = base s := by
  apply move_fixed
  rintro ⟨n,e⟩
  have E : h n=0 := congrArg (fun x : X=>x.val.2) e
  exact (h_pos n).ne' E
lemma base_dist (s t : I) : dist (base s) (base t) = dist s t := by
  change max (dist s.val t.val) (dist (0:ℝ) 0) = dist s.val t.val
  simp
lemma h_step (n : ℕ) : h n - h (n+1) ≤ h (n+1) := by
  have H : (0:ℝ) < (n:ℝ)+1 := by positivity
  have H' : (0:ℝ) < (n:ℝ)+1+1 := by positivity
  unfold h
  push_cast
  rw [sub_le_iff_le_add, ← two_mul]
  have E : (2:ℝ) / ((n:ℝ)+1+1) = 2*(1/((n:ℝ)+1+1)) := by ring
  rw [← E, div_le_div_iff₀ H H']
  nlinarith
lemma moved_dist (t : I) (x : X) (hx : x ≠ z 0) : dist (move t x) x ≤ x.val.2 := by
  by_cases H : x ∈ range z
  · obtain ⟨n,rfl⟩ := H
    cases n with
    | zero => contradiction
    | succ n =>
      rw [move_succ]
      change max (dist (0:ℝ) 0) (dist (h n) (h (n+1))) ≤ h (n+1)
      simp only [dist_self, Real.dist_eq, max_le_iff]
      exact ⟨(h_pos _).le,by rw [abs_of_nonneg (sub_nonneg.mpr (h_anti.antitone (Nat.le_succ n)))]; exact h_step n⟩
  · rw [move_fixed _ _ H,dist_self]
    exact (bounds x.property).2.1
lemma isolated_cont {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (g : A → B) (x : A) (hx : IsOpen ({x} : Set A)) : ContinuousAt g x := by
  apply (continuousAt_const (x:=x) (y:=g x)).congr_of_eventuallyEq
  filter_upwards [hx.mem_nhds (mem_singleton x)] with y hy
  exact congrArg g (mem_singleton_iff.mp hy)
lemma displacement_cont {A : Type*} [MetricSpace A] (g : A → A) (x : A)
    (v : A → ℝ) (hv : ContinuousAt v x) (hx : v x=0) (fix : g x=x)
    (H : ∀ᶠ y in 𝓝 x, dist (g y) y ≤ v y) : ContinuousAt g x := by
  rw [ContinuousAt,fix,Metric.tendsto_nhds]
  intro ε he
  have H1 : ∀ᶠ y in 𝓝 x, v y < ε/2 := hv.eventually (gt_mem_nhds (by rw [hx]; positivity))
  have H2 : ∀ᶠ y in 𝓝 x, dist y x < ε/2 := Metric.ball_mem_nhds _ (by positivity)
  filter_upwards [H,H1,H2] with y ha hb hc
  exact (dist_triangle (g y) y x).trans_lt (by linarith only [ha,hb,hc,he])
lemma move_cont (t : I) : Continuous (move t) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hp : 0 < x.val.2
  · exact isolated_cont (move t) x (isolated_of_pos x hp)
  have hz : x.val.2=0 := le_antisymm (not_lt.mp hp) (bounds x.property).2.1
  have hnot : x ∉ range z := by
    rintro ⟨n,e⟩
    have H := congrArg (fun x : X => x.val.2) e
    change h n=x.val.2 at H
    rw [hz] at H
    exact (h_pos n).ne' H
  have hx : x ≠ z 0 := fun E=>hnot ⟨0,E.symm⟩
  have A : ∀ᶠ y in 𝓝 x, y ≠ z 0 := isClosed_singleton.isOpen_compl.mem_nhds hx
  exact displacement_cont (move t) x (fun y : X=>y.val.2)
    (continuous_snd.comp continuous_subtype_val).continuousAt hz (move_fixed _ _ hnot)
    (A.mono fun y hy => moved_dist t y hy)
noncomputable def f (t : I) : C(X,X) := ⟨move t,move_cont t⟩
lemma f_dist (s t : I) : dist (f s) (f t) = dist s t := by
  apply le_antisymm
  · apply (ContinuousMap.dist_le dist_nonneg).mpr
    intro x
    by_cases H : x ∈ range z
    · obtain ⟨n,rfl⟩ := H
      cases n with
      | zero => change dist (move s (z 0)) (move t (z 0)) ≤ _; rw [move_zero,move_zero,base_dist]
      | succ n => change dist (move s (z (n+1))) (move t (z (n+1))) ≤ _; rw [move_succ,move_succ,dist_self]; positivity
    · change dist (move s x) (move t x) ≤ _
      rw [move_fixed _ _ H,move_fixed _ _ H,dist_self]
      positivity
  · simpa only [f,ContinuousMap.coe_mk,move_zero,base_dist] using (ContinuousMap.dist_apply_le_dist (f:=f s) (g:=f t) (z 0))
lemma f_cont : Continuous f := (isometry_iff_dist_eq.mpr f_dist).continuous
end NearIso
