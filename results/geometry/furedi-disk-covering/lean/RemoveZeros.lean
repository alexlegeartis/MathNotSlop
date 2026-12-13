import PaidShave
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.Cofinite

namespace OSP.Furedi

open Filter Set
open scoped Topology

theorem shrink_point (x : XY) (hx : unitDisk x) :
    ∃ ys : ℕ → XY, Function.Injective ys ∧
      (∀ n, unitDisk (ys n)) ∧ Tendsto ys atTop (𝓝 x) := by
  let T (n : ℕ) : ℝ := 1/(↑n+1)
  have tlim : Tendsto T atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have tpos (n : ℕ) : 0 < T n := by unfold T; positivity
  have tle (n : ℕ) : T n ≤ 1 := by
    apply (div_le_iff₀ (show (0:ℝ) < ↑n+1 by positivity)).2
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  have tinj : Function.Injective T := by
    intro m n e
    unfold T at e
    have q := (div_eq_div_iff (show (↑m+1 : ℝ) ≠ 0 by positivity)
      (show (↑n+1 : ℝ) ≠ 0 by positivity)).mp e
    have r : (m:ℝ)=(n:ℝ) := by linarith
    exact_mod_cast r
  by_cases e : x = (0,0)
  · subst x
    refine ⟨fun n => (T n,0),?_,?_,?_⟩
    · intro m n e
      exact tinj (congrArg Prod.fst e)
    · intro n
      unfold unitDisk
      dsimp
      nlinarith [mul_nonneg (sub_nonneg.mpr (tle n)) (show (0:ℝ)≤1+T n by linarith [tpos n])]
    · exact tlim.prodMk_nhds tendsto_const_nhds
  · let Q n := 1-T n
    have qlim : Tendsto Q atTop (𝓝 1) := by
      simpa [Q] using (tendsto_const_nhds.sub tlim : Tendsto (fun n => (1:ℝ)-T n) atTop (𝓝 (1-0)))
    refine ⟨fun n => (Q n*x.1,Q n*x.2),?_,?_,?_⟩
    · intro m n eq
      apply tinj
      by_cases h : x.1=0
      · have h' : x.2≠0 := by
          intro h2; apply e
          exact Prod.ext h h2
        have v := congrArg Prod.snd eq
        dsimp [Q] at v
        have p : (T m-T n)*x.2=0 := by nlinarith only [v]
        rcases mul_eq_zero.mp p with zz|zz
        · linarith
        · exact False.elim (h' zz)
      · have v := congrArg Prod.fst eq
        dsimp [Q] at v
        have p : (T m-T n)*x.1=0 := by nlinarith only [v]
        rcases mul_eq_zero.mp p with zz|zz
        · linarith
        · exact False.elim (h zz)
    · intro n
      have z0 : 0 ≤ Q n := by dsimp [Q]; linarith [tle n]
      have z1 : Q n ≤ 1 := by dsimp [Q]; linarith [tpos n]
      have e : (Q n)^2≤1 := by nlinarith [mul_nonneg (sub_nonneg.mpr z1) (show (0:ℝ)≤1+Q n by linarith)]
      calc
        (Q n*x.1)^2+(Q n*x.2)^2 = (Q n)^2*(x.1^2+x.2^2) := by ring
        _ ≤ (Q n)^2*1 := mul_le_mul_of_nonneg_left hx (sq_nonneg _)
        _ ≤ 1 := by simpa using e
    · have h1 := (qlim.mul_const x.1)
      have h2 := (qlim.mul_const x.2)
      simpa using h1.prodMk_nhds h2

theorem cover_filter_nonzero {rs : List ℝ} (c : Coverable rs unitDisk) :
    Coverable (rs.filter (·≠0)) unitDisk := by
  classical
  obtain ⟨ds,heq,hC⟩ := c
  let keep : Disk → Bool := fun d => decide (d.radius≠0)
  refine ⟨ds.filter keep,?_,?_⟩
  · rw [← heq]
    simp [keep,List.filter_map,Function.comp_def]
  intro x hx
  obtain ⟨ys,hyinj,hyD,hlim⟩ := shrink_point x hx
  have hFreq : ∃ᶠ n in atTop, ∃ d ∈ ds.toFinset, sqdist (ys n) d.center≤d.radius^2 :=
    (Filter.Eventually.of_forall fun n => by simpa using hC (ys n) (hyD n)).frequently
  obtain ⟨d,hd,hf⟩ := (Finset.frequently_exists ds.toFinset).mp hFreq
  have hn : d.radius≠0 := by
    intro e
    have f : ∃ᶠ n in atTop, ys n=d.center := hf.mono fun n h => by
      apply Prod.ext
      · dsimp [sqdist] at h; rw [e] at h; nlinarith [sq_nonneg ((ys n).2-d.center.2)]
      · dsimp [sqdist] at h; rw [e] at h; nlinarith [sq_nonneg ((ys n).1-d.center.1)]
    obtain ⟨n,hn⟩ := f.exists
    have q : ∀ᶠ k in atTop, n<k := eventually_gt_atTop n
    obtain ⟨m,hm,hm'⟩ := (f.and_eventually q).exists
    exact (ne_of_lt hm') (hyinj (hn.trans hm.symm))
  have C : Continuous (fun z : XY => sqdist z d.center) := by unfold sqdist; fun_prop
  have hh := C.continuousAt.tendsto.comp hlim
  have hineq : sqdist x d.center≤d.radius^2 :=
    le_of_tendsto_of_frequently hh hf
  exact ⟨d,List.mem_filter.mpr ⟨List.mem_toFinset.mp hd,by simp [keep,hn]⟩,hineq⟩

#print axioms cover_filter_nonzero
end OSP.Furedi
