import BarNatan.Equations

/-! Continuation from the ordinary domain, including the converse direction. -/
noncomputable section
open Real Filter
open scoped Topology
namespace BarNatan

lemma Analytic.cont {f : Fn} (hf : Analytic f) : Continuous f :=
  continuous_iff_continuousAt.mpr fun z => (hf z).continuousAt

lemma Analytic.flip {f : Fn} (hf : Analytic f) : Analytic (fun z => f z.swap) :=
  fun _ => (hf _).comp (analyticAt_snd.prod analyticAt_fst)

lemma analytic_s : Analytic s := fun _ => analyticAt_fst.fun_add analyticAt_snd

lemma analytic_t : Analytic t := fun _ =>
  (analyticAt_fst.fun_sub analyticAt_snd).fun_div analyticAt_const (by norm_num)

lemma analytic_weight {a b : Fn} (ha : Analytic a) (hb : Analytic b) :
    Analytic (weight a b) :=
  fun z => (analyticAt_fst.fun_mul (ha z)).fun_add (analyticAt_snd.fun_mul (hb z))

lemma analytic_A : Analytic (fun z => A z.1 z.2) :=
  fun z => ((analytic_B _).comp analyticAt_fst).fun_div
    ((analytic_B _).comp (analytic_s z)) (B_pos _).ne'

lemma dense_ne {f : Fn} (hf : Analytic f) {w : Plane} (hw : f w ≠ 0) :
    Dense {z | f z ≠ 0} := by
  intro z
  apply mem_closure_iff_frequently.mpr
  intro h
  have hz : f =ᶠ[𝓝 z] (fun _ => 0) := h.mono fun _ h' => not_not.mp h'
  have h₁ : AnalyticOnNhd ℝ f Set.univ := fun z _ => hf z
  have h₂ : AnalyticOnNhd ℝ (fun _ : Plane => (0 : ℝ)) Set.univ := fun _ _ => analyticAt_const
  exact hw (congrFun (h₁.eq_of_eventuallyEq h₂ hz) w)

lemma dense_ext {D : Set Plane} (hd : Dense D) {f g : Fn} (hf : Continuous f)
    (hg : Continuous g) (he : ∀ z ∈ D, f z = g z) : f = g :=
  funext fun z => closure_minimal (t := {z | f z = g z})
    (fun w hw => he w hw) (isClosed_eq hf hg) (hd z)

lemma dense_s : Dense {z | s z ≠ 0} :=
  dense_ne analytic_s (w := (1,0)) (by norm_num [s])

lemma dense_y : Dense {z : Plane | z.2 ≠ 0} :=
  dense_ne (f := Prod.snd) (fun _ => analyticAt_snd) (w := (0,1)) one_ne_zero

lemma dense_regular {a b : Fn} (ha : Analytic a) (hb : Analytic b)
    {w : Plane} (hw : weight a b w ≠ 0) : Dense {z | Regular a b z} := by
  have hx := dense_ne (f := Prod.fst) (fun _ => analyticAt_fst) (w := (1,0)) one_ne_zero
  have hu := analytic_weight ha hb
  have hv := dense_ne hu.flip (w := w.swap) (by simpa using hw)
  exact hx.inter_of_isOpen_left (dense_y.inter_of_isOpen_left
    (dense_s.inter_of_isOpen_left ((dense_ne hu hw).inter_of_isOpen_left hv
      (isOpen_ne_fun hu.cont continuous_const)) (isOpen_ne_fun analytic_s.cont continuous_const))
    (isOpen_ne_fun continuous_snd continuous_const)) (isOpen_ne_fun continuous_fst continuous_const)

theorem Solution.dense {a b : Fn} (h : Solution a b) : Dense {z | Regular a b z} := by
  obtain ⟨w, hw⟩ := h.nonempty
  exact dense_regular h.left h.right hw.2.2.2.1

lemma Regular.flip {a b : Fn} {z : Plane} (h : Regular a b z) : Regular a b z.swap :=
  ⟨h.2.1, h.1, by rw [s_swap]; exact h.2.2.1, h.2.2.2.2, h.2.2.2.1⟩

lemma Printed.normal {a b : Fn} (h : Printed a b) {z : Plane} (hz : Regular a b z) :
    N (s z) (a z) (weight a b z) = A z.1 z.2 := by
  obtain ⟨hx, _, hs, hu, _⟩ := hz
  have he : exp (s z) - 1 ≠ 0 := sub_ne_zero.mpr (fun h => hs (exp_injective (h.trans exp_zero.symm)))
  exact (first_iff rfl hu hs hx).mp ((h z).1 (mul_ne_zero hs hu) (mul_ne_zero hx he))

theorem Solution.reduced {a b : Fn} (h : Solution a b) : Reduced a b := by
  have hu := analytic_weight h.left h.right
  have hn : Analytic (fun z => N (s z) (a z) (weight a b z)) := fun z =>
    (hu z).neg.rexp.fun_add (((analytic_s z).fun_mul (h.left z)).fun_mul
      ((analytic_B _).comp (hu z).neg))
  have h₁ := dense_ext h.dense hn.cont analytic_A.cont (fun _ => h.equations.normal)
  have h₂ : (fun z => weight a b z.swap) = fun z => weight a b z + t z := by
    refine dense_ext h.dense hu.flip.cont (hu.cont.add analytic_t.cont) ?_
    intro z hz
    change Regular a b z at hz
    obtain ⟨hx, _, hs, h₀, hv⟩ := hz
    exact ((second_iff rfl rfl h₀ hv hs (congrFun h₁ z) (congrFun h₁ z.swap)).mp
      ((h.equations z).2 (mul_ne_zero hs h₀) hv)).resolve_left hx
  exact fun z => ⟨congrFun h₁ z, congrFun h₂ z⟩

lemma Reduced.boundary {a b : Fn} (h : Reduced a b) (x : ℝ) :
    exp (-weight a b (x, -x)) = B x := by
  simpa [N, A, s] using (h (x, -x)).1

lemma B_one_ne : B 1 ≠ 1 := by
  have h := mul_B 1
  linarith [Real.add_one_lt_exp (one_ne_zero : (1:ℝ) ≠ 0)]

theorem Reduced.solution {a b : Fn} (h : Reduced a b) (ha : Analytic a) (hb : Analytic b) :
    Solution a b := by
  have hw : weight a b (1,-1) ≠ 0 := by
    intro he
    exact B_one_ne (by rw [← h.boundary, he, neg_zero, exp_zero])
  exact ⟨ha, hb, (dense_regular ha hb hw).nonempty, h.printed⟩

theorem solution_iff (a b : Fn) : Solution a b ↔ Analytic a ∧ Analytic b ∧ Reduced a b :=
  ⟨fun h => ⟨h.left, h.right, h.reduced⟩, fun ⟨ha,hb,h⟩ => h.solution ha hb⟩

end BarNatan
