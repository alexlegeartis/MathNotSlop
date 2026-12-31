import SparseLimit
open Filter
open scoped Topology
namespace Janson
theorem window_uniform {X : Type*} (P : ℕ → X → Prop)
    (offset mass : ℕ → X → ℝ) (eps : ℕ → ℝ) (c : ℝ)
    (he : Tendsto eps atTop (𝓝 0))
    (base : ℕ → X) (hb : ∀ n, P n (base n))
    (hz : Tendsto (fun n => offset n (base n)) atTop (𝓝 0))
    (llt : ∀ f : ℕ → X, (∀ n, P n (f n)) →
      Tendsto (fun n => offset n (f n)) atTop (𝓝 0) →
      Tendsto (fun n => mass n (f n)) atTop (𝓝 c))
    (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ n in atTop, ∀ x, P n x → |offset n x| ≤ eps n → |mass n x - c| < δ := by
  classical
  let Bad := fun (n : ℕ) (x : X) => P n x ∧ |offset n x| ≤ eps n ∧ δ ≤ |mass n x - c|
  have sel (n : ℕ) : ∃ x, P n x ∧ (x = base n ∨ Bad n x) ∧
      ((∃ y, Bad n y) → Bad n x) := by
    by_cases h : ∃ y, Bad n y
    · obtain ⟨y,hy⟩ := h
      exact ⟨y,hy.1,Or.inr hy,fun _ => hy⟩
    · exact ⟨base n,hb n,Or.inl rfl,fun z => (h z).elim⟩
  choose f hf using sel
  have ho : Tendsto (fun n => offset n (f n)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro r hr
    filter_upwards [Metric.tendsto_nhds.mp hz r hr, he.eventually (gt_mem_nhds hr)] with n hn en
    rcases (hf n).2.1 with h|h
    · simpa only [h] using hn
    · simpa only [Real.dist_eq, sub_zero] using h.2.1.trans_lt en
  filter_upwards [Metric.tendsto_nhds.mp (llt f (fun n => (hf n).1) ho) δ hd] with n hn
  intro x hx ex
  by_contra! h
  exact not_lt_of_ge ((hf n).2.2 ⟨x,hx,ex,h⟩).2.2 (by simpa only [Real.dist_eq] using hn)
end Janson
