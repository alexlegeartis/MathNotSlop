import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic
open Filter Topology
namespace Spacing
def Phase (z : ℕ→ℝ) (m : ℕ→ℕ) (L c D : ℝ) :=
  Tendsto (fun n => (z n-L*((m n:ℝ)+c))*((m n:ℝ)+c)) atTop (𝓝 D)
lemma grow {m : ℕ→ℕ} (hm : Tendsto m atTop atTop) (c : ℝ) :
    Tendsto (fun n => (m n:ℝ)+c) atTop atTop :=
  tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp hm)
lemma small {z : ℕ→ℝ} {m : ℕ→ℕ} {L c D : ℝ} (hm : Tendsto m atTop atTop)
    (hz : Phase z m L c D) :
    Tendsto (fun n => z n-L*((m n:ℝ)+c)) atTop (𝓝 0) := by
  unfold Phase at hz
  refine (hz.div_atTop (grow hm c)).congr' ?_
  filter_upwards [(grow hm c).eventually (eventually_gt_atTop 0)] with n hn
  exact mul_div_cancel_right₀ _ (ne_of_gt hn)
lemma int_limit {f : ℕ→ℤ} {a : ℝ} (h : Tendsto (fun n => (f n : ℝ)) atTop (𝓝 a)) :
    ∀ᶠ n in atTop, (f n : ℝ) = a := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.eventually (Ioo_mem_nhds
    (show a-1/2<a by linarith) (show a<a+1/2 by linarith)))
  have e : ∀ᶠ n in atTop, (f n : ℝ) = (f N : ℝ) := by
    filter_upwards [eventually_ge_atTop N] with n hn
    have h1 : (f n:ℝ) < (f N:ℝ)+1 := by linarith [(hN n hn).2,(hN N le_rfl).1]
    have h2 : (f N:ℝ) < (f n:ℝ)+1 := by linarith [(hN n hn).1,(hN N le_rfl).2]
    have l : f n < f N+1 := by exact_mod_cast h1
    have r : f N < f n+1 := by exact_mod_cast h2
    rw [show f n=f N by omega]
  have ea : a=(f N:ℝ) := tendsto_nhds_unique_of_eventuallyEq h tendsto_const_nhds e
  rwa [ea]
lemma flat {g : ℕ→ℝ} {a : ℝ} (hg : Tendsto g atTop (𝓝 a))
    (h : ∀ᶠ n in atTop, g (n+1)=g n) : ∀ᶠ n in atTop, g n = a := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  have e : ∀ᶠ n in atTop, g n=g N := by
    filter_upwards [eventually_ge_atTop N] with n hn
    induction n,hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih => exact (hN n hn).trans ih
  have ea : a=g N := tendsto_nhds_unique_of_eventuallyEq hg tendsto_const_nhds e
  rwa [ea]
theorem equal {z : ℕ→ℝ} {m : ℕ→ℕ} {L c D A : ℝ} (hL : 0<L) (hD : 0<D)
    (hA : 1<A) (hm : Tendsto m atTop atTop) (hz : Phase z id L c D)
    (hw : Phase (fun n => A*z n) m L c D) : False := by
  let g := fun n => ((m n:ℝ)+c)-A*((n:ℝ)+c)
  have hg : Tendsto g atTop (𝓝 0) := by
    have h := (((small tendsto_id hz).const_mul A).sub (small hm hw)).div_const L
    simp only [mul_zero,sub_zero,zero_div] at h
    refine h.congr' (Eventually.of_forall fun n => ?_)
    dsimp [g]
    field_simp
    <;> ring
  let f := fun n => (m (n+1):ℤ) - (m n:ℤ)
  have hd : Tendsto (fun n => (f n:ℝ)) atTop (𝓝 A) := by
    have h := ((hg.comp (tendsto_add_atTop_nat 1)).sub hg).add_const A
    simp only [sub_zero,zero_add] at h
    refine h.congr' (Eventually.of_forall fun n => ?_)
    simp [g,f]; ring
  have eg : ∀ᶠ n in atTop, g n=0 := by
    apply flat hg
    filter_upwards [int_limit hd] with n hn
    simp [f] at hn
    simp [g]
    linarith
  unfold Phase at hz hw
  have he : D = A^2*D := by
    apply tendsto_nhds_unique_of_eventuallyEq hw (hz.const_mul (A^2))
    filter_upwards [eg] with n hn
    have hn' := sub_eq_zero.mp hn
    change (m n:ℝ)+c=A*((n:ℝ)+c) at hn'
    dsimp
    rw [hn']
    ring
  nlinarith [mul_lt_mul_of_pos_right (show 1<A^2 by nlinarith) hD]
end Spacing
