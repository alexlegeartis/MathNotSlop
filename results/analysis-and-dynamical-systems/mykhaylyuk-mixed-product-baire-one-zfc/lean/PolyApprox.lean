import Adaptive
import Graphs
import GraphApprox
import UniformGraph
import Interp
open Set Filter Topology
open scoped BigOperators
namespace Mykh
noncomputable section
variable {ι : Type*}
def UA (F : ℕ→E ι→ℝ) (P : E ι→ℝ) : Prop :=
  ∀ A R ε, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ a ∈ ann A R, |F n a-P a| ≤ ε
lemma ua_const (P : E ι→ℝ) : UA (fun _ => P) P := by
  intro A R ε he
  exact Eventually.of_forall fun _ _ _ => by simpa using he.le
lemma ua_add {F G : ℕ→E ι→ℝ} {P Q : E ι→ℝ}
    (hF : UA F P) (hG : UA G Q) :
    UA (fun n a => F n a+G n a) (fun a => P a+Q a) := by
  intro A R ε he
  filter_upwards [hF A R (ε/2) (by linarith),hG A R (ε/2) (by linarith)] with n h1 h2
  intro a ha
  calc
    _ = |(F n a-P a)+(G n a-Q a)| := by congr 1; ring
    _ ≤ |F n a-P a|+|G n a-Q a| := abs_add_le _ _
    _ ≤ ε/2+ε/2 := add_le_add (h1 a ha) (h2 a ha)
    _ = ε := by ring
lemma ua_sum {κ : Type*} (s : Finset κ)
    (F : κ→ℕ→E ι→ℝ) (P : κ→E ι→ℝ) (h : ∀ i∈s, UA (F i) (P i)) :
    UA (fun n a => ∑ i∈s,F i n a) (fun a => ∑ i∈s,P i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (ua_const (fun _ : E ι => 0))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    apply ua_add (h i (by simp))
    exact ih fun j hj => h j (by simp [hj])

lemma reciprocal_eventual (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (1:ℝ)/((n:ℝ)+1) ≤ ε := by
  obtain ⟨N,hN⟩ := exists_nat_gt (1/ε)
  filter_upwards [eventually_ge_atTop N] with n hn
  have H := (div_lt_iff₀ he).mp hN
  have H' : (N:ℝ) ≤ n := by exact_mod_cast hn
  exact (div_le_iff₀ (by positivity)).2 (by nlinarith)

variable [LinearOrder ι]
theorem hpoly_approx (hc : ∀ β : ι, Countable (Iic β)) (t : ι→ℝ)
    (ht : Function.Injective t) (htb : ∀ i, t i ∈ Ioo (0:ℝ) 1)
    (d : ℕ) (c : (β : ι)→(Fin d→Iic β)→ℝ) :
    ∃ Q : ℕ→E ι→ℝ, (∀ n, Continuous (Q n)) ∧ UA Q (HPoly d c) := by
  classical
  let S : ℕ→E ι→ℝ := fun n a => ∑ k∈Finset.range n, graph d (wCode hc d c k) (γCode hc d k) a
  let F : ℕ→ℕ→E ι→ℝ := fun n m a => ∑ k∈Finset.range n, graphM t m d (wCode hc d c k) (γCode hc d k) a
  have hF (n m : ℕ) : Continuous (F n m) :=
    continuous_finsetSum _ (fun k _ => graphM_cont t m d (wCode hc d c k) (γCode hc d k))
  have hUF (n : ℕ) : UA (F n) (S n) := by
    apply ua_sum
    intro k hk A R ε he
    filter_upwards [graph_uniform t ht htb d (wCode hc d c k) (γCode hc d k) A R ε he] with m h
    intro a ha
    exact (h a ha).le
  have hRate : ∀ (A : Finset ι) (R n : ℕ), ∃ M : ℕ, ∀ m ≥ M,
      ∀ a ∈ ann A R, |F n m a-S n a| ≤ (1:ℝ)/((n:ℝ)+1) := by
    intro A R n
    exact eventually_atTop.1 (hUF n A R _ (by positivity))
  choose r hr using hRate
  obtain ⟨U,hU,hU2,hDom⟩ := adaptive (fun A R n _ => r A R n) hc t ht
  let Q : ℕ→E ι→ℝ := fun n => interp (F n) (U n 0)
  refine ⟨Q,fun n => interp_cont (F n) (U n 0) (hF n) (hU n 0),?_⟩
  intro A R ε he
  by_cases hR : 1 ≤ R
  · obtain ⟨N,hN⟩ := graph_sum_exact hc d c A
    obtain ⟨M,hM⟩ := hDom A R hR
    filter_upwards [eventually_ge_atTop N,eventually_ge_atTop M,reciprocal_eventual ε he] with n hn hm hε
    intro a ha
    have H := hN n hn a ha.1
    have hB := interp_bound (F n) (U n 0) a (r A R n) (S n a) ((1:ℝ)/((n:ℝ)+1))
      (hM n hm 0 a ha) (by positivity) (fun k hk => hr A R n k hk a ha)
    exact (show |Q n a-HPoly d c a| ≤ (1:ℝ)/((n:ℝ)+1) by
      change |interp (F n) (U n 0) a-HPoly d c a| ≤ _
      rw [← H]
      exact hB).trans hε
  · -- R=0 only permits a vector of empty support; its value is
    -- already covered by any positive-radius annulus.
    have h0 : R=0 := by omega
    subst R
    obtain ⟨N,hN⟩ := graph_sum_exact hc d c A
    obtain ⟨M,hM⟩ := hDom A 1 (by norm_num)
    filter_upwards [eventually_ge_atTop N,eventually_ge_atTop M,reciprocal_eventual ε he] with n hn hm hε
    intro a ha
    have hA : A = ∅ := by
      by_contra hn
      obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr hn
      have hh := (ha.2 _ hi).2
      have hz : val a i = 0 := abs_eq_zero.mp (le_antisymm (by simpa using hh) (abs_nonneg _))
      have hmem : i∈support a := by rwa [ha.1]
      exact (Finsupp.mem_support_iff.mp hmem) hz
    have ha' : a ∈ ann A 1 := ⟨ha.1,by simp [hA]⟩
    have H := hN n hn a ha.1
    have hB := interp_bound (F n) (U n 0) a (r A 1 n) (S n a) ((1:ℝ)/((n:ℝ)+1))
      (hM n hm 0 a ha') (by positivity) (fun k hk => hr A 1 n k hk a ha')
    exact (show |Q n a-HPoly d c a| ≤ (1:ℝ)/((n:ℝ)+1) by
      change |interp (F n) (U n 0) a-HPoly d c a| ≤ _
      rw [← H]
      exact hB).trans hε

def PolyD (D : ℕ) (c0 : ℝ) (c : (d : ℕ)→(β : ι)→(Fin d→Iic β)→ℝ) (a : E ι) :=
  c0 + ∑ d∈Finset.range D, HPoly d (c d) a

theorem polyD_approx (hc : ∀ β : ι, Countable (Iic β)) (t : ι→ℝ)
    (ht : Function.Injective t) (htb : ∀ i, t i ∈ Ioo (0:ℝ) 1)
    (D : ℕ) (c0 : ℝ) (c : (d : ℕ)→(β : ι)→(Fin d→Iic β)→ℝ) :
    ∃ Q : ℕ→E ι→ℝ, (∀ n, Continuous (Q n)) ∧ UA Q (PolyD D c0 c) := by
  choose F hF hUF using fun d => hpoly_approx hc t ht htb d (c d)
  let Q : ℕ→E ι→ℝ := fun n a => c0 + ∑ d∈Finset.range D, F d n a
  refine ⟨Q,fun n => continuous_const.add (continuous_finsetSum _ (fun d _ => hF d n)),?_⟩
  exact ua_add (ua_const (fun _ : E ι => c0)) (ua_sum _ F _ (fun d _ => hUF d))
end
end Mykh
