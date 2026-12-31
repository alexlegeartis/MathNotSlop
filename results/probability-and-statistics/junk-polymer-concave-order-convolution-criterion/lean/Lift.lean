import Push
import Mathlib.Topology.Sequences
open scoped BigOperators Topology
open Filter Set Function Finset
namespace Junk
noncomputable section

def periodicLift (r : ∀ n : ℕ, Law (ZMod (n+1))) (n : ℕ) : Cube :=
  fun i => ⟨r n (i:ZMod (n+1)), (r n).nonneg _, (r n).le_one _⟩

theorem finite_eventually_injective (s : Finset ℤ) :
    ∀ᶠ n : ℕ in atTop, InjOn (fun k : ℤ => (k:ZMod (n+1))) (s:Set ℤ) := by
  let I := {x : ℤ // x∈s}
  have HH : ∀ i j : I, ∀ᶠ n : ℕ in atTop, (((i:ℤ):ZMod (n+1))=((j:ℤ):ZMod (n+1))) ↔ (i:ℤ)=j :=
    fun i j => eventually_cast_eq_iff i j
  have H : ∀ᶠ n : ℕ in atTop, ∀ i j : I, (((i:ℤ):ZMod (n+1))=((j:ℤ):ZMod (n+1))) ↔ (i:ℤ)=j :=
    eventually_all.mpr (fun i => eventually_all.mpr (HH i))
  filter_upwards [H] with n hn
  intro i hi j hj he
  exact (hn ⟨i,hi⟩ ⟨j,hj⟩).mp he

theorem finite_sum_le_one_of_inj {N : ℕ} [NeZero N] (r : Law (ZMod N)) (s : Finset ℤ)
    (hinj : InjOn (fun k : ℤ => (k:ZMod N)) (s:Set ℤ)) :
    ∑ i∈s,r (i:ZMod N)≤1 := by
  classical
  rw [← r.finite_total,← Finset.sum_image (f:=r) hinj]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => r.nonneg i)

/-- Recover all mass: for a nonnegative summable candidate r, if its convolution
    with probability q is p, then its total mass is one. -/
theorem mass_recovery (p q : Law ℤ) (r : ℤ→ℝ) (hr : ∀ i, 0≤r i) (hs : Summable r)
    (h : ∀ k, p k=∑' i, q i*r (k-i)) : ∑' i,r i=1 := by
  let F : ℤ×ℤ→ℝ := fun a => q a.1*r (a.2-a.1)
  have hnn : 0≤F := fun a => mul_nonneg (q.nonneg _) (hr _)
  have hrow (i : ℤ) : Summable (fun k : ℤ => r (k-i)) :=
    (Equiv.subRight i).summable_iff.mpr hs
  have hrowSum (i : ℤ) : (∑' k : ℤ, r (k-i))=∑' k,r k :=
    (Equiv.subRight i).tsum_eq r
  have hrowF (i : ℤ) : Summable (fun k => F (i,k)) := by
    change Summable (fun k : ℤ => q i*r (k-i))
    exact (hrow i).mul_left (q i)
  have hrowSumF (i : ℤ) : (∑' k : ℤ, F (i,k))=q i*(∑' k,r k) := by
    change (∑' k : ℤ, q i*r (k-i))=_
    rw [(hrow i).tsum_mul_left,hrowSum]
  have hsF : Summable F := by
    refine (summable_prod_of_nonneg hnn).mpr ⟨hrowF,?_⟩
    exact (q.summable.mul_right (∑' k,r k)).congr (fun i => (hrowSumF i).symm)
  have H : (∑' k : ℤ, ∑' i : ℤ, q i*r (k-i))=(∑' i : ℤ, ∑' k : ℤ, q i*r (k-i)) :=
    hsF.tsum_comm
  symm
  calc
    1 = ∑' k,p k := p.total.symm
    _ = ∑' k : ℤ, ∑' i : ℤ, q i*r (k-i) := tsum_congr h
    _ = ∑' i : ℤ, ∑' k : ℤ, q i*r (k-i) := H
    _ = ∑' i : ℤ, q i*(∑' k,r k) := tsum_congr hrowSumF
    _ = ∑' k,r k := by rw [q.summable.tsum_mul_right,q.total,one_mul]

/-- All cyclic convolutions imply a genuine probability convolution on Z.
    The subsequence is taken in a compact product of intervals; no prior tightness
    of lifted distributions is assumed. The mass-one equation excludes escape. -/
theorem arbitrary_lift (p q : Law ℤ)
    (h : ∀ n : ℕ, ∃ r : Law (ZMod (n+1)), ∀ k, residue (n+1) p k = conv (residue (n+1) q) r k) :
    ∃ r : Law ℤ, ∀ k, p k=conv q r k := by
  classical
  choose r hr using h
  obtain ⟨z,φ,hφ,hz⟩ := CompactSpace.tendsto_subseq (periodicLift r)
  have hφt := hφ.tendsto_atTop
  let w : ℤ→ℝ := fun i => (z i : ℝ)
  have hnon (i : ℤ) : 0≤w i := (z i).property.1
  have hpw (i : ℤ) : Tendsto (fun n => (periodicLift r (φ n) i:ℝ)) atTop (𝓝 (w i)) :=
    by
      have hc : Continuous (fun r : Cube => (r i : ℝ)) := continuous_subtype_val.comp (continuous_apply i)
      exact (hc.tendsto z).comp hz
  have hsum (s : Finset ℤ) : ∑ i∈s,w i≤1 := by
    have H := hφt.eventually (finite_eventually_injective s)
    have hlim := tendsto_finsetSum s (fun i _ => hpw i)
    refine le_of_tendsto hlim ?_
    filter_upwards [H] with n hn
    exact finite_sum_le_one_of_inj (r (φ n)) s hn
  have hsw : Summable w := summable_of_sum_le hnon hsum
  have hconv (k : ℤ) : p k=∑' i,q i*w (k-i) := by
    have hp := (residue_tendsto p k).comp hφt
    have hq := ((continuous_conv q k).tendsto z).comp hz
    have he (n : ℕ) : residue (φ n+1) p (k:ZMod (φ n+1)) =
        ∑' i : ℤ, q i*(periodicLift r (φ n) (k-i):ℝ) := by
      exact (hr (φ n) _).trans (residue_conv _ q _ k)
    apply tendsto_nhds_unique hp
    exact hq.congr' (Eventually.of_forall (fun n => (he n).symm))
  let R : Law ℤ := ⟨w,hnon,hsw,mass_recovery p q w hnon hsw hconv⟩
  exact ⟨R,hconv⟩

theorem all_periods_criterion (p q : Law ℤ)
    (h : ∀ n : ℕ, FinTest (residue (n+1) p) (residue (n+1) q)) :
    ∃ r : Law ℤ, ∀ k, p k=conv q r k :=
  arbitrary_lift p q (fun n => finite_criterion _ _ (h n))

end
end Junk

