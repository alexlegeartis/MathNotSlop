import CleanSample
import CountAll

open scoped BigOperators
namespace OSP.Erdos827
noncomputable section
variable {n : ℕ}
variable (p : Fin n → Point) (inj : Function.Injective p)
    (noncol : ∀ i j k, i≠j → i≠k → j≠k → detTriangle (p i) (p j) (p k) ≠0)
    (noFour : ∀ (c : Point) (r : ℝ),
      (Finset.univ.filter (fun z : Fin n => squareDist c (p z) = r)).card≤3)

include inj noncol noFour in
set_option maxHeartbeats 800000 in
theorem combined_budget {t : ℝ} (ht : 1≤t) (hn : 0<n) (hnt : (n:ℝ)=t^200) :
    mass ((t⁻¹)^158) (combined p)≤28000000*t^40 := by
  let q := (t⁻¹)^158
  have ht0 : 0<t := by linarith
  have hq : 0≤q := by dsimp [q]; positivity
  have hm := combined_mass p q hq
  have hsmall4 : (smallEdges p 4).card≤32*n^3 := by
    have h := smallEdges_count hn p inj noncol noFour (d:=4)
    norm_num [Nat.choose] at h
    simpa only [←Nat.mul_assoc] using h
  have hsmall5 : (smallEdges p 5).card≤200*n^4 := by
    have h := smallEdges_count hn p inj noncol noFour (d:=5)
    norm_num [Nat.choose] at h
    simpa only [←Nat.mul_assoc] using h
  have hp2 : (intersectStock (sixEdges p) 2).card≤2160*n^8 := by
    have h := pair_count p inj noncol noFour 2 (by decide)
    simpa [Nat.choose, ←pow_add] using h
  have hp3 : (intersectStock (sixEdges p) 3).card≤17280*n^7 := by
    have h := pair_count p inj noncol noFour 3 (by decide)
    simpa [Nat.choose, ←pow_add] using h
  have hp4 : (intersectStock (sixEdges p) 4).card≤77760*n^6 := by
    have h := pair_count p inj noncol noFour 4 (by decide)
    simpa [Nat.choose, ←pow_succ] using h
  have hp5 : (intersectStock (sixEdges p) 5).card≤186624*n^5 := by
    have h := pair_count p inj noncol noFour 5 (by decide)
    simpa [Nat.choose, ←pow_add] using h
  have a := weighted_count ht hn hnt hsmall4 (small_uniform p) (by decide)
  have b := weighted_count ht hn hnt hsmall5 (small_uniform p) (by decide)
  have c := weighted_count ht hn hnt hp2 (fun S hS => (Finset.mem_filter.mp hS).2 : ∀ S∈intersectStock (sixEdges p) 2, S.card=10) (by decide)
  have d := weighted_count ht hn hnt hp3 (fun S hS => (Finset.mem_filter.mp hS).2 : ∀ S∈intersectStock (sixEdges p) 3, S.card=9) (by decide)
  have e := weighted_count ht hn hnt hp4 (fun S hS => (Finset.mem_filter.mp hS).2 : ∀ S∈intersectStock (sixEdges p) 4, S.card=8) (by decide)
  have f := weighted_count ht hn hnt hp5 (fun S hS => (Finset.mem_filter.mp hS).2 : ∀ S∈intersectStock (sixEdges p) 5, S.card=7) (by decide)
  have g := weighted_count ht hn hnt (tri_count p inj noncol noFour)
    (fun S hS => (Finset.mem_filter.mp hS).2 : ∀ S∈triSupports (sixEdges p), S.card=15) (by decide)
  have h := weighted_count ht hn hnt (quad_count p inj noncol noFour)
    (fun S hS => (Finset.mem_filter.mp hS).2 : ∀ S∈quadSupports (sixEdges p), S.card=20) (by decide)
  rw [mass_uniform _ _ _ (small_uniform p)] at a b
  rw [mass_uniform _ (intersectStock (sixEdges p) 2) 10 (fun _ hS => (Finset.mem_filter.mp hS).2)] at c
  rw [mass_uniform _ (intersectStock (sixEdges p) 3) 9 (fun _ hS => (Finset.mem_filter.mp hS).2)] at d
  rw [mass_uniform _ (intersectStock (sixEdges p) 4) 8 (fun _ hS => (Finset.mem_filter.mp hS).2)] at e
  rw [mass_uniform _ (intersectStock (sixEdges p) 5) 7 (fun _ hS => (Finset.mem_filter.mp hS).2)] at f
  rw [mass_uniform _ (triSupports (sixEdges p)) 15 (fun _ hS => (Finset.mem_filter.mp hS).2)] at g
  rw [mass_uniform _ (quadSupports (sixEdges p)) 20 (fun _ hS => (Finset.mem_filter.mp hS).2)] at h
  change mass q (combined p) ≤ _
  -- Deliberately keep q opaque to linear arithmetic.
  change (smallEdges p 4).card*q^4 ≤ _ at a
  change (smallEdges p 5).card*q^5 ≤ _ at b
  change (intersectStock (sixEdges p) 2).card*q^10 ≤ _ at c
  change (intersectStock (sixEdges p) 3).card*q^9 ≤ _ at d
  change (intersectStock (sixEdges p) 4).card*q^8 ≤ _ at e
  change (intersectStock (sixEdges p) 5).card*q^7 ≤ _ at f
  change (triSupports (sixEdges p)).card*q^15 ≤ _ at g
  change (quadSupports (sixEdges p)).card*q^20 ≤ _ at h
  norm_num at a b c d e f g h
  linarith only [a,b,c,d,e,f,g,h,hm,show 0≤t^40 by positivity]

def gain (t : ℝ) (p : Fin n → Point) :=
  min (t^5) ((n:ℝ)^5/(1+(disjointCollisionPairs p).card))

theorem gain_positive {t : ℝ} (ht : 0<t) (hn : 0<n) : 0<gain t p := by
  unfold gain
  apply lt_min <;> positivity

theorem gain_budget {t : ℝ} (ht : 0<t) (hn : 0<n) (hnt : (n:ℝ)=t^200) :
    mass ((t⁻¹)^158) (sixEdges p)≤t^52/(gain t p) := by
  have hG:=gain_positive p ht hn
  rw [mass_uniform _ _ _ (sixEdges_card p)]
  apply le_div_iff₀ hG |>.2
  have hc : ((sixEdges p).card:ℝ) ≤ (disjointCollisionPairs p).card := by
    exact_mod_cast energy_majorizes_six_edges p
  have hg : gain t p ≤ (n:ℝ)^5/(1+(disjointCollisionPairs p).card) := min_le_right _ _
  have hgb : gain t p * ((sixEdges p).card:ℝ) ≤ (n:ℝ)^5 := by
    have h0 : 0<1+((disjointCollisionPairs p).card:ℝ) := by positivity
    have hh := (le_div_iff₀ h0).mp hg
    exact (mul_le_mul_of_nonneg_left (by linarith only [hc]) hG.le).trans hh
  calc
    _ = (gain t p * ((sixEdges p).card:ℝ))*((t⁻¹)^158)^6 := by ring
    _ ≤ (n:ℝ)^5*((t⁻¹)^158)^6 := mul_le_mul_of_nonneg_right hgb (by positivity)
    _ = _ := by
      rw [hnt, ←pow_mul,←pow_mul,inv_pow, ← div_eq_mul_inv]
      apply (div_eq_iff (pow_ne_zero _ ht.ne')).2
      norm_num
      rw [←pow_add]

#print axioms combined_budget
#print axioms gain_budget
end
end OSP.Erdos827
