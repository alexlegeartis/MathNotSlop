import Unequal
open Filter Topology
namespace Spacing
theorem unequal {z : ℕ→ℝ} {m : ℕ→ℕ} {L c D K b R d E : ℝ}
    (hL : 0<L) (hK : 0<K) (hR : 0<R) (hb : 1<b) (hb' : b<2)
    (hm : Tendsto m atTop atTop) (hz : Phase z id L c D)
    (hw : Phase (fun n => K*(z n)^b) m R d E) : False := by
  obtain ⟨v,hv,hd,he⟩ := increment hL hb hb' hz
  let f := fun n => (m (n+1):ℤ) - (m n:ℤ)
  let g := fun n => (f n:ℝ) - (K/R)*v n
  have hs := small hm hw
  have h1 := tendsto_add_atTop_nat 1
  have hg : Tendsto g atTop (𝓝 0) := by
    have hh := ((he.const_mul K).sub ((hs.comp h1).sub hs)).div_const R
    simp only [mul_zero,sub_zero,zero_div] at hh
    refine hh.congr' (Eventually.of_forall fun n => ?_)
    simp [g,f]
    <;> field_simp
    <;> ring
  have hh : Tendsto (fun n => ((f (n+1)-f n:ℤ):ℝ)) atTop (𝓝 0) := by
    have hu := ((hg.comp h1).sub hg).add (hd.const_mul (K/R))
    simp only [sub_zero,mul_zero,add_zero] at hu
    refine hu.congr' (Eventually.of_forall fun n => ?_)
    simp [g]
    <;> ring
  have ht : Tendsto (fun n => (f n:ℝ)) atTop atTop := by
    refine ((hv.const_mul_atTop (div_pos hK hR)).atTop_add hg).congr'
      (Eventually.of_forall fun n => ?_)
    dsimp [g]
    ring
  obtain ⟨N,hN⟩ := eventually_atTop.mp (int_limit (f := fun n => f (n+1)-f n) hh)
  obtain ⟨n,hn,hgt⟩ := ((eventually_ge_atTop N).and
    (ht.eventually (eventually_gt_atTop (f N:ℝ)))).exists
  have e : (f n:ℝ) = (f N:ℝ) := by
    clear hgt
    induction n,hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      have k : ((f (n+1)-f n:ℤ):ℝ)=0 := hN n hn
      rw [Int.cast_sub] at k
      exact (sub_eq_zero.mp k).trans ih
  exact (ne_of_gt hgt) e
end Spacing
