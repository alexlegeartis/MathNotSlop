import Nested
open Set TopologicalSpace Topology Function
namespace FGP
variable {K : Type*} (f : K→K) (d : ℕ→K)
lemma origin_between {n N : ℕ} (h : n≤N) {j : ℕ} (hj : (stages f d N).w[j]?=some mark) :
    ∃ p, Copy (stages f d n).w (stages f d N).w p ∧ p≤j ∧ j<p+(stages f d n).w.length := by
  induction N,h using Nat.le_induction generalizing j with
  | base=> exact ⟨0,copy_refl _,Nat.zero_le _,by simpa using marker_lt hj⟩
  | succ N hn ih=>
    obtain ⟨p,hp,hpj,hjl⟩ := stage_origin f d N j hj
    let k := j-p
    have hk : k<(stages f d N).w.length := by dsimp [k]; omega
    have hsum : p+k=j := by dsimp [k]; omega
    have H := hp.2 k hk
    rw [hsum,hj] at H
    obtain ⟨q,hq,hqk,hkl⟩ := ih H.symm
    exact ⟨p+q,copy_trans hq hp,by omega,by omega⟩
lemma z_origin (n : ℕ) {j : ℤ} (hj : z f d j=mark) :
    ∃ k : Fin (stages f d n).w.length, Occurs (stages f d n).w (z f d) (j-(k.val:ℤ)) := by
  obtain ⟨N,hN⟩ := inside_exists f d j
  let M := max N n
  have hm := inside_mono f d (le_max_left N n) hN
  let u := offset f d M j
  have hu : u<(stages f d M).w.length := offset_lt f d hm
  have H := (z_eq f d hm).trans (placed_inside f d hm)
  rw [hj] at H
  have hm' : (stages f d M).w[u]?=some mark := by
    rw [List.getElem?_eq_getElem hu]; exact congrArg some H.symm
  obtain ⟨p,hp,hpu,hul⟩ := origin_between f d (le_max_right N n) hm'
  let k := u-p
  have hk : k<(stages f d n).w.length := by dsimp [k]; omega
  have he : leftEnd f d M+(p:ℤ)=j-(k:ℤ) := by
    have H := offset_add f d hm
    change leftEnd f d M+(u:ℤ)=j at H
    dsimp [k]; omega
  refine ⟨⟨k,hk⟩,?_⟩
  rw [← he]
  exact occurs_copy (stage_occurs f d M) hp
end FGP
