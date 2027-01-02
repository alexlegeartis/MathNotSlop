import Arc
import Bounds
import Continuity
namespace QHyp
open Set Filter
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem ball_k_cont {I : Type*} [TopologicalSpace I] {S : Set I} {x y : I→E}
    (cx : ContinuousOn x S) (cy : ContinuousOn y S) (hx : ∀ i∈S,0<deltaB (x i))
    (hy : ∀ i∈S,0<deltaB (y i)) : ContinuousOn (fun i => k deltaB (x i) (y i)) S :=
  k_cont deltaB_cont (fun _ _ h h' => ball_path h h') (fun _ _ => ball_bound) cx cy hx hy
theorem exact_range {n : ℕ} (U : BallUpper n) (H : HalfFormula n) {t : ℝ} (ht : 0<t) :
    {z : ℝ | ∃ x y : V n, 0<deltaB x ∧ 0<deltaB y ∧ tRatio x y=t ∧ k deltaB x y=z} =
    Ico (Real.log (1+2*t)) (2*Real.arsinh t) := by
  ext z
  constructor
  · rintro ⟨x,y,hx,hy,hr,rfl⟩
    have hne := (t_pos_iff hx hy).mp (hr.symm ▸ ht)
    exact ⟨by simpa [j_eq x y hx hy,hr] using ball_lower hx hy,by simpa [hr] using upper U hx hy hne⟩
  · intro hz
    obtain ⟨hd,hD,hR,hR',hp⟩ := start_values ht
    let a := fun c => k deltaB (arc n t c) (Y n t (d0 t))
    let b := fun d => k deltaB (X n t d) (Y n t d)
    have a1 : a 1=Real.log (1+2*t) := by
      obtain ⟨hx,hy,hr⟩ := arc_data n ht (show (1:ℝ)∈Icc (1/2:ℝ) 1 by norm_num)
      rw [arc_first] at hx hr
      change k deltaB (arc n t 1) (Y n t (d0 t)) = _
      rw [arc_first,radial hy,j_eq _ _ hx hy,hr]
    have a0 : a (1/2)=b (d0 t) := by
      change k deltaB (arc n t (1/2)) (Y n t (d0 t)) = k deltaB (X n t (d0 t)) (Y n t (d0 t))
      rw [arc_last n ht]
    have ac : ContinuousOn a (Icc (1/2:ℝ) 1) :=
      ball_k_cont (arc_cont n t).continuousOn continuousOn_const
        (fun i hi => (arc_data n ht hi).1) (fun i hi => (arc_data n ht hi).2.1)
    by_cases hz' : z≤b (d0 t)
    · have hmem : z ∈ Icc (a 1) (a (1/2)) := by rw [a1,a0]; exact ⟨hz.1,hz'⟩
      obtain ⟨c,hc,hval⟩ := intermediate_value_Icc' (by norm_num : (1/2:ℝ)≤1) ac hmem
      obtain ⟨hx,hy,hr⟩ := arc_data n ht hc
      exact ⟨_,_,hx,hy,hr,hval⟩
    · obtain ⟨d,hdr,hk⟩ := sharp_approx H ht hd hD hz.2
      have bc : ContinuousOn b (Icc d (d0 t)) :=
        ball_k_cont (X_cont n t).continuousOn (Y_cont n t).continuousOn
          (fun i hi => (sharp_data n ht (hdr.1.trans_le hi.1) (hi.2.trans_lt hD)).1)
          (fun i hi => (sharp_data n ht (hdr.1.trans_le hi.1) (hi.2.trans_lt hD)).2.1)
      obtain ⟨e,he,hval⟩ := intermediate_value_Icc' hdr.2.le bc
        (show z∈Icc (b (d0 t)) (b d) from ⟨(lt_of_not_ge hz').le,hk.le⟩)
      obtain ⟨hx,hy,hr⟩ := sharp_data n ht (hdr.1.trans_le he.1) (he.2.trans_lt hD)
      exact ⟨_,_,hx,hy,hr,hval⟩
theorem counter_every {n : ℕ} (H : HalfFormula n) {t : ℝ} (ht : 0<t) :
    ∃ x y : V n, 0<deltaB x ∧ 0<deltaB y ∧ tRatio x y=t ∧ mB x y<k deltaB x y := by
  obtain ⟨hd,hD,_,_,_⟩ := start_values ht
  obtain ⟨d,hdr,hk⟩ := sharp_approx H ht hd hD (m_lt_upper ht)
  obtain ⟨hx,hy,hr⟩ := sharp_data n ht hdr.1 (hdr.2.trans hD)
  refine ⟨_,_,hx,hy,hr,?_⟩
  simpa [mB,hr] using hk
end QHyp
