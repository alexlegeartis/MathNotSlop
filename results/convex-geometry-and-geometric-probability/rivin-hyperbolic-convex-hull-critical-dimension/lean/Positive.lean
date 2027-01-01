import Cover

namespace RH
open MeasureTheory Set
open scoped ENNReal BigOperators

noncomputable def eps (m:ℕ) : ℝ := 1/(8*(m:ℝ))
noncomputable def center (m:ℕ) : V m := fun _=>3*eps m/2

lemma eps_pos {m:ℕ} (hm:0<m) : 0<eps m:=by
  unfold eps
  have H:0<(m:ℝ):=by exact_mod_cast hm
  positivity
lemma eps_identity {m:ℕ} (hm:0<m) : 4*(m:ℝ)*eps m=1/2:=by
  unfold eps
  have H:(m:ℝ)≠0:=by exact_mod_cast hm.ne'
  field_simp
  ring

theorem solid_box {m:ℕ} (D:Family m) (hm:0<m) :
    box (center m) (center m) (eps m/2) (eps m/2) 1 2⊆hull (Fset D):=by
  intro p hp
  obtain ⟨hx,hz,hl,hu⟩:=mem_box.mp hp
  have hε:=eps_pos hm
  have HX:∀ i,eps m≤p.1.1 i∧p.1.1 i≤2*eps m:=by
    intro i
    have H:=abs_le.mp (hx i)
    unfold center at H
    constructor <;> linarith
  have HZ:∀ i,eps m≤p.1.2 i∧p.1.2 i≤2*eps m:=by
    intro i
    have H:=abs_le.mp (hz i)
    unfold center at H
    constructor <;> linarith
  apply solid_simplex (F_zero D) (F_e D) (fun i=>hε.le.trans (HX i).1) (fun i=>hε.le.trans (HZ i).1) _ hl
  have H1:(∑ i:Fin m,p.1.1 i)≤∑ _i:Fin m,2*eps m:=Finset.sum_le_sum (fun i _=>(HX i).2)
  have H2:(∑ i:Fin m,p.1.2 i)≤∑ _i:Fin m,2*eps m:=Finset.sum_le_sum (fun i _=>(HZ i).2)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at H1 H2
  unfold coordSum
  nlinarith [eps_identity hm]

theorem hull_positive_measure {m:ℕ} (D:Family m) (hm:0<m) :
    0<hvol m (hull (Fset D)) := by
  have he:=eps_pos hm
  have H:=hvol_box_ge (center m) (center m) (r:=eps m/2) (s:=eps m/2)
    (l:=1) (u:=2) (by positivity) (by positivity) (by norm_num) (by norm_num)
  apply lt_of_lt_of_le _ (H.trans (measure_mono (solid_box D hm)))
  exact ENNReal.ofReal_pos.mpr (by positivity)

theorem hull_interior {m:ℕ} (D:Family m) (hm:0<m) : (interior (hull (Fset D))).Nonempty:=by
  let p:H m:=((center m,center m),3/2)
  let r:ℝ:=min (eps m/2) (1/4)
  have he:=eps_pos hm
  have hr:0<r:=lt_min (by positivity) (by norm_num)
  have hr1:r≤eps m/2:=min_le_left _ _
  have hr2:r≤1/4:=min_le_right _ _
  refine ⟨p,mem_interior_iff_mem_nhds.mpr ?_⟩
  apply Metric.mem_nhds_iff.mpr
  refine ⟨r,hr,?_⟩
  intro q hq
  apply solid_box D hm
  have H:dist q p<r:=hq
  rw [Prod.dist_eq,Prod.dist_eq] at H
  have H1:dist q.1.1 (center m)≤r:=(le_max_left _ _).trans ((le_max_left _ _).trans H.le)
  have H2:dist q.1.2 (center m)≤r:=(le_max_right _ _).trans ((le_max_left _ _).trans H.le)
  have H3:dist q.2 (3/2:ℝ)≤r:=(le_max_right _ _).trans H.le
  rw [Real.dist_eq] at H3
  have HB:=abs_le.mp (H3.trans hr2)
  refine mem_box.mpr ⟨?_,?_,by linarith,by linarith⟩
  · intro i
    have HH:dist (q.1.1 i) (center m i)≤eps m/2:=(dist_le_pi_dist _ _ i).trans (H1.trans hr1)
    simpa [Real.dist_eq] using HH
  · intro i
    have HH:dist (q.1.2 i) (center m i)≤eps m/2:=(dist_le_pi_dist _ _ i).trans (H2.trans hr1)
    simpa [Real.dist_eq] using HH

end RH
