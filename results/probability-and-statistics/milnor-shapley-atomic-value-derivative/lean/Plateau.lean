import Bounds

namespace MS
open Set
noncomputable section

theorem row_strict {A B F : ℝ} (hB : B<A) (hF : F<A) :
    0<rowP A B F ∧ rowP A B F<1 := by
  have hd : 0<den A B F := by unfold den; linarith
  rw [rowP,if_neg hd.ne']
  refine ⟨div_pos (sub_pos.mpr hF) hd, (div_lt_iff₀ hd).mpr ?_⟩
  unfold den; linarith

theorem col_strict {A B F : ℝ} (hB : B<A) (hF : F<A) :
    0<colP A B F ∧ colP A B F<1 := by
  have hd : 0<den A B F := by unfold den; linarith
  rw [colP,if_neg hd.ne']
  refine ⟨div_pos (sub_pos.mpr hB) hd, (div_lt_iff₀ hd).mpr ?_⟩
  unfold den; linarith

theorem val_lt_diag_if_off_lt {A B F : ℝ} (hB : B<A) (hF : F<A) :
    val A B F < A := by
  rw [← row_value hB.le hF.le (1/2)]
  have hp := row_mem hB.le hF.le
  let c := max ((A+B)/2) ((F+A)/2)
  have hc : c<A := max_lt (by linarith) (by linarith)
  have h1 : avg (1/2) A B ≤ c := by
    rw [show avg (1/2) A B=(A+B)/2 by unfold avg; ring]
    exact le_max_left _ _
  have h2 : avg (1/2) F A ≤ c := by
    rw [show avg (1/2) F A=(F+A)/2 by unfold avg; ring]
    exact le_max_right _ _
  exact ((avg_mono hp.1 hp.2 h1 h2).trans_eq (avg_same _ _)).trans_lt hc

theorem val_between_off_diag {A B F c : ℝ} (hA : c<A) (hB : B≤c) (hF : F≤c)
    (hv : val A B F=c) : B<c ∧ F<c := by
  have hB' := lt_of_le_of_lt hB hA
  have hF' := lt_of_le_of_lt hF hA
  have hq := col_strict hB' hF'
  constructor
  · by_contra hn
    have e : B=c := le_antisymm hB (le_of_not_gt hn)
    have h := col_value hB'.le hF'.le 1
    change avg 1 (avg (colP A B F) A B) (avg (colP A B F) F A) = val A B F at h
    rw [avg_one,hv] at h
    let q := colP A B F
    change avg q A B=c at h
    have H : q*(A-c)=0 := by
      calc
        q*(A-c) = avg q A B - c := by rw [e]; unfold avg; ring
        _ = 0 := by rw [h,sub_self]
    exact (ne_of_gt (mul_pos hq.1 (sub_pos.mpr hA))) H
  · by_contra hn
    have e : F=c := le_antisymm hF (le_of_not_gt hn)
    have h := col_value hB'.le hF'.le 0
    change avg 0 (avg (colP A B F) A B) (avg (colP A B F) F A) = val A B F at h
    rw [avg_zero,hv] at h
    unfold avg at h
    have hpos := mul_pos (sub_pos.mpr hq.2) (sub_pos.mpr hA)
    -- Nlinarith uses e as an equality, keeping the probability expression.
    nlinarith

/-- At every active state the diagonal local entries strictly exceed the
current value and the off-diagonal ones are strictly below it. This does
not assume strict increase of w. -/
theorem local_strict (P : Param) {x : ℝ} (hx : Interior P x) :
    w P x < A (w P) x ∧ B P (w P) x < w P x ∧ F P (w P) x < w P x := by
  let c := w P x
  let C := {r : ℝ | w P r=c}
  let l := sInf C
  have hc := w_interior_strict P hx
  have hne : C.Nonempty := ⟨x,rfl⟩
  have hin : ∀ r∈C, Interior P r := by
    intro r hr
    change w P r=c at hr
    exact w_between_implies_interior P (by rw [hr]; exact hc.1) (by rw [hr]; exact hc.2)
  have hb : BddBelow C := ⟨0,fun r hr => (hin r hr).1.le⟩
  have hxl : l≤x := csInf_le hb rfl
  have exr : ∃ r∈C, r≤x ∧ r<l+P.d := by
    by_cases h : x<l+P.d
    · exact ⟨x,rfl,le_rfl,h⟩
    · obtain ⟨r,hr,hlt⟩ := exists_lt_of_csInf_lt hne (show l<l+P.d by linarith [P.d_pos])
      exact ⟨r,hr,hlt.le.trans (le_of_not_gt h),hlt⟩
  obtain ⟨r,hr,hrx,hrl⟩ := exr
  have hrc : w P r=c := hr
  have below : ∀ z<l, w P z<c := by
    intro z hz
    have hle : w P z≤c := (hrc ▸ (w_profile P).mono (hz.le.trans (csInf_le hb hr)))
    by_contra hn
    have he : w P z=c := le_antisymm hle (le_of_not_gt hn)
    exact (not_lt_of_ge (csInf_le hb he)) hz
  have hbr : B P (w P) r<c := below _ (by linarith)
  have hfr : F P (w P) r<c := below _ (by unfold Param.d at hrl; linarith [P.he])
  have har : c≤A (w P) r := by
    unfold A
    rw [← hrc]
    exact (w_profile P).mono (by linarith)
  have hvr : val (A (w P) r) (B P (w P) r) (F P (w P) r)=c := by
    rw [← T_inside P (w P) (hin r hr),T_fixed,hrc]
  have har' : c<A (w P) r := by
    by_contra hn
    have he : A (w P) r=c := le_antisymm (le_of_not_gt hn) har
    have hB' : B P (w P) r < A (w P) r := by rwa [he]
    have hF' : F P (w P) r < A (w P) r := by rwa [he]
    have h := val_lt_diag_if_off_lt hB' hF'
    rw [hvr,he] at h
    exact (lt_irrefl _) h
  have hax : c<A (w P) x := har'.trans_le ((w_profile P).mono (by linarith))
  have hbx : B P (w P) x≤c := (w_profile P).mono (by linarith [P.d_pos])
  have hfx : F P (w P) x≤c := (w_profile P).mono (by linarith [P.a_pos])
  have hvx : val (A (w P) x) (B P (w P) x) (F P (w P) x)=c := by
    rw [← T_inside P (w P) hx,T_fixed]
  exact ⟨hax,val_between_off_diag hax hbx hfx hvx⟩

theorem avg_eq_entries {p x y X Y : ℝ} (hp : 0<p) (hp1 : p<1)
    (hx : x≤X) (hy : y≤Y) (he : avg p x y=avg p X Y) : x=X ∧ y=Y := by
  have h0 := mul_nonneg hp.le (sub_nonneg.mpr hx)
  have h1 := mul_nonneg (sub_nonneg.mpr hp1.le) (sub_nonneg.mpr hy)
  have hs : p*(X-x)+(1-p)*(Y-y)=0 := by unfold avg at he; linarith
  constructor
  · by_contra hne
    have h := mul_pos hp (sub_pos.mpr (lt_of_le_of_ne hx hne))
    linarith
  · by_contra hne
    have h := mul_pos (sub_pos.mpr hp1) (sub_pos.mpr (lt_of_le_of_ne hy hne))
    linarith

theorem mix_eq_entries {p q A B F G A' B' F' G' : ℝ}
    (hp : 0<p) (hp1 : p<1) (hq : 0<q) (hq1 : q<1)
    (hA : A≤A') (hB : B≤B') (hF : F≤F') (hG : G≤G')
    (he : mix p q A B F G=mix p q A' B' F' G') :
    A=A' ∧ B=B' ∧ F=F' ∧ G=G' := by
  obtain ⟨h1,h2⟩ := avg_eq_entries hp hp1
    (avg_mono hq.le hq1.le hA hB) (avg_mono hq.le hq1.le hF hG) he
  exact ⟨(avg_eq_entries hq hq1 hA hB h1).1,
    (avg_eq_entries hq hq1 hA hB h1).2,
    avg_eq_entries hq hq1 hF hG h2⟩

/-- Equal values at two interior states propagate along each common shift. -/
theorem plateau_propagate (P : Param) {x y : ℝ} (hx : Interior P x) (hy : Interior P y)
    (hxy : x≤y) (he : w P x=w P y) :
    w P (x+1)=w P (y+1) ∧ w P (x-P.d)=w P (y-P.d) ∧ w P (x-P.a)=w P (y-P.a) := by
  have hsx := local_strict P hx
  have hsy := local_strict P hy
  let p := rowP (A (w P) x) (B P (w P) x) (F P (w P) x)
  let q := colP (A (w P) y) (B P (w P) y) (F P (w P) y)
  have hp := row_strict (hsx.2.1.trans hsx.1) (hsx.2.2.trans hsx.1)
  have hq := col_strict (hsy.2.1.trans hsy.1) (hsy.2.2.trans hsy.1)
  have hrow := row_value (B_le_A (P:=P) (w_profile P).mono x)
    (F_le_A (P:=P) (w_profile P).mono x) q
  have hcol := col_value (B_le_A (P:=P) (w_profile P).mono y)
    (F_le_A (P:=P) (w_profile P).mono y) p
  rw [← T_inside P (w P) hx,T_fixed] at hrow
  rw [← T_inside P (w P) hy,T_fixed] at hcol
  have hm : mix p q (A (w P) x) (B P (w P) x) (F P (w P) x) (A (w P) x) =
      mix p q (A (w P) y) (B P (w P) y) (F P (w P) y) (A (w P) y) :=
    hrow.trans (he.trans hcol.symm)
  obtain ⟨ha,hb,hf,_⟩ := mix_eq_entries hp.1 hp.2 hq.1 hq.2
    ((w_profile P).mono (by linarith)) ((w_profile P).mono (by linarith))
    ((w_profile P).mono (by linarith)) ((w_profile P).mono (by linarith)) hm
  exact ⟨ha,hb,hf⟩

end
end MS
