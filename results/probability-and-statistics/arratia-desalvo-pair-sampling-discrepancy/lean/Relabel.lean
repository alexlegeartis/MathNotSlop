import ModelClosure

noncomputable section
open Filter MeasureTheory Set Finset
open scoped ENNReal BigOperators Topology
namespace PairSampling

lemma duplicate_meas (k:ℕ) : MeasurableSet {ω:Omega|duplicateAt ω k} := by
  have he : {ω:Omega|duplicateAt ω k}=⋃ j:Fin k,{ω:Omega|ω j.val=ω k}:=by
    ext ω; simp only [duplicateAt,mem_setOf_eq,mem_iUnion]
    exact ⟨fun ⟨j,hj,H⟩=>⟨⟨j,hj⟩,H⟩,fun ⟨j,H⟩=>⟨j,j.isLt,H⟩⟩
  rw [he]; exact MeasurableSet.iUnion (fun j=>measurableSet_eq_fun (coordinate_meas _) (coordinate_meas _))
lemma firstSock_meas (B:Set ℕ) : MeasurableSet (firstSock B) := by
  have he : firstSock B=⋃ k:ℕ,({ω:Omega|duplicateAt ω k}∩(⋂ j:Fin k,{ω:Omega|¬duplicateAt ω j.val}))∩{ω:Omega|ω k∈B}:=by
    ext ω; simp only [firstSock,mem_setOf_eq,mem_iUnion,mem_inter_iff,mem_iInter]
    exact ⟨fun ⟨k,hmatch,hmin,hB⟩=>⟨k,⟨⟨hmatch,fun j=>hmin j j.isLt⟩,hB⟩⟩,
      fun ⟨k,⟨⟨hmatch,hmin⟩,hB⟩⟩=>⟨k,hmatch,fun j hj=>hmin ⟨j,hj⟩,hB⟩⟩
  rw [he]; apply MeasurableSet.iUnion; intro k
  apply MeasurableSet.inter
  · apply MeasurableSet.inter (duplicate_meas k); apply MeasurableSet.iInter; intro j; exact (duplicate_meas j).compl
  · exact coordinate_meas k MeasurableSet.of_discrete

lemma relabeled_group_diff (gamma:GammaPrior) {p y:Dist} {n:ℕ} (hn:0<n) {r:ℝ} (hr:0<r)
    (H:AtShape p n r) (spec:RaceSpec (squareDist p) y) :
    ∃ i:ℕ, i≤n ∧ mass (squareDist p).p {i}-mass y.p {i}=finiteRaw n r := by
  obtain ⟨i,hi,hp⟩:=H
  let w:=squareDist p
  let s:Finset ℕ:=(Finset.range (n+1)).erase i
  have hin:i∈Finset.range (n+1):=mem_range.mpr (by omega)
  have hs:s.card=n:=by unfold s; rw [card_erase_of_mem hin,card_range]; omega
  have htotal:sqTotal p=(r^2+n)/(r+n)^2 := by
    unfold sqTotal
    rw [tsum_eq_sum (s:=Finset.range (n+1)) (fun j hj=>by
      have H':n<j:=by simpa [not_lt] using hj
      simp [hp j,show j≠i by omega,not_le.mpr H']),←sum_erase_add _ _ hin]
    have he:∑ j∈s,p.p j^2=(n:ℝ)*(1/(r+n))^2:=by
      calc
        _=∑ _j∈s,(1/(r+n))^2:=by
          apply sum_congr rfl; intro j hj; obtain ⟨hji,hjr⟩:=mem_erase.mp hj
          rw [hp j,if_neg hji,if_pos (by have:=mem_range.mp hjr;omega)]
        _=_:=by simp [hs]
    change (∑ j∈s,p.p j^2)+p.p i^2=_
    rw [he,hp i,if_pos rfl]; field_simp [show r+(n:ℝ)≠0 by positivity] <;> ring
  have hw (j:ℕ):w.p j=if j=i then r^2/(r^2+n) else if j≤n then 1/(r^2+n) else 0:=by
    change p.p j^2/sqTotal p=_
    rw [htotal,hp j]; split_ifs <;> field_simp [show r+(n:ℝ)≠0 by positivity,show r^2+(n:ℝ)≠0 by positivity] <;> ring
  have hb:mass w.p {i}=r^2/(r^2+n):=by rw [mass_singleton,hw,if_pos rfl]
  have ha:mass w.p {i}ᶜ=(n:ℝ)/(r^2+n):=by
    have H:=mass_total_one w {i}; rw [hb] at H
    field_simp [show r^2+(n:ℝ)≠0 by positivity] at H ⊢; nlinarith
  have h0:0<mass w.p {i}:=by rw [hb]; positivity
  have h1:mass w.p {i}<1:=by rw [hb]; exact (div_lt_one (by positivity)).mpr (lt_add_of_pos_right _ (by exact_mod_cast hn))
  have HB (t:ℝ) (ht:0<t):groupLoss w {i} t=loss t (mass w.p {i}):=by rw [singleton_group_loss,mass_singleton]
  have HA (t:ℝ) (ht:0<t):groupLoss w {i}ᶜ t=(n:ℝ)*loss t (mass w.p {i}ᶜ/n):=by
    have hne:(n:ℝ)≠0:=by exact_mod_cast hn.ne'
    rw [ha,show ((n:ℝ)/(r^2+n))/n=1/(r^2+n) by field_simp [hne,show r^2+(n:ℝ)≠0 by positivity]]
    unfold groupLoss
    rw [tsum_eq_sum (s:=s) (fun j hj=>by
      by_cases hji:j=i
      · simp [mask,hji]
      · have H':n<j:=by by_contra! h; exact hj (mem_erase.mpr ⟨hji,mem_range.mpr (by omega)⟩)
        simp [mask,hw,hji,not_le.mpr H'])]
    calc
      _=∑ _j∈s,loss t (1/(r^2+n)):=by
        apply sum_congr rfl; intro j hj; obtain ⟨hji,hjr⟩:=mem_erase.mp hj
        have hjn:j≤n:=by have:=mem_range.mp hjr;omega
        simp [mask,hw,hji,hjn]
      _=_:=by simp [hs]
  have hrid:Real.sqrt (mass w.p {i})/Real.sqrt (mass w.p {i}ᶜ/n)=r:=by
    have hnR : 0<(n:ℝ):=by exact_mod_cast hn
    have hp0:0<r^2+(n:ℝ):=by positivity
    rw [hb,ha,show ((n:ℝ)/(r^2+n))/n=1/(r^2+n) by field_simp [hnR.ne',hp0.ne'],Real.sqrt_div (sq_nonneg _),Real.sqrt_sq hr.le,Real.sqrt_div zero_le_one,Real.sqrt_one]
    field_simp [(Real.sqrt_pos.mpr hp0).ne']
  refine ⟨i,hi,?_⟩
  change mass w.p {i}-mass y.p {i}=finiteRaw n r
  rw [exact_group_win gamma spec {i} h0 h1 n hn HB HA,hrid]
end PairSampling
