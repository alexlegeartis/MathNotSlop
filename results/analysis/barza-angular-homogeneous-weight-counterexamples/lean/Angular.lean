import Scalar
open MeasureTheory Set
open scoped ENNReal NNReal
namespace Barza
noncomputable section

def UM (r M:ℝ) : ℝ→ℝ := primitive (uAng r M)
def VM (M:ℝ) : ℝ→ℝ := primitive (vAng M)
def JM (M:ℝ) : ℝ→ℝ := tail (VM M)

lemma UM_nonneg (r M t:ℝ) : 0≤UM r M t:=ENNReal.toReal_nonneg
lemma VM_pos {M t:ℝ} (hM:0≤M) (ht:0<t) : 0<VM M t := ht.trans_le (vAng_primitive hM ht).2.1
lemma JM_bounds {M t:ℝ} (hM:0≤M) (ht:0<t) :
    tailMass (VM M) t≠∞ ∧ 1/t≤JM M t ∧ JM M t≤(1+M)/t :=
  tail_bounds (by positivity) ht (fun s hs=>(vAng_primitive hM hs).2.1) (fun s hs=>(vAng_primitive hM hs).2.2)
lemma JM_pos {M t:ℝ} (hM:0≤M) (ht:0<t) : 0<JM M t := (one_div_pos.mpr ht).trans_le (JM_bounds hM ht).2.1

lemma angularTerm_nonneg {U V J:ℝ→ℝ} {p q t:ℝ} (ht:0<t) (hu:0≤U t) (hv:0<V t) (hj:0<J t) :
    0≤angularTerm U V J p q t := by
  unfold angularTerm
  exact mul_nonneg (Real.rpow_nonneg (div_nonneg (mul_nonneg (Real.rpow_nonneg ht.le _) hu) hv.le) _) (Real.rpow_nonneg hj.le _)

/-- The source term raised to q, under its positive denominators. -/
lemma angularTerm_qpower {U V J:ℝ→ℝ} {p q t:ℝ} (hp:0<p) (hq:0<q) (ht:0<t)
    (hu:0≤U t) (hv:0<V t) (hj:0<J t) :
    (angularTerm U V J p q t)^q=angularPow U V J (q/p) t := by
  let B:=t^(-2*(q/p-1))*U t/V t
  have hB:0≤B:=div_nonneg (mul_nonneg (Real.rpow_nonneg ht.le _) hu) hv.le
  change (B^(1/q)*(J t)^(1/q-1/p))^q=B*(J t)^(1-q/p)
  rw [Real.mul_rpow (Real.rpow_nonneg hB _) (Real.rpow_nonneg hj.le _),←Real.rpow_mul hB,←Real.rpow_mul hj.le,
    show 1/q*q=1 by field_simp [hq.ne'],Real.rpow_one,
    show (1/q-1/p)*q=1-q/p by field_simp [hp.ne',hq.ne']]

lemma pow_factor {r t:ℝ} (ht:0<t) : t^(-2*(r-1))*t^r/t=t^(1-r) := by
  rw [div_eq_mul_inv,←Real.rpow_neg_one t,←Real.rpow_add ht,←Real.rpow_add ht]
  congr 1; ring
lemma inverse_pow {r t:ℝ} (ht:0<t) : (1/t)^(1-r)=t^(r-1) := by
  rw [one_div,←Real.rpow_neg_one t,←Real.rpow_mul ht.le]
  congr 1; ring

lemma angularPow_upper {r M t:ℝ} (hr:1≤r) (hM:0≤M) (ht:0<t) :
    angularPow (UM r M) (VM M) (JM M) r t≤1+M^r := by
  have hV:=VM_pos hM ht
  have hJ:=JM_pos hM ht
  have hU:=UM_nonneg r M t
  have hUhi:UM r M t≤(1+M^r)*t^r:=(uAng_upper hr hM ht).2
  have hVlo:t≤VM M t:=(vAng_primitive hM ht).2.1
  have hJlo:1/t≤JM M t:=(JM_bounds hM ht).2.1
  let b:=t^(-2*(r-1))*UM r M t/VM M t
  have hb:0≤b:=div_nonneg (mul_nonneg (Real.rpow_nonneg ht.le _) hU) hV.le
  have hbhi:b≤(1+M^r)*t^(1-r) := by
    calc
      b ≤ t^(-2*(r-1))*UM r M t/t:=div_le_div_of_nonneg_left (mul_nonneg (Real.rpow_nonneg ht.le _) hU) ht hVlo
      _ ≤ t^(-2*(r-1))*((1+M^r)*t^r)/t :=
        (div_le_div_iff_of_pos_right ht).mpr (mul_le_mul_of_nonneg_left hUhi (Real.rpow_nonneg ht.le _))
      _ = (1+M^r)*(t^(-2*(r-1))*t^r/t) := by ring
      _ = _ := by rw [pow_factor ht]
  have hjpow:(JM M t)^(1-r)≤t^(r-1) := by
    have H:=Real.rpow_le_rpow_of_nonpos (one_div_pos.mpr ht) hJlo (sub_nonpos.mpr hr)
    rwa [inverse_pow ht] at H
  unfold angularPow
  calc
    b*(JM M t)^(1-r) ≤ ((1+M^r)*t^(1-r))*t^(r-1) :=
      mul_le_mul hbhi hjpow (Real.rpow_nonneg hJ.le _) (by positivity)
    _ = _ := by
      rw [mul_assoc,←Real.rpow_add ht,show 1-r+(r-1)=0 by ring,Real.rpow_zero,mul_one]

def lowerConst (r:ℝ) : ℝ := (2:ℝ)^(-2*(r-1))/2
lemma lowerConst_pos (r:ℝ) : 0<lowerConst r:=by unfold lowerConst; positivity

lemma angularPow_lower {r M:ℝ} (hr:1≤r) (hM:1≤M) :
    lowerConst r*M≤angularPow (UM r M) (VM M) (JM M) r 2 := by
  have hm:0<M:=zero_lt_one.trans_le hM
  have hJ:=JM_pos hm.le (by norm_num : (0:ℝ)<2)
  have Jhi:JM M 2≤M := ((JM_bounds hm.le (by norm_num : (0:ℝ)<2)).2.2).trans (by linarith)
  have H:=uAng_two_lower hr hm.le
  have HU:M^r≤UM r M 2:=H
  have HV:VM M 2=2:=vAng_two hm.le
  have hB:lowerConst r*M^r≤(2:ℝ)^(-2*(r-1))*UM r M 2/VM M 2 := by
    rw [HV,lowerConst]
    calc
      _ = (2:ℝ)^(-2*(r-1))*M^r/2 := by ring
      _ ≤ _ := (div_le_div_iff_of_pos_right (by norm_num : (0:ℝ)<2)).mpr
        (mul_le_mul_of_nonneg_left HU (Real.rpow_nonneg (by norm_num) _))
  have hJpow:M^(1-r)≤(JM M 2)^(1-r):=Real.rpow_le_rpow_of_nonpos hJ Jhi (sub_nonpos.mpr hr)
  unfold angularPow
  calc
    _ = (lowerConst r*M^r)*M^(1-r) := by rw [mul_assoc,←Real.rpow_add hm,show r+(1-r)=1 by ring,Real.rpow_one]
    _ ≤ _ := mul_le_mul hB hJpow (Real.rpow_nonneg hm.le _) (by positivity [UM_nonneg r M 2,VM_pos hm.le (by norm_num : (0:ℝ)<2)])

/-- A finite upper bound for the actual angular supremum at every fixed M. -/
theorem angular_upper {p q M:ℝ} (hp:0<p) (hpq:p≤q) (hM:0≤M) :
    angular (UM (q/p) M) (VM M) (JM M) p q≤ENNReal.ofReal ((1+M^(q/p))^(1/q)) := by
  have hq:=hp.trans_le hpq
  have hr:1≤q/p:=(le_div_iff₀ hp).mpr (by simpa using hpq)
  unfold angular
  apply iSup_le
  intro t
  have ht:t.val>0:=t.property
  have hterm:=angularTerm_nonneg (p:=p) (q:=q) ht (UM_nonneg (q/p) M t.val) (VM_pos hM ht) (JM_pos hM ht)
  have hB:0≤1+M^(q/p):=by positivity
  have hpow:=angularTerm_qpower hp hq ht (UM_nonneg (q/p) M t.val) (VM_pos hM ht) (JM_pos hM ht)
  have H: (angularTerm (UM (q/p) M) (VM M) (JM M) p q t.val)^q≤1+M^(q/p):=
    hpow.trans_le (angularPow_upper hr hM ht)
  have he:((1+M^(q/p))^(1/q))^q=1+M^(q/p) := by
    rw [←Real.rpow_mul hB,show 1/q*q=1 by field_simp [hq.ne'],Real.rpow_one]
  apply ENNReal.ofReal_le_ofReal
  exact (Real.rpow_le_rpow_iff hterm (Real.rpow_nonneg hB _) hq).mp (he.symm ▸ H)

/-- The same finite angular supremum can exceed any prescribed real bound. -/
theorem angular_unbounded_family {p q L:ℝ} (hp:0<p) (hpq:p≤q) (hL:0≤L) :
    ∃ M:ℝ,1≤M ∧ angular (UM (q/p) M) (VM M) (JM M) p q≠∞ ∧
      ENNReal.ofReal L<angular (UM (q/p) M) (VM M) (JM M) p q := by
  have hq:=hp.trans_le hpq
  have hr:1≤q/p:=(le_div_iff₀ hp).mpr (by simpa using hpq)
  let c:=lowerConst (q/p)
  have hc:0<c:=lowerConst_pos _
  let M:=max 1 ((L^q+1)/c)
  have hM:1≤M:=le_max_left _ _
  have hm:0≤M:=zero_le_one.trans hM
  have hbig:L^q+1≤c*M:=by
    have H: (L^q+1)/c≤M:=le_max_right _ _
    have he: L^q+1≤M*c:=(div_le_iff₀ hc).mp H
    simpa [mul_comm] using he
  have hlo:=angularPow_lower hr hM
  change c*M≤_ at hlo
  have hpow:=angularTerm_qpower hp hq (by norm_num : (0:ℝ)<2)
    (UM_nonneg (q/p) M 2) (VM_pos hm (by norm_num)) (JM_pos hm (by norm_num))
  have hterm:=angularTerm_nonneg (by norm_num : (0:ℝ)<2) (UM_nonneg (q/p) M 2) (VM_pos hm (by norm_num)) (JM_pos hm (by norm_num)) (p:=p) (q:=q)
  have hcross:L^q<(angularTerm (UM (q/p) M) (VM M) (JM M) p q 2)^q:=
    (by linarith : L^q<c*M).trans_le (hlo.trans_eq hpow.symm)
  have H:= (Real.rpow_lt_rpow_iff hL hterm hq).mp hcross
  refine ⟨M,hM,ne_top_of_le_ne_top ENNReal.ofReal_ne_top (angular_upper hp hpq hm),?_⟩
  exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hL).mpr H).trans_le (le_iSup (fun t: {t:ℝ // 0<t}=>
    ENNReal.ofReal (angularTerm (UM (q/p) M) (VM M) (JM M) p q t.val)) ⟨2,by norm_num⟩)
end
end Barza
