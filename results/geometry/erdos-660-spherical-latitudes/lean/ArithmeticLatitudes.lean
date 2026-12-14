import ArithmeticTrace
namespace OSP.Erdos660

theorem root_surj (m : ℕ) (hm : 0<m) {x : ℂ} (hx : x^m=1) :
    ∃ j<m,ringRoot m^j=x := by
  have hx0 := root_nonzero_of_period hm hx
  have Hm : (m:ℂ)≠0 := by exact_mod_cast hm.ne'
  have Hmi : (0:ℤ)<(m:ℤ) := by exact_mod_cast hm
  have H : Complex.exp ((m:ℂ)*Complex.log x)=1 := by rw [Complex.exp_nat_mul,Complex.exp_log hx0,hx]
  obtain ⟨k,hk⟩ := Complex.exp_eq_one_iff.mp H
  have HH : Complex.log x=(k:ℂ)*(2*Real.pi*Complex.I)/m := by
    apply (eq_div_iff Hm).2
    simpa [mul_comm] using hk
  have HH' : x=ringRoot m^k := by
    rw [root_zpow,←Complex.exp_log hx0,HH]
    unfold cis
    congr 1
    push_cast
    ring
  let j := (k%(m:ℤ)).toNat
  have jcast : (j:ℤ)=k%(m:ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ Hmi.ne')
  have jbound : j<m := by
    have h := Int.emod_lt_of_pos k Hmi
    rw [←jcast] at h
    exact_mod_cast h
  refine ⟨j,jbound,?_⟩
  have E := Int.emod_add_mul_ediv k (m:ℤ)
  rw [←jcast] at E
  rw [HH',←E,zpow_add₀ (show ringRoot m≠0 from cis_ne_zero _),zpow_mul,zpow_natCast,zpow_natCast,
    root_period _ hm.ne',one_zpow,mul_one]

theorem phase_either {m : ℕ} (_hm : 0<m) (ho : Odd m) {u : ℂ} (hu : u^(2*m)=1) :
    (u^m=1) ∨ ((-u)^m=1) := by
  rw [Nat.mul_comm,pow_mul,pow_two] at hu
  have H : (u^m-1)*(u^m+1)=0 := by linear_combination hu
  rcases mul_eq_zero.mp H with h|h
  · exact .inl (sub_eq_zero.mp h)
  · right
    rw [ho.neg_pow,eq_neg_of_add_eq_zero_left h,neg_neg]

theorem cis_sub (a b : ℝ) : cis (a-b) = cis a / cis b := by
  rw [sub_eq_add_neg,←cis_mul,←cis_inv,div_eq_mul_inv]

theorem cross_equal_order_realized (m : ℕ) (hm : 0<m) (R S z w θ η : ℝ)
    (hR : R^2+z^2=1) (hS : S^2+w^2=1)
    {x : ℂ} (hx : x^m=1) :
    ∃ p<m, phaseTrace (2-2*z*w) (R*S) (cis (θ-η)) x =
      ringDist R S z w (angle m θ p) (angle m η 0) := by
  obtain ⟨p,hp,hpx⟩ := root_surj m hm hx
  refine ⟨p,hp,?_⟩
  rw [←hpx,root_pow,phaseTrace_cis,ringDist,squared_latitude_distance _ _ _ _ _ _ hR hS]
  have hE : θ-η+2*Real.pi*(p:ℝ)/m=angle m θ p-angle m η 0 := by
    unfold angle
    push_cast
    ring
  rw [hE]

theorem sign_trace_positive (C A : ℚ) {u x : ℂ} (h : u*x=x) :
    phaseTrace (C:ℝ) (A:ℝ) u x=signedTrace C A x := by
  rw [phaseTrace,h,signedTrace]
  push_cast
  rfl

theorem sign_trace_negative (C A : ℚ) {u x y : ℂ} (_hy : y≠0) (h : u*x= -y) :
    phaseTrace (C:ℝ) (A:ℝ) u x=signedTrace C (-A) y := by
  rw [phaseTrace,h,inv_neg,signedTrace]
  push_cast
  ring

#print axioms root_surj
#print axioms phase_either
#print axioms cross_equal_order_realized
end OSP.Erdos660

namespace OSP.Erdos660

theorem pair_dist_member {ι : Type*} [Fintype ι] (m : ℕ)
    (R z θ : ι→ℝ) {i j : ι} {p q : ℕ} (hp : p<m) (hq : q<m) (h : i≠j ∨ p≠q) :
    ringDist (R i) (R j) (z i) (z j) (angle m (θ i) p) (angle m (θ j) q) ∈
      latitudeDistances (fun _=>m) R z θ := by
  classical
  apply Finset.mem_biUnion.mpr
  refine ⟨(i,j),Finset.mem_univ _,Finset.mem_image.mpr ⟨(p,q),?_,rfl⟩⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr hp,Finset.mem_range.mpr hq⟩,h⟩

theorem pair_trace_at {ι : Type*} [Fintype ι] (m : ℕ) (R z θ : ι → ℝ)
    {i j : ι} (hi : (R i)^2+(z i)^2=1) (hj : (R j)^2+(z j)^2=1)
    (p : ℕ) :
    phaseTrace (2-2*z i*z j) (R i*R j) (cis (θ i-θ j)) (ringRoot m^p) =
      ringDist (R i) (R j) (z i) (z j) (angle m (θ i) p) (angle m (θ j) 0) := by
  have H := phaseTrace_cross_distance (θ i) (θ j) (R i) (R j) (z i) (z j)
    m 1 1 p 0 hi hj
  simpa [angle,ringDist] using H

noncomputable def pairKey {ι : Type*} (R z : ι→ℚ) (p : ι×ι) : ℚ×ℚ :=
  (2-2*z p.1*z p.2,R p.1*R p.2)

theorem actual_signed_pair {ι : Type*} [Fintype ι] (m : ℕ)
    (hm : 0<m) (ho : Odd m)
    (R z : ι→ℚ) (θ : ι→ℝ) (hs : ∀ i,((R i:ℚ):ℝ)^2+((z i:ℚ):ℝ)^2=1)
    (hphase : ∀ i, cis (θ i)^(2*m)=1) (i j : ι) :
    ∃ A : ℚ, |A|=|(pairKey R z (i,j)).2| ∧
      signedList m (pairKey R z (i,j)).1 A ⊆
        latitudeDistances (fun _=>m) (fun i => (R i:ℝ)) (fun i => (z i:ℝ)) θ := by
  classical
  let C := (pairKey R z (i,j)).1
  let B := (pairKey R z (i,j)).2
  let u := cis (θ i-θ j)
  have hu : u^(2*m)=1 := by
    change cis (θ i-θ j)^(2*m)=1
    rw [cis_sub,div_pow,hphase,hphase,div_one]
  have Hdist (k : ℕ) (hk : k<m) (hij : i≠j ∨ k≠0) :
      phaseTrace (C:ℝ) (B:ℝ) u (ringRoot m^k) ∈
        latitudeDistances (fun _=>m) (fun i => (R i:ℝ)) (fun i => (z i:ℝ)) θ := by
    have H := pair_trace_at m (fun i => (R i:ℝ)) (fun i => (z i:ℝ)) θ (hs i) (hs j) k
    simp only [C,B,pairKey, Rat.cast_sub, Rat.cast_mul,Rat.cast_ofNat,u]
    rw [H]
    exact pair_dist_member _ _ _ _ hk hm hij
  have powEq (x : ℂ) (hx : x^m=1) (k : ℕ) :
      (x⁻¹*ringRoot m^(k+1))^m=1 := by
    rw [mul_pow,inv_root hx,←pow_mul,Nat.mul_comm,pow_mul,root_period _ hm.ne',one_pow,mul_one]
  have Hcert (x : ℂ) (hx : x^m=1) (k : ℕ)
      (H : ∀ p,ringRoot m^p=x⁻¹*ringRoot m^(k+1)→ i=j → p≠0) :
      ∃ p<m, u*ringRoot m^p=u*(x⁻¹*ringRoot m^(k+1)) ∧ (i≠j ∨ p≠0) := by
    obtain ⟨p,hp,he⟩ := root_surj m hm (powEq x hx k)
    refine ⟨p,hp,congrArg (u*·) he,?_⟩
    by_cases E : i=j
    · exact .inr (H p he E)
    · exact .inl E
  rcases phase_either hm ho hu with hu1|hu1
  · refine ⟨B,rfl,?_⟩
    intro w hw
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hw
    have Hk := Finset.mem_range.mp hk
    obtain ⟨p,hp,Ep,hij⟩ := Hcert u hu1 k (by
      intro p he E e0
      subst j
      subst p
      have E1 : u=1 := by simp [u,cis]
      have HH : ringRoot m^(k+1)=ringRoot m^0 := by simpa [E1] using he.symm
      have ee := root_inj m (i:=k+1) (j:=0) (by omega) hm HH
      omega)
    have EU : u*ringRoot m^p=ringRoot m^(k+1) := by
      rw [Ep,←mul_assoc,mul_inv_cancel₀ (root_nonzero_of_period hm hu1),one_mul]
    have hD := Hdist p hp hij
    rw [phaseTrace,EU] at hD
    simpa [signedTrace] using hD
  · refine ⟨-B,abs_neg _,?_⟩
    intro w hw
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨p,hp,Ep,hij⟩ := Hcert (-u) hu1 k (by
      intro _ _ E
      subst j
      have E1 : u=1 := by simp [u,cis]
      rw [E1,ho.neg_pow,one_pow] at hu1
      norm_num at hu1)
    have EU : u*ringRoot m^p= -(ringRoot m^(k+1)) := by
      rw [Ep,inv_neg,neg_mul,mul_neg,←mul_assoc]
      have hu0 : u≠0 := cis_ne_zero _
      rw [mul_inv_cancel₀ hu0,one_mul]
    have Hd := Hdist p hp hij
    rw [sign_trace_negative C B (pow_ne_zero _ (cis_ne_zero _)) EU] at Hd
    exact Hd

noncomputable def arithmeticKeys {ι : Type*} [Fintype ι] (R z : ι→ℚ) : Finset (ℚ×ℚ) := by
  classical
  exact (Finset.univ : Finset (ι×ι)).image (pairKey R z)

theorem erdos660_arithmetic {ι : Type*} [Fintype ι] (M : MannFive) (m : ℕ)
    (hm : 0<m) (ho : Odd m) (hc : m.Coprime 30)
    (R z : ι→ℚ) (θ : ι→ℝ) (hR : ∀ i,0<R i)
    (hs : ∀ i,((R i:ℚ):ℝ)^2+((z i:ℚ):ℝ)^2=1)
    (hphase : ∀ i, cis (θ i)^(2*m)=1) :
    (arithmeticKeys R z).card*((m-1)/2) ≤
      (latitudeDistances (fun _=>m) (fun i => (R i:ℝ)) (fun i => (z i:ℝ)) θ).card := by
  classical
  let g := arithmeticKeys R z
  let T := latitudeDistances (fun _=>m) (fun i => (R i:ℝ)) (fun i => (z i:ℝ)) θ
  have E (p : ℚ×ℚ) : p∈g → ∃ A:ℚ, |A|=p.2 ∧ 0<p.2 ∧ signedList m p.1 A ⊆ T := by
    intro hp
    obtain ⟨ij,_,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨A,ha,hsub⟩ := actual_signed_pair m hm ho R z θ hs hphase ij.1 ij.2
    have hp : 0<(pairKey R z ij).2 := mul_pos (hR _) (hR _)
    refine ⟨A,?_,hp,hsub⟩
    simpa only [abs_of_pos hp] using ha
  have EX (p : ℚ×ℚ) : ∃ A:ℚ, p∈g → |A|=p.2 ∧ 0<p.2 ∧ signedList m p.1 A ⊆ T := by
    by_cases h : p∈g
    · obtain ⟨A,ha,hp,hsub⟩ := E p h
      exact ⟨A,fun _=>⟨ha,hp,hsub⟩⟩
    · exact ⟨1,fun hh => False.elim (h hh)⟩
  choose A HA using EX
  exact arithmetic_count M hm hc g Prod.fst A
    (fun p hp => by
      intro H
      have hh := (HA p hp).1
      rw [H,abs_zero] at hh
      exact ((HA p hp).2.1.ne') hh.symm)
    (fun i hi j hj hij e => by
      apply hij
      rw [(HA i hi).1,(HA j hj).1] at e
      exact e)
    T (fun i hi => (HA i hi).2.2)

#print axioms actual_signed_pair
#print axioms erdos660_arithmetic
end OSP.Erdos660

namespace OSP.Erdos660
theorem number_of_arithmetic_keys {ι : Type*} [Fintype ι]
    (R z : ι→ℚ) (hR : ∀ i,0<R i) (hs : ∀ i,(R i)^2+(z i)^2=1)
    (hz : Function.Injective z) : Fintype.card ι ≤ (arithmeticKeys R z).card := by
  classical
  let J (i : ι) := ∃ j, R i=R j ∧ z i<z j
  let other (i : ι) := if h : J i then Classical.choose h else i
  let f := fun i => pairKey R z (i,other i)
  have fp (i : ι) : R i=R (other i) := by
    by_cases h : J i
    · simpa only [other,dif_pos h] using (Classical.choose_spec h).1
    · simp [other,h]
  have sqeq {i j : ι} (h : R i=R j) : z i*z i=z j*z j := by
    have hi:=hs i
    have hj:=hs j
    rw [h] at hi
    nlinarith only [hi,hj]
  have partner {i j : ι} (h : R i=R j) (hn : i≠j) : z j= -z i := by
    have E : (z i-z j)*(z i+z j)=0 := by linear_combination sqeq h
    rcases mul_eq_zero.mp E with H|H
    · exact False.elim (hn (hz (sub_eq_zero.mp H)))
    · linarith
  have fo (i : ι) :
      if J i then 2-2*z i*z i < (f i).1 else (f i).1=2-2*z i*z i := by
    by_cases h : J i
    · have E : z i<z (other i) := by simpa only [other,dif_pos h] using (Classical.choose_spec h).2
      have ne : i≠other i := by intro h; rw [←h] at E; exact (lt_irrefl _) E
      have H := partner (fp i) ne
      simp only [if_pos h, f, pairKey, H]
      have zi : z i≠0 := by intro e; rw [H,e,neg_zero] at E; exact (lt_irrefl _) E
      nlinarith [sq_pos_of_ne_zero zi]
    · simp [h,f,pairKey,other]
  have hf : Function.Injective f := by
    intro i j fe
    by_contra hn
    have Ea := congrArg Prod.snd fe
    change R i*R (other i)=R j*R (other j) at Ea
    rw [←fp i,←fp j] at Ea
    have HR : R i=R j := by
      have H : (R i-R j)*(R i+R j)=0 := by linear_combination Ea
      exact sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_right (add_pos (hR i) (hR j)).ne')
    have neq : z i≠z j := fun e => hn (hz e)
    have SE := sqeq HR
    have ee : 2-2*z i*z i=2-2*z j*z j := by linear_combination (-2)*SE
    have one (h : z i<z j) : ¬J j := by
      rintro ⟨k,hjk,ht⟩
      have Hk : z k= -z j := partner hjk (fun e => by rw [e] at ht; exact (lt_irrefl _) ht)
      have Hi := partner HR.symm (fun e => hn e.symm)
      rw [←Hi] at Hk
      rw [Hk] at ht
      exact (not_lt_of_ge h.le) ht
    rcases lt_or_gt_of_ne neq with h|h
    · have hi := fo i
      have hj := fo j
      rw [if_pos (show J i from ⟨j,HR,h⟩),fe] at hi
      rw [if_neg (one h)] at hj
      rw [hj,ee] at hi
      exact (lt_irrefl _) hi
    · have hi := fo i
      have hj := fo j
      have H' : ¬J i := by
        rintro ⟨k,hik,ht⟩
        have Hk := partner hik (fun e => by rw [e] at ht; exact (lt_irrefl _) ht)
        rw [←partner HR hn] at Hk
        rw [Hk] at ht
        exact (not_lt_of_ge h.le) ht
      rw [if_pos (show J j from ⟨i,HR.symm,h⟩),←fe] at hj
      rw [if_neg H'] at hi
      rw [hi,ee] at hj
      exact (lt_irrefl _) hj
  have H : ((Finset.univ:Finset ι).image f)⊆arithmeticKeys R z := by
    intro q hq
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hq
    exact Finset.mem_image.mpr ⟨(i,other i),Finset.mem_univ _,rfl⟩
  have hh := Finset.card_le_card H
  rwa [Finset.card_image_of_injective _ hf,Finset.card_univ] at hh

#print axioms number_of_arithmetic_keys
end OSP.Erdos660
