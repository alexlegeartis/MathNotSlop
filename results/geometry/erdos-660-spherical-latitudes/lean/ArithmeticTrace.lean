import SparseMann
namespace OSP.Erdos660
open scoped BigOperators

noncomputable def signedTrace (C A : ℚ) (x : ℂ) : ℂ := (C:ℂ) - (A:ℂ)*(x+x⁻¹)

theorem inv_root {m : ℕ} {x : ℂ} (h : x^m=1) : (x⁻¹)^m=1 := by rw [inv_pow,h,inv_one]

theorem root_not_self_inverse {m : ℕ} (hm : 0<m) (hc : m.Coprime 30) {x : ℂ}
    (hx : x^m=1) (hx1 : x≠1) : x≠x⁻¹ := by
  intro e
  have H2 : x^2=1 := by
    calc
      x^2 = x*x := pow_two x
      _ = x*x⁻¹ := congrArg (x*·) e
      _ = 1 := mul_inv_cancel₀ (root_nonzero_of_period hm hx)
  have H30 : x^30=1 := by rw [show (30:ℕ)=2*15 by decide,pow_mul,H2,one_pow]
  exact hx1 (coprime_root_powers hc (root_nonzero_of_period hm hx) one_ne_zero
    (by simpa using hx) (by simpa using H30))

theorem signedTrace_eq (M : MannFive) {m : ℕ} (hm : 0<m) (hc : m.Coprime 30)
    (C A D B : ℚ) {x y : ℂ} (hx : x^m=1) (hy : y^m=1)
    (hx1 : x≠1) (hy1 : y≠1) (hA : A≠0)
    (h : signedTrace C A x=signedTrace D B y) :
    C=D ∧ A=B ∧ (x=y ∨ x=y⁻¹) := by
  classical
  let s : Finset ℂ := {1,x,x⁻¹,y,y⁻¹}
  let c : ℂ → ℚ := fun v =>
    (if v=1 then C-D else 0) - (if v=x then A else 0) -
      (if v=x⁻¹ then A else 0) + (if v=y then B else 0) + (if v=y⁻¹ then B else 0)
  have hc' : s.card≤5 := by
    exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
      ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right
        ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right
          ((Finset.card_insert_le _ _).trans (by simp)) 1)) 1)) 1)
  have hroot : ∀ v∈s,v^m=1 := by
    intro v hv
    simp only [s,Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl
    · simp
    · exact hx
    · exact inv_root hx
    · exact hy
    · exact inv_root hy
  have tag (w : ℂ) (a : ℂ) (hw : w∈s) :
      ∑ v∈s, (if v=w then a else 0)*v = a*w := by
    simp only [ite_mul,zero_mul,Finset.sum_ite_eq',hw,if_true]
  have hv : (∑ v∈s, (c v:ℂ)*v)=0 := by
    have castIf (p : Prop) [Decidable p] (a b : ℚ) :
        ((if p then a else b:ℚ):ℂ)=(if p then (a:ℂ) else (b:ℂ)) := by split <;> rfl
    simp only [c,Rat.cast_add,Rat.cast_sub,castIf,Rat.cast_zero,add_mul,sub_mul,
      Finset.sum_add_distrib,Finset.sum_sub_distrib]
    rw [tag,tag,tag,tag,tag]
    · simp only [mul_one]
      unfold signedTrace at h
      linear_combination h
    all_goals simp [s]
  have H0 := sparse_indep M hm hc s c hc' hroot hv
  have Xinv : x≠x⁻¹ := root_not_self_inverse hm hc hx hx1
  have Yinv : y≠y⁻¹ := root_not_self_inverse hm hc hy hy1
  have Xi1 : x⁻¹≠1 := by simpa using hx1
  have Yi1 : y⁻¹≠1 := by simpa using hy1
  have HC : C=D := by
    have HH := H0 1 (by simp [s])
    simpa [c,hx1.symm,hy1.symm,Xi1.symm,Yi1.symm,sub_eq_zero] using HH
  have HX := H0 x (by simp [s])
  by_cases e : x=y
  · subst y
    simp [c,hx1,Xinv] at HX
    exact ⟨HC,by linarith,.inl rfl⟩
  · by_cases ee : x=y⁻¹
    · simp [c,ee,Yi1,Yinv.symm] at HX
      exact ⟨HC,by linarith,.inr ee⟩
    · have h' : A=0 := by simpa [c,hx1,Xinv,e,ee] using HX
      exact False.elim (hA h')

#print axioms signedTrace_eq
end OSP.Erdos660

namespace OSP.Erdos660
open scoped BigOperators
noncomputable def signedList (m : ℕ) (C A : ℚ) : Finset ℂ := by
  classical
  exact (Finset.range ((m-1)/2)).image (fun j => signedTrace C A (ringRoot m^(j+1)))

theorem signedList_card (M : MannFive) {m : ℕ} (hm : 0<m) (hc : m.Coprime 30)
    (C A : ℚ) (hA : A≠0) : (signedList m C A).card=(m-1)/2 := by
  classical
  unfold signedList
  rw [Finset.card_image_of_injOn,Finset.card_range]
  intro j hj k hk E
  have Hj := Finset.mem_range.mp hj
  have Hk := Finset.mem_range.mp hk
  let x := ringRoot m^(j+1)
  let y := ringRoot m^(k+1)
  have RR (i:ℕ) : (ringRoot m^i)^m=1 := by rw [←pow_mul,Nat.mul_comm,pow_mul,root_period _ hm.ne',one_pow]
  have RN (i:ℕ) (hi : 0 < i) (hi' : i < m) : ringRoot m^i≠1 := by
    intro e
    have H := root_inj m (i:=i) (j:=0) hi' hm (show ringRoot m^i=ringRoot m^0 by simpa using e)
    omega
  have H := (signedTrace_eq M hm hc C A C A (RR (j+1)) (RR (k+1))
    (RN (j+1) (by omega) (by omega)) (RN (k+1) (by omega) (by omega)) hA E).2.2
  rcases H with H|H
  · have hh := root_inj m (show j+1<m by omega) (show k+1<m by omega) H
    omega
  · have hh : ringRoot m^(j+1+(k+1))=ringRoot m^0 := by
      rw [pow_add,H,pow_zero]
      exact inv_mul_cancel₀ (pow_ne_zero _ (cis_ne_zero _))
    have h' := root_inj m (i:=j+1+(k+1)) (j:=0) (by omega) hm hh
    omega

theorem signedList_disjoint (M : MannFive) {m : ℕ} (hm : 0<m) (hc : m.Coprime 30)
    (C A D B : ℚ) (hA : A≠0) (hd : (C,|A|)≠(D,|B|)) :
    Disjoint (signedList m C A) (signedList m D B) := by
  classical
  refine Finset.disjoint_left.mpr ?_
  intro v hv hw
  obtain ⟨j,hj,hvj⟩ := Finset.mem_image.mp hv
  obtain ⟨k,hk,hvk⟩ := Finset.mem_image.mp hw
  have Hj := Finset.mem_range.mp hj
  have Hk := Finset.mem_range.mp hk
  have RR (i:ℕ) : (ringRoot m^i)^m=1 := by rw [←pow_mul,Nat.mul_comm,pow_mul,root_period _ hm.ne',one_pow]
  have RN (i:ℕ) (hi : 0 < i) (hi' : i < m) : ringRoot m^i≠1 := by
    intro e
    have H := root_inj m (i:=i) (j:=0) hi' hm (show ringRoot m^i=ringRoot m^0 by simpa using e)
    omega
  have H := signedTrace_eq M hm hc C A D B (RR (j+1)) (RR (k+1))
    (RN (j+1) (by omega) (by omega)) (RN (k+1) (by omega) (by omega)) hA (hvj.trans hvk.symm)
  exact hd (Prod.ext H.1 (congrArg abs H.2.1))

theorem arithmetic_count (M : MannFive) {m : ℕ} (hm : 0<m) (hc : m.Coprime 30)
    {ι : Type*} [DecidableEq ι] (g : Finset ι) (C A : ι→ℚ)
    (hA : ∀ i∈g,A i≠0) (hd : ∀ i∈g,∀ j∈g,i≠j→(C i,|A i|)≠(C j,|A j|))
    (T : Finset ℂ) (hT : ∀ i∈g, signedList m (C i) (A i)⊆T) :
    g.card*((m-1)/2)≤T.card := by
  classical
  exact disjoint_family_lower g (fun i=>signedList m (C i) (A i)) T _
    (fun i hi => (signedList_card M hm hc _ _ (hA i hi)).ge) hT
    (fun i hi j hj h => signedList_disjoint M hm hc _ _ _ _ (hA i hi) (hd i hi j hj h))

#print axioms arithmetic_count
end OSP.Erdos660
