import Bad

open Finset Nat
open scoped BigOperators
namespace ErdosShift

theorem primes_above (t P : ℕ) : ∃ Q : Finset ℕ, Q.card=t ∧ ∀ q∈Q,q.Prime ∧ P<q := by
  induction t with
  | zero => exact ⟨∅,by simp⟩
  | succ t ih =>
    obtain ⟨Q,hcard,hQ⟩ := ih
    obtain ⟨q,hq,hprime⟩ := Nat.exists_infinite_primes (max P (Q.sup id)+1)
    have hnot : q∉Q := by
      intro hqQ
      have h := Finset.le_sup (f:=id) hqQ
      have h' := le_max_right P (Q.sup id)
      dsimp at h
      omega
    refine ⟨insert q Q,by rw [Finset.card_insert_of_notMem hnot,hcard],?_⟩
    intro p hp
    obtain rfl|hp := Finset.mem_insert.mp hp
    · exact ⟨hprime,by have := le_max_left P (Q.sup id); omega⟩
    · exact hQ p hp

def bExp (h : ℕ) : ℕ := if h=1 then 2 else h
theorem bExp_pos {h : ℕ} (hh : 0<h) : 0<bExp h := by unfold bExp; split <;> omega
theorem bExp_ge2 {h : ℕ} (hh : 0<h) : 2≤bExp h := by unfold bExp; split <;> omega

noncomputable def Lplan (P A : ℕ) {H Q : Finset ℕ} (e : H ≃ Q) (p : ℕ) : ℕ :=
  if p≤P then A else if hp : p∈Q then bExp (e.symm ⟨p,hp⟩).val+1 else 0

noncomputable def rplan (P : ℕ) {H Q : Finset ℕ} (e : H ≃ Q) (p : ℕ) : ℕ :=
  if p≤P then 0 else if hp : p∈Q then
    (e.symm ⟨p,hp⟩).val + p^bExp (e.symm ⟨p,hp⟩).val else 0

theorem Lplan_small {P A : ℕ} {H Q : Finset ℕ} (e : H≃Q) {p : ℕ} (hp : p≤P) :
    Lplan P A e p = A := by simp [Lplan,hp]
theorem rplan_small {P : ℕ} {H Q : Finset ℕ} (e : H≃Q) {p : ℕ} (hp : p≤P) :
    rplan P e p = 0 := by simp [rplan,hp]

theorem Lplan_private {P A : ℕ} {H Q : Finset ℕ} (e : H≃Q) (q : Q) (hq : P<q.val) :
    Lplan P A e q.val = bExp (e.symm q).val+1 := by
  simp [Lplan,show ¬q.val≤P by omega,q.property]
theorem rplan_private {P : ℕ} {H Q : Finset ℕ} (e : H≃Q) (q : Q) (hq : P<q.val) :
    rplan P e q.val = (e.symm q).val + q.val ^ bExp (e.symm q).val := by
  simp [rplan,show ¬q.val≤P by omega,q.property]

noncomputable def planConst (H : Finset ℕ) : ℝ := ∏ h∈H,J 6*((bExp h+1:ℕ):ℝ)^6

theorem planConst_pos (H : Finset ℕ) : 0<planConst H := by
  unfold planConst
  exact Finset.prod_pos fun _ _=>mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ)<1) (J_ge_one _)) (by positivity)

theorem privateConst_plan {P A : ℕ} {H Q : Finset ℕ} (e : H ≃ Q) (hQ : ∀ q∈Q,P<q) :
    privateConst 6 Q (Lplan P A e) = planConst H := by
  unfold privateConst planConst
  rw [← Finset.prod_coe_sort (s:=Q) (f:=fun q:ℕ=>J 6*(Lplan P A e q:ℝ)^6),
    ← Finset.prod_coe_sort (s:=H) (f:=fun h:ℕ=>J 6*((bExp h+1:ℕ):ℝ)^6)]
  apply Fintype.prod_equiv e.symm
  intro q
  rw [Lplan_private e q (hQ q q.property)]

theorem val_small_equal {p k m A : ℕ} (hp : p.Prime) (hk : 0<k) (hkm:k<m)
    (hdiv : p^A∣m) (hval : ¬p^A∣k) :
    (m-k).factorization p = k.factorization p := by
  have hn : 0<m-k := by omega
  have he (a : ℕ) (ha:a≤A) : p^a∣m-k ↔ p^a∣k := by
    have hm : p^a∣m := (pow_dvd_pow _ ha).trans hdiv
    constructor
    · intro hd
      have hh := Nat.dvd_sub hm hd
      simpa [show m-(m-k)=k by omega] using hh
    · intro hd
      exact Nat.dvd_sub hm hd
  have hK : k.factorization p<A := lt_of_not_ge (fun h => hval ((hp.pow_dvd_iff_le_factorization hk.ne').mpr h))
  have hN : (m-k).factorization p<A := by
    by_contra! h
    exact hval ((he A le_rfl).mp ((hp.pow_dvd_iff_le_factorization hn.ne').mpr h))
  apply le_antisymm
  · apply (hp.pow_dvd_iff_le_factorization hk.ne').mp
    exact (he _ hN.le).mp ((hp.pow_dvd_iff_le_factorization hn.ne').mpr le_rfl)
  · apply (hp.pow_dvd_iff_le_factorization hn.ne').mp
    exact (he _ hK.le).mpr ((hp.pow_dvd_iff_le_factorization hk.ne').mpr le_rfl)

theorem val_private {q h k m b : ℕ} (hq : q.Prime) (hkq : k<q) (hhq : h<q)
    (hkm : k<m) (hb : 0<b) (hm : m ≡ h+q^b [MOD q^(b+1)]) :
    (m-k).factorization q = if k=h then b else 0 := by
  have hn : 0<m-k := by omega
  by_cases hk : k=h
  · subst k
    rw [if_pos rfl]
    have h1 : m ≡ h [MOD q^b] :=
      (hm.of_dvd (pow_dvd_pow _ (Nat.le_succ b))).trans
        ((Nat.modEq_of_dvd' (show h≤h+q^b by omega) (by simp)).symm)
    have h2 : q^b∣m-h := h1.symm.dvd'
    have h3 : ¬q^(b+1)∣m-h := by
      intro hd
      have he := (Nat.modEq_of_dvd' hkm.le hd).trans hm
      have hd' := he.dvd'
      rw [show h+q^b-h=q^b by omega] at hd'
      have hle := Nat.le_of_dvd (pow_pos hq.pos _) hd'
      rw [pow_succ] at hle
      have hq2 := hq.two_le
      have hpos : 0<q^b := pow_pos hq.pos _
      nlinarith
    exact le_antisymm (by
      by_contra! h
      exact h3 ((hq.pow_dvd_iff_le_factorization hn.ne').mpr (by omega)))
      ((hq.pow_dvd_iff_le_factorization hn.ne').mp h2)
  · rw [if_neg hk]
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    have h1 : m ≡ h [MOD q] :=
      (hm.of_dvd (dvd_pow_self _ (by omega : b+1≠0))).trans
      ((Nat.modEq_of_dvd' (show h≤h+q^b by omega) (by
        rw [show h+q^b-h=q^b by omega]
        exact dvd_pow_self _ hb.ne')).symm)
    have h2 : k ≡ m [MOD q] := Nat.modEq_of_dvd' hkm.le hd
    have he := h2.trans h1
    exact hk (by simpa [Nat.ModEq,Nat.mod_eq_of_lt hkq,Nat.mod_eq_of_lt hhq] using he)

theorem d0_prod_cover (n : ℕ) (S : Finset ℕ)
    (h : ∀ p∈n.primeFactors, p∉S → n.factorization p≤1) :
    d0 n = ∏ p∈S,f (n.factorization p) := by
  unfold d0
  have h1 : (∏ p∈n.primeFactors,f (n.factorization p)) = ∏ p∈n.primeFactors∪S,f (n.factorization p) := by
    apply Finset.prod_subset Finset.subset_union_left
    intro p hp hnot
    rw [← Nat.support_factorization] at hnot
    simp [Finsupp.notMem_support_iff.mp hnot,f]
  have h2 : (∏ p∈S,f (n.factorization p)) = ∏ p∈n.primeFactors∪S,f (n.factorization p) := by
    apply Finset.prod_subset Finset.subset_union_right
    intro p hp hnot
    exact max_eq_left (h p ((Finset.mem_union.mp hp).resolve_right hnot) hnot)
  exact h1.trans h2.symm

theorem d0_prime {p : ℕ} (hp : p.Prime) : d0 p = 1 := by
  rw [d0, hp.primeFactors,Finset.prod_singleton,hp.factorization_self]
  decide

theorem plan_value {P A R m k : ℕ} {H Q : Finset ℕ} (e : H≃Q)
    (hQ : ∀ q∈Q,q.Prime ∧ P<q) (hH : ∀ h∈H,0<h ∧ h≤R)
    (hRP : R≤P) (hRA : R<2^A) (hm : R<m) (hk : 0<k) (hkR : k≤R)
    (he : event (primeSet P∪Q) (Lplan P A e) (rplan P e) m)
    (hbad : ¬initialBad (primeSet P∪Q) (Lplan P A e) (rplan P e) P R m) :
    d0 (m-k) = d0 k*(if k∈H then bExp k else 1) := by
  classical
  have hkm : k<m := by omega
  have hn : 0<m-k := by omega
  have hdis : Disjoint (primeSet P) Q := Finset.disjoint_left.mpr fun p hp hq =>
    (not_lt_of_ge (mem_primeSet.mp hp).1) (hQ p hq).2
  have hvSmall (p : ℕ) (hp : p∈primeSet P) : (m-k).factorization p = k.factorization p := by
    obtain ⟨hpP,hprime⟩ := mem_primeSet.mp hp
    have hE := he p (Finset.mem_union_left _ hp)
    rw [Lplan_small e hpP,rplan_small e hpP] at hE
    apply val_small_equal hprime hk hkm (Nat.modEq_zero_iff_dvd.mp hE)
    intro hd
    have hge := Nat.le_of_dvd hk hd
    have hlt : 2^A≤p^A := Nat.pow_le_pow_left hprime.two_le _
    omega
  have hvPriv (q : Q) : (m-k).factorization q.val =
      if k=(e.symm q).val then bExp (e.symm q).val else 0 := by
    have ⟨hq,hp⟩ := hQ q q.property
    have ⟨hh,hhr⟩ := hH (e.symm q).val (e.symm q).property
    have hE := he q.val (Finset.mem_union_right _ q.property)
    rw [Lplan_private e q hp,rplan_private e q hp] at hE
    exact val_private hq (by omega) (by omega) hkm (bExp_pos hh) hE
  have hext (p : ℕ) (hp : p∈(m-k).primeFactors) (hnot : p∉primeSet P∪Q) :
      (m-k).factorization p≤1 := by
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hpP : P<p := by
      by_contra! h
      exact hnot (Finset.mem_union_left _ (mem_primeSet.mpr ⟨h,hprime⟩))
    by_contra! hv
    exact hbad ⟨he,k,Finset.mem_range.mpr (by omega),hkm,p,hprime,hpP,hnot,
      (hprime.pow_dvd_iff_le_factorization hn.ne').mpr (by omega)⟩
  rw [d0_prod_cover _ _ hext,Finset.prod_union hdis]
  have hsmall : (∏ p∈primeSet P,f ((m-k).factorization p)) = d0 k := by
    rw [d0_prod_cover k (primeSet P) (fun p hp hnot => False.elim (hnot (mem_primeSet.mpr
      ⟨by have := Nat.le_of_dvd hk (Nat.dvd_of_mem_primeFactors hp); omega,Nat.prime_of_mem_primeFactors hp⟩)))]
    exact Finset.prod_congr rfl fun p hp=>by rw [hvSmall p hp]
  rw [hsmall]
  congr 1
  by_cases hkH : k∈H
  · let q : Q := e ⟨k,hkH⟩
    rw [if_pos hkH, Finset.prod_eq_single q.val]
    · have hq : (e.symm q).val=k := by simp [q]
      rw [hvPriv q,hq,if_pos rfl,f,max_eq_right (by have := bExp_pos hk; omega)]
    · intro p hp hnot
      let p' : Q := ⟨p,hp⟩
      have hne : k≠(e.symm p').val := by
        intro hh
        have hsub : (⟨k,hkH⟩ : H)=e.symm p' := Subtype.ext hh
        have heq : q=p' := by dsimp [q]; rw [hsub]; simp
        exact hnot (congrArg Subtype.val heq).symm
      change f ((m-k).factorization p'.val)=1
      rw [hvPriv p',if_neg hne]
      decide
    · exact fun h => (h q.property).elim
  · rw [if_neg hkH]
    apply Finset.prod_eq_one
    intro p hp
    let p' : Q := ⟨p,hp⟩
    have hne : k≠(e.symm p').val := fun h=>hkH (h.symm ▸ (e.symm p').property)
    change f ((m-k).factorization p'.val)=1
    rw [hvPriv p',if_neg hne]
    decide

noncomputable def desired (H : Finset ℕ) : Finset ℕ :=
  if 1∈H then H.erase 1 else insert 1 H

theorem plan_offsets {P A R m : ℕ} {H Q : Finset ℕ} (e : H≃Q)
    (hQ : ∀ q∈Q,q.Prime ∧ P<q) (hH : ∀ h∈H,0<h ∧ h≤R ∧ (h=1 ∨ h.Prime))
    (hR : 0<R) (hRP : R≤P) (hRA : R<2^A) (hm : R<m)
    (he : event (primeSet P∪Q) (Lplan P A e) (rplan P e) m)
    (hbad : ¬initialBad (primeSet P∪Q) (Lplan P A e) (rplan P e) P R m) :
    offsets m R = desired H := by
  classical
  ext k
  rw [mem_offsets,isMatch]
  have hh (h : ℕ) (hh : h∈H) : 0<h ∧ h≤R := ⟨(hH h hh).1,(hH h hh).2.1⟩
  by_cases hk : 0<k ∧ k≤R
  · have hkm : k<m := by omega
    rw [plan_value e hQ hh hRP hRA hm hk.1 hk.2 he hbad]
    have hkR : k<R+1 := by omega
    simp only [hkR,hk.1,hkm,true_and]
    by_cases hkH : k∈H
    · rw [if_pos hkH]
      have hdk : d0 k=1 := by rcases (hH k hkH).2.2 with rfl|hp; exact d0_one; exact d0_prime hp
      rw [hdk,one_mul]
      by_cases hk1 : k=1
      · subst k; simp [bExp,desired,hkH]
      · by_cases h1 : 1∈H <;> simp [bExp,hk1,desired,hkH,h1]
    · rw [if_neg hkH,mul_one]
      by_cases hk1 : k=1
      · subst k; simp [desired,hkH]
      · have hdk := d0_lt (by omega : 1<k)
        by_cases h1 : 1∈H <;> simp [desired,hkH,hk1,hdk.ne,h1]
  · have hnot : k∉H := fun h=>hk (hh k h)
    have hk1 : k≠1 := by rintro rfl; exact hk ⟨by omega,by omega⟩
    simp only [desired]
    have hno : ¬(k<R+1 ∧ 0<k ∧ k<m ∧ d0 (m-k)=k) := by intro h; exact hk ⟨h.2.1,by omega⟩
    rw [iff_false_intro hno]
    split <;> simp [hnot,hk1]

#print axioms plan_offsets
end ErdosShift
