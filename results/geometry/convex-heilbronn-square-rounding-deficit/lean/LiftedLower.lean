import LiftedDiamond

namespace OSP.HeilbronnRounding
open scoped BigOperators

theorem exists_crossing_gap (t : ℕ→ℝ) {c : ℝ} (h₀ : t 0<c) :
    ∀ n, c≤t n → ∃ i<n,t i<c ∧ c≤t (i+1) := by
  intro n
  induction n with
  | zero => intro h; exact (not_lt_of_ge h h₀).elim
  | succ n IH =>
    intro hn
    by_cases H : t n<c
    · exact ⟨n,Nat.lt_succ_self _,H,hn⟩
    · obtain ⟨i,hi,ha,hb⟩ := IH (le_of_not_gt H)
      exact ⟨i,hi.trans (Nat.lt_succ_self n),ha,hb⟩

theorem finite_subarc_sum (t : ℕ→ℝ) {n j k : ℕ} (hjk : j≤k) (hk : k≤n) :
    let s := Finset.univ.filter (fun i : Fin n => (j ≤ i.val) ∧ (i.val < k))
    ∑ i∈s,(t (i.val+1)-t i.val)=t k-t j := by
  classical
  dsimp
  rw [Finset.sum_filter,Fin.sum_univ_eq_sum_range (fun i =>
    if (j ≤ i) ∧ (i < k) then t (i+1)-t i else 0),←Finset.sum_filter]
  have E : (Finset.range n).filter (fun i=>(j ≤ i) ∧ (i < k))=Finset.Ico j k := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_Ico]
    omega
  rw [E,Finset.sum_Ico_eq_sub _ hjk,Finset.sum_range_sub,Finset.sum_range_sub]
  ring

theorem phase_arc_exists {n : ℕ} [NeZero n] (t : ℕ→ℝ)
    (ht0 : 0≤t 0) (htn : t n=t 0+4) (hmono : MonotoneOn t (Set.Icc 0 n))
    (hshort : ∀ i<n,t (i+1)<t i+2)
    {δ : ℝ} (hδ : 0≤δ) (hδ4 : δ<1/4)
    (hver : ∀ i<n, t (i+1)-t i-cross (phase (t i)) (phase (t (i+1)))≤2*δ) :
    ∃ s : Finset (Fin n), |(∑ i∈s,(t (i.val+1)-t i.val))-1|≤2*Real.sqrt δ := by
  classical
  have hn : 0<n := Nat.pos_of_ne_zero (NeZero.ne n)
  have from0 (i : ℕ) (hi : i≤n) : t 0≤t i :=
    hmono ⟨le_rfl,hn.le⟩ ⟨Nat.zero_le _,hi⟩ (Nat.zero_le i)
  have short (c : ℕ) (hstart : t 0<(c:ℝ)) (hend : (c:ℝ)≤t n) :
      ∃ j≤n, |t j-(c:ℝ)|≤Real.sqrt δ := by
    obtain ⟨i,hi,h1,h2⟩ := exists_crossing_gap t hstart n hend
    have H := near_crossed_corner c (ht0.trans (from0 i hi.le)) h1 h2 (hshort i hi) hδ (hver i hi)
    rcases H with H|H
    · refine ⟨i,hi.le,?_⟩
      rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h1.le)]
      exact H
    · refine ⟨i+1,by omega,?_⟩
      rw [abs_of_nonneg (sub_nonneg.mpr h2)]
      exact H
  let c := ⌊t 0⌋₊+1
  have C : t 0<(c:ℝ) := by dsimp [c]; push_cast; exact Nat.lt_floor_add_one _
  have Caux : (c:ℝ)≤t 0+1 := by dsimp [c]; push_cast; linarith only [Nat.floor_le ht0]
  obtain ⟨j,hj,hj'⟩ := short c C (by linarith only [Caux,htn])
  obtain ⟨k,hk,hk'⟩ := short (c+1) (by push_cast; linarith only [C])
    (by push_cast; linarith only [Caux,htn])
  have hs : Real.sqrt δ<1/2 := by
    nlinarith only [Real.sq_sqrt hδ,hδ4,Real.sqrt_nonneg δ,
      sq_nonneg (Real.sqrt δ-1/2)]
  have htjk : t j<t k := by
    have A := (abs_le.mp hj').2
    have B := (abs_le.mp hk').1
    push_cast at B
    linarith only [A,B,hs]
  have hjk : j≤k := by
    by_contra! J
    exact (not_lt_of_ge (hmono ⟨Nat.zero_le _,hk⟩ ⟨Nat.zero_le _,hj⟩ J.le)) htjk
  let s := Finset.univ.filter (fun i : Fin n=>(j ≤ i.val) ∧ (i.val < k))
  refine ⟨s,?_⟩
  have H := finite_subarc_sum t hjk hk
  change (∑ i∈s, (t (i.val+1)-t i.val))=t k-t j at H
  rw [H,abs_le]
  have A := abs_le.mp hj'
  have B := abs_le.mp hk'
  push_cast at B
  constructor <;> linarith only [A.1,A.2,B.1,B.2]

theorem gap_from_lifted_ears {n : ℕ} [NeZero n] (t l : ℕ→ℝ) (hnd : ¬4∣n)
    (h₀ : 0≤t 0) (hwrap : t n=t 0+4) (hmono : MonotoneOn t (Set.Icc 0 n))
    (hshort : ∀ i<n,t (i+1)<t i+2)
    (hl : ∀ i<n,0≤l i) (hL : (∑ i∈Finset.range n,l i)≤4)
    (hq : ∀ i<n,0≤cross (phase (t i)) (phase (t (i+1))))
    {m : ℝ} (hm : 0≤m)
    (hears : ∀ i : Fin n, 2*m≤l i.val*l (i+1).val*cross (phase (t i.val)) (phase (t (i.val+1)))) :
    1/(1225*(n:ℝ)^2)≤1-(n:ℝ)^3*m/32 := by
  classical
  have hn : 0<n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  let w : Fin n→ℝ := fun i=>t (i.val+1)-t i.val
  let q : Fin n→ℝ := fun i=>cross (phase (t i.val)) (phase (t (i.val+1)))
  let z : Fin n→ℝ := fun i=>(n:ℝ)/4*q i
  let L : Fin n→ℝ := fun i=>(n:ℝ)/4*l i.val
  let b : ℝ := (n:ℝ)^3*m/32
  let e : ℝ := 1-b
  let δ : ℝ := (4-∑ i,q i)/2
  have hwq (i : Fin n) : q i≤w i := by
    have A : t 0≤t i.val := hmono ⟨le_rfl,hn.le⟩ ⟨Nat.zero_le _,i.isLt.le⟩ (Nat.zero_le _)
    have B : t i.val≤t (i.val+1) := hmono ⟨Nat.zero_le _,i.isLt.le⟩
      ⟨Nat.zero_le _,i.isLt⟩ (Nat.le_succ _)
    exact phase_defect_nonneg (h₀.trans A) B (hshort _ i.isLt)
  have wsum : ∑ i,w i=4 := by
    dsimp [w]
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ=>t (i+1)-t i),Finset.sum_range_sub,hwrap]
    ring
  have hQ : ∑ i,q i≤4 := (Finset.sum_le_sum (fun i _=>hwq i)).trans_eq wsum
  have hδ : 0≤δ := by dsimp [δ]; linarith only [hQ]
  have hb : 0≤b := by dsimp [b]; positivity
  have hLL : ∑ i,L i≤(Fintype.card (Fin n):ℝ) := by
    dsimp [L]
    rw [←Finset.mul_sum,Fin.sum_univ_eq_sum_range l,Fintype.card_fin]
    nlinarith only [mul_le_mul_of_nonneg_left hL (show 0≤(n:ℝ)/4 by positivity)]
  let next : Equiv.Perm (Fin n) := Equiv.addRight 1
  have J (i : Fin n) : b≤L i*L (next i)*z i := by
    have H := mul_le_mul_of_nonneg_left (hears i) (show 0≤((n:ℝ)/4)^3 by positivity)
    change b≤L i*L (i+1)*z i
    have E : L i*L (i+1)*z i = ((n:ℝ)/4)^3*(l i.val*l (i+1).val*q i) := by dsimp [L,z]; ring
    rw [E,show b=((n:ℝ)/4)^3*(2*m) by dsimp [b]; ring]
    exact H
  have hp := ear_product next L z (fun i=>mul_nonneg (by positivity) (hl _ i.isLt))
    (fun i=>mul_nonneg (by positivity) (hq _ i.isLt)) hLL hb J
  rw [Fintype.card_fin] at hp
  have key : b≤(∑ i,q i)/4 := by
    have M := Real.rpow_le_rpow (pow_nonneg hb _) hp (by positivity : 0≤1/(n:ℝ))
    rw [← Real.rpow_natCast_mul hb,show (n:ℝ)*(1/(n:ℝ))=1 by field_simp,Real.rpow_one] at M
    have G := geometric_cap (Finset.univ : Finset (Fin n)) z Finset.univ_nonempty
      (fun i _=>mul_nonneg (by positivity) (hq _ i.isLt))
    rw [Finset.card_univ,Fintype.card_fin] at G
    have E : (∑ i,z i)/(n:ℝ)=(∑ i,q i)/4 := by dsimp [z]; rw [← Finset.mul_sum]; field_simp
    exact (M.trans G).trans_eq E
  have he : 0≤e := by dsimp [e]; linarith only [key,hQ]
  have he1 : e≤1 := by dsimp [e]; linarith only [hb]
  have hde : δ≤2*e := by dsimp [δ,e]; linarith only [key]
  change 1/(1225*(n:ℝ)^2)≤e
  by_cases hes : e<1/8
  · have hδ4 : δ<1/4 := by linarith only [hde,hes]
    have hstep (i : ℕ) (hi : i<n) :
        t (i+1)-t i-cross (phase (t i)) (phase (t (i+1)))≤2*δ := by
      have H : ∑ j, (w j-q j)=2*δ := by rw [Finset.sum_sub_distrib,wsum]; dsimp [δ]; ring
      let j : Fin n := ⟨i,hi⟩
      have J := Finset.single_le_sum (f:=fun k => w k-q k)
        (fun k (_ : k∈(Finset.univ : Finset (Fin n))) => sub_nonneg.mpr (hwq k))
        (Finset.mem_univ j)
      rw [H] at J
      exact J
    obtain ⟨s,hs⟩ := phase_arc_exists t h₀ hwrap hmono hshort hδ hδ4 hstep
    have P := direction_l1 q (fun i=>hq _ i.isLt) hQ he he1
      (by simpa only [Fintype.card_fin,e,sub_sub_cancel] using hp)
    simpa only [Fintype.card_fin] using rounded_from_arc q w s he he1
      (by simpa using hnd) wsum hwq hde hs P
  · have hn1 : 1≤(n:ℝ) := by exact_mod_cast hn
    have H : 1/(1225*(n:ℝ)^2)≤1/8 := (div_le_iff₀ (by positivity)).2
      (by nlinarith only [mul_nonneg (sub_nonneg.mpr hn1) (show 0≤(n:ℝ)+1 by positivity)])
    exact H.trans (le_of_not_gt hes)

#print axioms gap_from_lifted_ears
end OSP.HeilbronnRounding
