import OneLarge
import EulerTail

open scoped BigOperators
namespace BalancedPrimeMass

def Avoid (s : Finset ℕ) (n : ℕ) : Prop := ∀ p∈s, ¬p ∣ n

theorem avoid_mul_large {s : Finset ℕ} {z p m : ℕ}
    (hs : ∀ q∈s, Nat.Prime q ∧ q ≤ z) (hp : Nat.Prime p) (hzp : z<p) :
    Avoid s (p*m) ↔ Avoid s m := by
  constructor
  · intro h q hq hm
    exact h q hq (dvd_mul_of_dvd_right hm p)
  · intro h q hq hdiv
    rcases (hs q hq).1.dvd_mul.mp hdiv with hd | hd
    · have he := (Nat.dvd_prime hp).mp hd |>.resolve_left (hs q hq).1.ne_one
      have := (hs q hq).2
      omega
    · exact h q hq hd

open scoped Classical in
theorem count_avoidance_large (s : Finset ℕ) {x z : ℕ}
    (hxs : x ≤ z*z) (hs : ∀ q∈s, Nat.Prime q ∧ q ≤ z) :
    ((Finset.Icc 1 x).filter (fun n => Avoid s n ∧ ∃ p, Nat.Prime p ∧ z < p ∧ p ∣ n)).card =
      ∑ p∈(Finset.Icc 1 x).filter (fun p => Nat.Prime p ∧ z < p),
        ((Finset.Icc 1 (x/p)).filter (Avoid s)).card := by
  classical
  let P := (Finset.Icc 1 x).filter (fun p => Nat.Prime p ∧ z < p)
  let M := fun p : ℕ => (Finset.Icc 1 (x/p)).filter (Avoid s)
  change _ = ∑ p∈P,(M p).card
  rw [← Finset.card_sigma]
  symm
  apply Finset.card_bij (fun a _ => a.1*a.2)
  · intro a ha
    obtain ⟨hP,hM⟩ := Finset.mem_sigma.mp ha
    obtain ⟨_,hp,hzp⟩ := Finset.mem_filter.mp hP
    obtain ⟨hm,havoid⟩ := Finset.mem_filter.mp hM
    obtain ⟨hmpos,hmx⟩ := Finset.mem_Icc.mp hm
    have hprod : a.1*a.2 ≤ x := by
      rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le hp.pos).mp hmx
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hp.pos hmpos,hprod⟩,
      (avoid_mul_large hs hp hzp).mpr havoid,a.1,hp,hzp,⟨a.2,rfl⟩⟩
  · intro a ha b hb hab
    obtain ⟨haP,haM⟩ := Finset.mem_sigma.mp ha
    obtain ⟨hbP,hbM⟩ := Finset.mem_sigma.mp hb
    obtain ⟨_,hpa,hza⟩ := Finset.mem_filter.mp haP
    obtain ⟨_,hpb,hzb⟩ := Finset.mem_filter.mp hbP
    obtain ⟨haPos,haLim⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp haM).1
    have hn : a.1*a.2 ≤ x := by
      rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le hpa.pos).mp haLim
    have hab1 := large_prime_unique hxs hn (Nat.mul_pos hpa.pos haPos) hpa hpb hza hzb ⟨_,rfl⟩
      (hab.symm ▸ (show b.1 ∣ b.1*b.2 from ⟨_,rfl⟩))
    cases a with | mk ap am =>
      cases b with | mk bp bm =>
        dsimp at hab1 hab hpa
        subst bp
        have hEq := Nat.eq_of_mul_eq_mul_left hpa.pos hab
        subst bm
        rfl
  · intro n hn
    obtain ⟨hnI,hnA,p,hp,hzp,hpd⟩ := Finset.mem_filter.mp hn
    obtain ⟨hnpos,hnx⟩ := Finset.mem_Icc.mp hnI
    have he := Nat.mul_div_cancel' hpd
    have hqpos : 1 ≤ n/p := by
      by_contra! h
      have h0 : n/p = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)
      rw [h0,Nat.mul_zero] at he
      omega
    have hm : Avoid s (n/p) := by
      apply (avoid_mul_large hs hp hzp).mp
      rw [he]
      exact hnA
    refine ⟨⟨p,n/p⟩,Finset.mem_sigma.mpr ⟨?_,?_⟩,he⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.pos,(Nat.le_of_dvd hnpos hpd).trans hnx⟩,hp,hzp⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hqpos,Nat.div_le_div_right hnx⟩,hm⟩

open scoped Classical in
theorem count_complement (s : Finset ℕ) {x z : ℕ}
    (hxs : x ≤ z*z) (hs : ∀ q∈s, Nat.Prime q ∧ q ≤ z) :
    ((Finset.Icc 1 x).filter (Supported (fun p => p ≤ z ∧ p ∉ s))).card +
      (∑ p∈(Finset.Icc 1 x).filter (fun p => Nat.Prime p ∧ z < p),
        ((Finset.Icc 1 (x/p)).filter (Avoid s)).card) =
    ((Finset.Icc 1 x).filter (Avoid s)).card := by
  classical
  rw [← count_avoidance_large s hxs hs]
  let a := (Finset.Icc 1 x).filter (Supported (fun p => p ≤ z ∧ p ∉ s))
  let b := (Finset.Icc 1 x).filter (fun n => Avoid s n ∧ ∃ p, Nat.Prime p ∧ z < p ∧ p ∣ n)
  change a.card + b.card = _
  have h : Disjoint a b := Finset.disjoint_left.mpr (by
    intro n hna hnb
    obtain ⟨_,_,p,hp,hzp,hpd⟩ := Finset.mem_filter.mp hnb
    have h := (Finset.mem_filter.mp hna).2 p hp hpd
    exact (not_lt_of_ge h.1) hzp)
  rw [← Finset.card_union_of_disjoint h]
  congr 1
  ext n
  simp only [a,b,Finset.mem_union,Finset.mem_filter]
  constructor
  · rintro (⟨hn,hna⟩ | ⟨hn,hnb,_⟩)
    · exact ⟨hn,fun p hp hd => (hna p (hs p hp).1 hd).2 hp⟩
    · exact ⟨hn,hnb⟩
  · rintro ⟨hn,hna⟩
    by_cases hQ : ∃ p, Nat.Prime p ∧ z < p ∧ p ∣ n
    · exact Or.inr ⟨hn,hna,hQ⟩
    · exact Or.inl ⟨hn,fun p hp hd =>
        ⟨Nat.le_of_not_gt (fun h => hQ ⟨p,hp,h,hd⟩),fun hm => hna p hm hd⟩⟩

#print axioms count_complement

theorem swap_large_prime_sum (F : ℕ→Prop) [DecidablePred F] (x z : ℕ) :
    (∑ p∈(Finset.Icc 1 x).filter (fun p => Nat.Prime p ∧ z < p),
      ((Finset.Icc 1 (x/p)).filter F).card) =
    (∑ m∈(Finset.Icc 1 (x/(z+1))).filter F,
      ((Finset.Icc 1 (x/m)).filter (fun p => Nat.Prime p ∧ z < p)).card) := by
  let P := (Finset.Icc 1 x).filter (fun p => Nat.Prime p ∧ z<p)
  let M := (Finset.Icc 1 (x/(z+1))).filter F
  change (∑ p∈P, ((Finset.Icc 1 (x/p)).filter F).card) =
    ∑ m∈M, ((Finset.Icc 1 (x/m)).filter (fun p => Nat.Prime p ∧ z<p)).card
  have hM (p : ℕ) (hp : p∈P) :
      (Finset.Icc 1 (x/p)).filter F = M.filter (fun m => p*m ≤ x) := by
    have h := (Finset.mem_filter.mp hp).2
    ext m
    simp only [Finset.mem_filter, M,Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hm,hmx⟩,hf⟩
      have he : p*m≤x := by rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le h.1.pos).mp hmx
      refine ⟨⟨⟨hm, (Nat.le_div_iff_mul_le (by omega)).mpr ?_⟩,hf⟩,he⟩
      rw [Nat.mul_comm]
      exact (Nat.mul_le_mul_right m h.2).trans he
    · rintro ⟨⟨⟨hm,_⟩,hf⟩,he⟩
      rw [Nat.mul_comm] at he
      exact ⟨⟨hm,(Nat.le_div_iff_mul_le h.1.pos).mpr he⟩,hf⟩
  have hP (m : ℕ) (hm : m∈M) :
      (Finset.Icc 1 (x/m)).filter (fun p => Nat.Prime p ∧ z<p) =
        P.filter (fun p => p*m≤x) := by
    have h := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
    ext p
    simp only [Finset.mem_filter,P,Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hp,hpx⟩,hf⟩
      have he := (Nat.le_div_iff_mul_le h).mp hpx
      have hh : p*1≤p*m := Nat.mul_le_mul_left p h
      simp only [Nat.mul_one] at hh
      exact ⟨⟨⟨hp,hh.trans he⟩,hf⟩,he⟩
    · rintro ⟨⟨⟨hp,_⟩,hf⟩,he⟩
      exact ⟨⟨hp,(Nat.le_div_iff_mul_le h).mpr he⟩,hf⟩
  rw [Finset.sum_congr rfl (fun p hp => congrArg Finset.card (hM p hp))]
  rw [Finset.sum_congr rfl (fun m hm => congrArg Finset.card (hP m hm))]
  have hbool (s : Finset ℕ) (p : ℕ → Prop) [DecidablePred p] :
      (s.filter p).card = ∑ i∈s, (if p i then (1 : ℕ) else 0) := by simp
  simp_rw [hbool]
  exact Finset.sum_comm

#print axioms swap_large_prime_sum
end BalancedPrimeMass
