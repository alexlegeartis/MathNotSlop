import Pattern
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.EquivFin
open Finset
open scoped BigOperators
namespace Erdos945

theorem primeMultiset_prod_inj (P : Finset (Multiset ℕ))
    (hP : ∀ l ∈ P, ∀ q ∈ l, q.Prime) :
    Set.InjOn Multiset.prod (P : Set (Multiset ℕ)) := by
  intro l hl m hm h
  have u := Nat.primeFactorsList_unique (Multiset.prod_toList l)
    (fun p hp => hP l hl _ (Multiset.mem_toList.1 hp))
  have v := Nat.primeFactorsList_unique (Multiset.prod_toList m)
    (fun p hp => hP m hm _ (Multiset.mem_toList.1 hp))
  have eq := Multiset.coe_eq_coe.2 (u.trans (h ▸ v.symm))
  simpa only [Multiset.coe_toList] using eq

theorem list_prod_range (l : List ℕ) :
    (∏ j ∈ range l.length, l[j]?.getD 0) = l.prod := by
  rw [← Fin.prod_univ_eq_prod_range]
  rw [← Fin.prod_univ_getElem l]
  exact Fintype.prod_congr _ _ (fun j => by rw [(List.getElem?_eq_some_getElem_iff j.isLt).2 trivial]; rfl)

theorem list_sum_range (l : List ℕ) :
    (∑ j ∈ range l.length, l[j]?.getD 0) = l.sum := by
  rw [← Fin.sum_univ_eq_sum_range]
  rw [← Fin.sum_univ_getElem l]
  exact Fintype.sum_congr _ _ (fun j => by rw [(List.getElem?_eq_some_getElem_iff j.isLt).2 trivial]; rfl)

theorem list_length_le_sum (l : List ℕ) (h : ∀ x ∈ l, 1 ≤ x) : l.length ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h₁ := h a (List.mem_cons_self ..)
    have h₂ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.length_cons, List.sum_cons]
    omega

theorem small_prod_high_bound (k U : ℕ) (l : ℕ → List ℕ)
    (hk : 0 < k) (_hU : 0 < U)
    (hparts : ∀ i ∈ Icc 1 k, ∀ x ∈ l i, 2 ≤ x ∧ ¬2 ∣ x)
    (hlabel : Set.InjOn (fun i => oddPart i.divisors.card*(l i).prod) (Icc 1 k : Finset ℕ))
    (pool : Finset ℕ) (hpool : ∀ p ∈ pool, 16*k < p ∧ p.Prime ∧ p ≤ U)
    (S : ℕ) (hs : ∀ i ∈ Icc 1 k, (l i).sum = S)
    (avail : k*S ≤ pool.card) :
    let M₀ := ∏ p ∈ (range (16*k+1)).filter Nat.Prime, p^(Nat.log p k+1)
    let B := M₀*U^(k*S)
    ∃ n : ℕ, n+k ≤ B*(100*k^2*B)+k ∧
      Set.InjOn (fun i => (n+i).divisors.card) (Icc 1 k : Finset ℕ) := by
  classical
  let A : Finset (ℕ×ℕ) := (Icc 1 k).biUnion fun i => (range (l i).length).image (Prod.mk i)
  have memA (i j : ℕ) : (i,j) ∈ A ↔ i ∈ Icc 1 k ∧ j < (l i).length := by simp [A]
  have hsub : A ⊆ (Icc 1 k) ×ˢ (range S) := by
    rintro ⟨i,j⟩ h
    obtain ⟨hi,hj⟩ := (memA i j).1 h
    have hl := list_length_le_sum (l i) (fun x hx => by have := (hparts i hi x hx).1; omega)
    rw [hs i hi] at hl
    exact mem_product.2 ⟨hi,mem_range.2 (hj.trans_le hl)⟩
  have hcard : Fintype.card (↥A) ≤ pool.card := by
    have hc := card_le_card hsub
    rw [card_product, Nat.card_Icc] at hc
    simp only [Fintype.card_coe]
    have hre : k+1-1=k := by omega
    simpa only [hre,card_range] using hc.trans (by simpa only [hre,card_range] using avail)
  obtain ⟨em,hem⟩ := Function.Embedding.exists_of_card_le_finset hcard
  let f (z : ℕ×ℕ) : ℕ := if h : z ∈ A then em ⟨z,h⟩ else 0
  have f_pool (z : ℕ×ℕ) (hz : z ∈ A) : f z ∈ pool := by
    simp only [f,dif_pos hz]
    exact hem ⟨⟨z,hz⟩,rfl⟩
  have hf : Set.InjOn f (A : Set (ℕ×ℕ)) := by
    intro x hx y hy he
    have hx' : x∈A := hx
    have hy' : y∈A := hy
    simp only [f,dif_pos hx',dif_pos hy'] at he
    exact congrArg Subtype.val (em.injective he)
  let Q := A.image f
  let inv (p : ℕ) : ℕ×ℕ := if h : p ∈ Q then (mem_image.1 h).choose else (0,0)
  have inv_spec (p : ℕ) (hp : p∈Q) : inv p∈A ∧ f (inv p)=p := by
    simp only [inv,dif_pos hp]
    exact (mem_image.1 hp).choose_spec
  have inv_eq (z : ℕ×ℕ) (hz : z∈A) : inv (f z)=z := by
    have hq : f z∈Q := mem_image_of_mem _ hz
    exact hf (inv_spec _ hq).1 hz (inv_spec _ hq).2
  let j (p : ℕ) := (inv p).1
  let w (p : ℕ) := (l (inv p).1)[(inv p).2]?.getD 0
  have hcols (i : ℕ) (hi : i∈Icc 1 k) :
      Q.filter (fun p => j p=i) = (range (l i).length).image (fun u => f (i,u)) := by
    ext p
    constructor
    · intro hp
      obtain ⟨hq,he⟩ := mem_filter.1 hp
      have ha := (memA _ _).1 (inv_spec p hq).1
      refine mem_image.2 ⟨(inv p).2, ?_, ?_⟩
      · exact mem_range.2 (by simpa only [j] using he ▸ ha.2)
      · have hk' : (inv p).1=i := he
        rw [← hk', Prod.eta]
        exact (inv_spec p hq).2
    · intro hp
      obtain ⟨u,hu,rfl⟩ := mem_image.1 hp
      have ha := (memA i u).2 ⟨hi,mem_range.1 hu⟩
      exact mem_filter.2 ⟨mem_image_of_mem _ ha, by simp only [j,inv_eq _ ha]⟩
  have hprod (i : ℕ) (hi : i∈Icc 1 k) :
      (∏ p ∈ Q.filter (fun p => j p=i), w p) = (l i).prod := by
    rw [hcols i hi, prod_image]
    · rw [← list_prod_range]
      exact prod_congr rfl fun u hu => by
        simp only [w,inv_eq _ ((memA i u).2 ⟨hi,mem_range.1 hu⟩)]
    · intro x hx y hy he
      exact congrArg Prod.snd
        (hf ((memA i x).2 ⟨hi,mem_range.1 hx⟩) ((memA i y).2 ⟨hi,mem_range.1 hy⟩) he)
  have hP (p : ℕ) (hp : p∈Q) := hpool (f (inv p)) (f_pool _ (inv_spec p hp).1)
  have hP' (p : ℕ) (hp : p∈Q) : 16*k < p ∧ p.Prime ∧ p ≤ U := by
    simpa only [(inv_spec p hp).2] using hP p hp
  have hslot (p : ℕ) (hp : p∈Q) := (memA _ _).1 (inv_spec p hp).1
  have hw (p : ℕ) (hp : p∈Q) : 2 ≤ w p ∧ ¬2 ∣ w p := by
    have hh : (inv p).2 < (l (inv p).1).length := (hslot p hp).2
    change 2 ≤ ((l (inv p).1)[(inv p).2]?.getD 0) ∧ ¬2 ∣ ((l (inv p).1)[(inv p).2]?.getD 0)
    rw [(List.getElem?_eq_some_getElem_iff hh).2 trivial]
    simp only [Option.getD_some]
    exact hparts _ (hslot p hp).1 _ (List.getElem_mem hh)
  have hlinj : Set.InjOn (fun i => oddPart i.divisors.card *
        ∏ p ∈ Q.filter (fun p => j p=i), w p) (Icc 1 k : Finset ℕ) := by
    intro x hx y hy he
    exact hlabel hx hy (by simpa only [hprod x hx,hprod y hy] using he)
  obtain ⟨n,hn,hinj⟩ := block_from_odd_labels k hk Q j w
    (fun p hp => (hP' p hp).2.1) (fun p hp => (hP' p hp).1)
    (fun p hp => (hslot p hp).1) hw hlinj
  have hsum : ∑ p ∈ Q, w p = k*S := by
    rw [show Q = A.image f from rfl, sum_image hf]
    rw [show A = (Icc 1 k).biUnion (fun i => (range (l i).length).image (Prod.mk i)) from rfl]
    rw [sum_biUnion]
    · have h_each (i : ℕ) (hi : i ∈ Icc 1 k) :
          ∑ z ∈ (range (l i).length).image (Prod.mk i), w (f z) = S := by
        rw [sum_image (fun x _ y _ h => congrArg Prod.snd h), ← hs i hi, ← list_sum_range]
        exact sum_congr rfl (fun u hu => by
          simp only [w,inv_eq _ ((memA i u).2 ⟨hi,mem_range.1 hu⟩)])
      rw [sum_congr rfl h_each, sum_const, Nat.card_Icc, nsmul_eq_mul]
      simp
    · intro i _ j' _ hne
      refine disjoint_left.2 ?_
      intro z hz hz'
      obtain ⟨x, _, rfl⟩ := mem_image.1 hz
      obtain ⟨y, _, he⟩ := mem_image.1 hz'
      exact hne (congrArg Prod.fst he).symm
  have hmul : (∏ p ∈ Q, p^w p) ≤ U^(k*S) := by
    rw [← hsum, ← prod_pow_eq_pow_sum]
    exact prod_le_prod' (fun p hp => Nat.pow_le_pow_left (hP' p hp).2.2 _)
  let M₀ := ∏ p ∈ (range (16*k+1)).filter Nat.Prime, p^(Nat.log p k+1)
  have hm := Nat.mul_le_mul_left M₀ hmul
  exact ⟨n, hn.trans (Nat.add_le_add_right
    (Nat.mul_le_mul hm (Nat.mul_le_mul_left _ hm)) _), hinj⟩

#print axioms small_prod_high_bound
end Erdos945
