import KeyFormula
import Mathlib.Data.Nat.Choose.Bounds
namespace OSP.Erdos660
open scoped BigOperators

noncomputable def equalOrderKey {ι : Type*} (R z : ι→ℝ) (p : ι×ι) : ℝ×ℝ :=
  (2-2*z p.1*z p.2,R p.1*R p.2)

noncomputable def equalOrderKeys {ι : Type*} [Fintype ι] (R z : ι→ℝ) : Finset (ℝ×ℝ) := by
  classical
  exact (Finset.univ:Finset (ι×ι)).image (equalOrderKey R z)

theorem equal_order_pair_list {ι : Type*} [Fintype ι] (m : ℕ) (hm : 3≤m)
    (R z θ : ι→ℝ) (hr : ∀ i,0<R i) (hs : ∀ i,(R i)^2+(z i)^2=1) (i j : ι) :
    ∃ L : DistanceList,
      (L.offset,L.amp)=equalOrderKey R z (i,j) ∧ m/2≤L.values.card ∧
        L.values⊆latitudeDistances (fun _=>m) R z θ := by
  classical
  by_cases h : i=j
  · subst j
    refine ⟨withinL _ _ _ hm (hr i),rfl,?_,?_⟩
    · exact (withinC_size _ _ _ (by omega) (hr i)).ge
    · apply withinC_actual_subset _ _ _ (θ i) hm (hs i)
      intro p hp q hq hpq
      have H := pair_dist_member m R z θ (i:=i) (j:=i) hp hq (.inr hpq)
      simpa [ringDist,angle] using H
  · refine ⟨crossL m (R i) (R j) (z i) (z j) (θ i) (θ j) (by omega) (hr i) (hr j),rfl,?_,?_⟩
    · have H := actual_cross_count m (2-2*z i*z j) (R i*R j) (θ i-θ j) (mul_pos (hr i) (hr j)).ne'
      change m/2≤((powerOrbit (ringRoot m) m).image (phaseTrace (2-2*z i*z j) (R i*R j) (cis (θ i-θ j)))).card
      omega
    · intro w hw
      obtain ⟨x,hx,hxw⟩ := Finset.mem_image.mp hw
      obtain ⟨p,hp,hpx⟩ := Finset.mem_image.mp hx
      rw [←hxw,←hpx,pair_trace_at m R z θ (hs i) (hs j)]
      exact pair_dist_member m R z θ (Finset.mem_range.mp hp) (by omega) (.inl h)

theorem equal_order_subset_bound {ι : Type*} [Fintype ι] (BS : BeukersSmythDiamond)
    (m : ℕ) (hm : 3≤m) (R z θ : ι→ℝ) (hr : ∀ i,0<R i)
    (hs : ∀ i,(R i)^2+(z i)^2=1) {k : ℕ} (hk : k≤(equalOrderKeys R z).card) :
    k*(m/2)≤(latitudeDistances (fun _=>m) R z θ).card+44*k.choose 2 := by
  classical
  obtain ⟨P,hP,eh⟩ := Finset.exists_subset_card_eq hk
  let T := latitudeDistances (fun _=>m) R z θ
  have Ex (p : ℝ×ℝ) : p∈P → ∃ L : DistanceList,
      (L.offset,L.amp)=p ∧ m/2≤L.values.card ∧ L.values⊆T := by
    intro hp
    obtain ⟨ij,_,rfl⟩ := Finset.mem_image.mp (hP hp)
    exact equal_order_pair_list m hm R z θ hr hs ij.1 ij.2
  let L (p : ℝ×ℝ) : Finset ℂ := if h : p∈P then (Classical.choose (Ex p h)).values else ∅
  have ov : ∀ i∈P,∀ j∈P,i≠j→((L i)∩(L j)).card≤44 := by
    intro i hi j hj hn
    dsimp only [L]
    rw [dif_pos hi,dif_pos hj]
    exact list_overlap BS _ _ (by rwa [(Classical.choose_spec (Ex i hi)).1,
      (Classical.choose_spec (Ex j hj)).1])
  have H := union_lower P L 44 ov
  have A : (P.biUnion L).card≤T.card := by
    apply Finset.card_le_card
    intro w hw
    obtain ⟨p,hp,hw⟩ := Finset.mem_biUnion.mp hw
    have HH := (Classical.choose_spec (Ex p hp)).2.2
    change w∈(if h : p∈P then (Classical.choose (Ex p h)).values else ∅) at hw
    rw [dif_pos hp] at hw
    exact HH hw
  have B : k*(m/2)≤∑ i∈P, (L i).card := by
    rw [←eh]
    have HH : ∑ i∈P,m/2 ≤ ∑ i∈P,(L i).card := Finset.sum_le_sum (fun i hi => by
      dsimp only [L]
      rw [dif_pos hi]
      exact (Classical.choose_spec (Ex i hi)).2.1)
    simpa only [Finset.sum_const,smul_eq_mul] using HH
  rw [eh] at H
  exact B.trans (H.trans (Nat.add_le_add_right A _))

#print axioms equal_order_subset_bound
end OSP.Erdos660

namespace OSP.Erdos660
open scoped BigOperators

noncomputable def squaredLevels {ι : Type*} [Fintype ι] (z : ι→ℝ) : Finset ℝ := by
  classical
  exact (Finset.univ : Finset ι).image (fun i=> (z i)^2)

theorem card_height_sq {ι : Type*} [Fintype ι] (z : ι→ℝ)
    (hz : Function.Injective z) : Fintype.card ι ≤ 2*(squaredLevels z).card := by
  classical
  let S := squaredLevels z
  have H : ∀ u∈S, ((Finset.univ:Finset ι).filter (fun i=>(z i)^2=u)).card≤2 := by
    intro u hu
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
    let T := (Finset.univ:Finset ι).filter (fun j=>(z j)^2=(z i)^2)
    have sub : T.image z ⊆ {z i,-z i} := by
      intro w hw
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hw
      have E := (Finset.mem_filter.mp hj).2
      have F : (z j-z i)*(z j+z i)=0 := by linear_combination E
      rcases mul_eq_zero.mp F with h|h
      · simp [sub_eq_zero.mp h]
      · simp [show z j= -z i by linarith]
    have H := Finset.card_le_card sub
    rw [Finset.card_image_of_injective _ hz] at H
    exact H.trans ((Finset.card_insert_le _ _).trans (by simp))
  have e := Finset.card_eq_sum_card_image (fun i : ι => (z i)^2) (Finset.univ : Finset ι)
  change (Finset.univ:Finset ι).card=∑ u∈S,((Finset.univ:Finset ι).filter _).card at e
  rw [←Finset.card_univ (α:=ι),e]
  have hh : ∑ u∈S,((Finset.univ:Finset ι).filter (fun i=>(z i)^2=u)).card≤∑ u∈S,2 :=
    Finset.sum_le_sum H
  simpa [Nat.mul_comm,S] using hh

theorem lower_key_count {ι : Type*} [Fintype ι] (R z : ι→ℝ)
    (hs : ∀ i,(R i)^2+(z i)^2=1) :
    (squaredLevels z).card.choose 2≤(equalOrderKeys R z).card := by
  classical
  let S := squaredLevels z
  let P := (S.product S).filter (fun p=>p.1<p.2)
  have ex (a : ℝ) : a∈S→∃ i,(z i)^2=a := by
    intro ha
    obtain ⟨i,_,hh⟩ := Finset.mem_image.mp ha
    exact ⟨i,hh⟩
  let f (a : ℝ×ℝ) := if h : a ∈ S.product S then
    equalOrderKey R z
       (Classical.choose (ex a.1 (Finset.mem_product.mp h).1),
         Classical.choose (ex a.2 (Finset.mem_product.mp h).2)) else (0,0)
  have Inj : Set.InjOn f P := by
    intro a ha b hb E
    obtain ⟨hA,hAl⟩ := Finset.mem_filter.mp ha
    obtain ⟨hB,hBl⟩ := Finset.mem_filter.mp hb
    dsimp only [f] at E
    rw [dif_pos hA,dif_pos hB] at E
    let i := Classical.choose (ex a.1 (Finset.mem_product.mp hA).1)
    let j := Classical.choose (ex a.2 (Finset.mem_product.mp hA).2)
    let x := Classical.choose (ex b.1 (Finset.mem_product.mp hB).1)
    let y := Classical.choose (ex b.2 (Finset.mem_product.mp hB).2)
    have I : (z i)^2=a.1 := Classical.choose_spec (ex _ (Finset.mem_product.mp hA).1)
    have J : (z j)^2=a.2 := Classical.choose_spec (ex _ (Finset.mem_product.mp hA).2)
    have X : (z x)^2=b.1 := Classical.choose_spec (ex _ (Finset.mem_product.mp hB).1)
    have Y : (z y)^2=b.2 := Classical.choose_spec (ex _ (Finset.mem_product.mp hB).2)
    have E1 := congrArg Prod.fst E
    have E2 := congrArg Prod.snd E
    change 2-2*z i*z j=2-2*z x*z y at E1
    change R i*R j=R x*R y at E2
    have prod : z i*z j=z x*z y := by linarith only [E1]
    have Hprod : a.1*a.2=b.1*b.2 := by rw [←I,←J,←X,←Y,←mul_pow,←mul_pow,prod]
    have Rad (p q : ι) : (R p*R q)^2=1-((z p)^2+(z q)^2)+(z p)^2*(z q)^2 := by
      have e₁ : (R p)^2=1-(z p)^2 := by linarith only [hs p]
      have e₂ : (R q)^2=1-(z q)^2 := by linarith only [hs q]
      rw [mul_pow,e₁,e₂]
      ring
    have Hsum : a.1+a.2=b.1+b.2 := by
      have H := congrArg (fun t:ℝ => t^2) E2
      rw [Rad,Rad,I,J,X,Y] at H
      linarith only [H,Hprod]
    have hh : (a.1-b.1)*(a.1-b.2)=0 := by linear_combination a.1*Hsum-Hprod
    rcases mul_eq_zero.mp hh with E|E
    · exact Prod.ext (sub_eq_zero.mp E) (by linarith)
    · have H : a.1=b.2 := sub_eq_zero.mp E
      change a.1<a.2 at hAl
      change b.1<b.2 at hBl
      exfalso
      linarith only [H,Hsum,hAl,hBl]
  have sub : P.image f ⊆ equalOrderKeys R z := by
    intro v hv
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hv
    have H := (Finset.mem_filter.mp hp).1
    dsimp only [f]
    rw [dif_pos H]
    exact Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩
  have H := Finset.card_le_card sub
  rw [Finset.card_image_of_injOn Inj] at H
  have HP : P.card=S.card.choose 2 := Finset.card_product_filter_lt
  rwa [HP] at H

#print axioms card_height_sq
#print axioms lower_key_count
end OSP.Erdos660

namespace OSP.Erdos660

theorem optimized_equal_order_bound {ι : Type*} [Fintype ι] (BS : BeukersSmythDiamond)
    (m : ℕ) (hm : 3≤m) (R z θ : ι→ℝ) (hr : ∀ i,0<R i)
    (hs : ∀ i,(R i)^2+(z i)^2=1) {k : ℕ} (hk : k≤(equalOrderKeys R z).card)
    (hk' : k≤m/176) :
    k*(m/4)≤(latitudeDistances (fun _=>m) R z θ).card := by
  have H := equal_order_subset_bound BS m hm R z θ hr hs hk
  have h1 : 44*k ≤ m/4 := by omega
  have h2 : 44*k.choose 2≤ k*(m/4) := by
    calc
      44*k.choose 2≤44*k^2 := Nat.mul_le_mul_left _ (Nat.choose_le_pow _ _)
      _ = k*(44*k) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h1
  have h3 : 2*(m/4)≤m/2 := by omega
  have h4 := Nat.mul_le_mul_left k h3
  rw [Nat.mul_left_comm] at h4
  omega

/-- Explicit finite divergence consequence: for any target multiple W, the
    distance count is ≥ W·r·m as soon as r≥64(W+1), m≥1408Wr and m≥8. -/
theorem equal_order_many_distances {ι : Type*} [Fintype ι] (BS : BeukersSmythDiamond)
    (m : ℕ) (hm : 8≤m) (R z θ : ι→ℝ) (hr : ∀ i,0<R i)
    (hs : ∀ i,(R i)^2+(z i)^2=1) (hz : Function.Injective z) (W : ℕ)
    (hrich : 64*(W+1)≤Fintype.card ι) (hlarge : 1408*W*Fintype.card ι≤m) :
    W*Fintype.card ι*m≤(latitudeDistances (fun _=>m) R z θ).card := by
  let r := Fintype.card ι
  let s := (squaredLevels z).card
  let k := 8*W*r
  have Hrs : r≤2*s := card_height_sq z hz
  have hW : 32*W≤s-1 := by change 64*(W+1)≤r at hrich; omega
  have hss : 32*W*s≤s*(s-1) := by
    rw [Nat.mul_comm (32*W) s]
    exact Nat.mul_le_mul_left _ hW
  have hsw : 16*W*s≤s.choose 2 := by
    rw [Nat.choose_two_right]
    have hh : 2*(16*W*s)≤s*(s-1) := by
      calc
        2*(16*W*s) = 32*W*s := by ring
        _ ≤ _ := hss
    omega
  have hk : k≤ s.choose 2 := by
    calc
      _ ≤ 8*W*(2*s) := Nat.mul_le_mul_left _ Hrs
      _ = 16*W*s := by ring
      _ ≤ _ := hsw
  have hk' : 176*k≤m := by
    calc
      _ = 1408*W*r := by unfold k; ring
      _ ≤ _ := hlarge
  have H := optimized_equal_order_bound BS m (by omega) R z θ hr hs
    (hk.trans (lower_key_count R z hs)) (show k≤m/176 by omega)
  have Hm : m≤8*(m/4) := by omega
  exact (Nat.mul_le_mul_left (W*r) Hm).trans (by
    have ee : W*r*(8*(m/4))=k*(m/4) := by unfold k; ring
    rwa [ee])

#print axioms optimized_equal_order_bound
#print axioms equal_order_many_distances
end OSP.Erdos660
