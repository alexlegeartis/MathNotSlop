import ActualLists
namespace OSP.Erdos660
open scoped BigOperators
noncomputable def angle (m : ℕ) (θ : ℝ) (i : ℕ) : ℝ :=
  θ+2*Real.pi*(i:ℝ)/m

noncomputable def ringDist (R S z w α β : ℝ) : ℂ :=
  (((R*Real.cos α-S*Real.cos β)^2+(R*Real.sin α-S*Real.sin β)^2+(z-w)^2:ℝ):ℂ)

structure DistanceList where
  offset : ℝ
  amp : ℝ
  amp_pos : 0<amp
  shift : ℝ
  order : ℕ
  order_pos : 0<order
  values : Finset ℂ
  in_orbit : letI := Classical.decEq ℂ
    values⊆(powerOrbit (ringRoot order) order).image (phaseTrace offset amp (cis shift))

noncomputable def withinL (m : ℕ) (R z : ℝ) (hm : 3≤m) (hR : 0<R) : DistanceList :=
  ⟨2-2*z*z,R*R,by positivity,0,m,by omega,withinC m R z,withinC_trace_subset _ _ _ hm⟩

noncomputable def crossL (N : ℕ) (R S z w θ η : ℝ) (hN : 0<N)
    (hR : 0<R) (hS : 0<S) : DistanceList := by
  classical
  exact ⟨2-2*z*w,R*S,by positivity,θ-η,N,hN,
    (powerOrbit (ringRoot N) N).image (phaseTrace (2-2*z*w) (R*S) (cis (θ-η))),(fun _ h => h)⟩

theorem withinL_bound (m : ℕ) (R z : ℝ) (hm : 3≤m) (hR : 0<R) :
    m≤1+2*(withinL m R z hm hR).values.card := by
  change m≤1+2*(withinC m R z).card
  rw [withinC_size _ _ _ (by omega) hR]
  omega

theorem crossL_actual (m n : ℕ) (R S z w θ η : ℝ) (hm : 0<m) (hn : 0<n)
    (hR : 0<R) (hS : 0<S) (hRz : R^2+z^2=1) (hSw : S^2+w^2=1)
    (D : Finset ℂ) (H : ∀ i<m,∀ j<n,
      ringDist R S z w (angle m θ i) (angle n η j) ∈D) :
    let d := m.gcd n
    let a := m/d
    let b := n/d
    let N := d*a*b
    ∃ hN : 0<N, (crossL N R S z w θ η hN hR hS).values ⊆ D ∧
      max m n ≤ 2*(crossL N R S z w θ η hN hR hS).values.card := by
  classical
  let d := m.gcd n
  let a := m/d
  let b := n/d
  obtain ⟨hd,ha,hb,hab,he,he'⟩ := gcd_orders m n hm hn
  change 0<d at hd
  change 0<a at ha
  change 0<b at hb
  change a.Coprime b at hab
  change d*a=m at he
  change d*b=n at he'
  have hN : 0<d*a*b := by positivity
  refine ⟨hN,?_,?_⟩
  · apply actual_cross_subset D a b d ha hb hd hab θ η R S z w hRz hSw
    intro i hi j hj
    have H' := H i (he ▸ hi) j (he' ▸ hj)
    have E₁ : θ+2*Real.pi*(b:ℝ)*i/↑(d*a*b)=angle m θ i := by
      unfold angle
      rw [←he]
      push_cast
      have hB : (b:ℝ)≠0 := by exact_mod_cast hb.ne'
      field_simp
    have E₂ : η+2*Real.pi*(a:ℝ)*j/↑(d*a*b)=angle n η j := by
      unfold angle
      rw [←he']
      push_cast
      have hA : (a:ℝ)≠0 := by exact_mod_cast ha.ne'
      field_simp
    change ringDist R S z w _ _ ∈ D
    rwa [E₁,E₂]
  · have hM : max m n≤d*a*b := by
      rw [max_le_iff,←he,←he']
      constructor
      · exact Nat.le_mul_of_pos_right _ hb
      · rw [Nat.mul_right_comm]
        exact Nat.le_mul_of_pos_right _ ha
    exact hM.trans (actual_cross_count _ _ _ _ (mul_ne_zero hR.ne' hS.ne'))

theorem list_overlap (BS : BeukersSmythDiamond) (L M : DistanceList)
    (hd : (L.offset,L.amp)≠(M.offset,M.amp)) :
    letI := Classical.decEq ℂ
    (L.values∩M.values).card≤44 := by
  classical
  refine (Finset.card_le_card (Finset.inter_subset_inter L.in_orbit M.in_orbit)).trans ?_
  exact overlap44 BS (cis_ne_zero _) (cis_ne_zero _) L.amp_pos M.amp_pos hd _ _
    (orbit_torsion L.order_pos) (orbit_torsion M.order_pos)
end OSP.Erdos660

namespace OSP.Erdos660
open scoped BigOperators
def outranks {ι : Type*} (m : ι → ℕ) (z : ι → ℝ) (i j : ι) : Prop :=
  m i < m j ∨ (m i = m j ∧ z i < z j)

theorem outranks_asymm {ι : Type*} {m : ι → ℕ} {z : ι → ℝ} {i j : ι}
    (h : outranks m z i j) : ¬ outranks m z j i := by
  intro h'
  rcases h with h|⟨he,h⟩ <;> rcases h' with h'|⟨he',h'⟩
  · omega
  · omega
  · omega
  · linarith

theorem outranks_total {ι : Type*} {m : ι → ℕ} {z : ι → ℝ} {i j : ι}
    (h : z i≠z j) : outranks m z i j ∨ outranks m z j i := by
  rcases lt_trichotomy (m i) (m j) with hm|hm|hm
  · exact Or.inl (Or.inl hm)
  · rcases lt_or_gt_of_ne h with hz|hz
    · exact Or.inl (Or.inr ⟨hm,hz⟩)
    · exact Or.inr (Or.inr ⟨hm.symm,hz⟩)
  · exact Or.inr (Or.inl hm)

theorem actual_latitude_bound {ι : Type*} [Fintype ι] (BS : BeukersSmythDiamond)
    (m : ι → ℕ) (R z θ : ι → ℝ)
    (hm : ∀ i, 3≤m i) (hR : ∀ i,0<R i) (hs : ∀ i,(R i)^2+(z i)^2=1)
    (hz : Function.Injective z) (D : Finset ℂ)
    (hD : ∀ i j (p q : ℕ), p<m i → q<m j → (i≠j ∨ p≠q) →
      ringDist (R i) (R j) (z i) (z j) (angle (m i) (θ i) p) (angle (m j) (θ j) q) ∈ D) :
    (∑ i, m i) ≤ 2*D.card+Fintype.card ι+88*(Fintype.card ι).choose 2 := by
  classical
  let G (i : ι) := ∃ j, R i=R j ∧ outranks m z i j
  have nZ {i j : ι} (h : i≠j) : z i≠z j := fun e => h (hz e)
  have ex (i : ι) : ∃ L : DistanceList,
      m i ≤ 1+2*L.values.card ∧ L.values⊆D ∧ L.amp=R i*R i ∧
        (if G i then 2-2*z i*z i < L.offset else L.offset=2-2*z i*z i) := by
    by_cases h : G i
    · obtain ⟨j,hij,hord⟩ := h
      have hn : i≠j := by rintro rfl; simpa [outranks] using hord
      obtain ⟨hN,hsub,hcard⟩ := crossL_actual (m i) (m j) (R i) (R j) (z i) (z j)
        (θ i) (θ j) (by have := hm i; omega) (by have := hm j; omega)
        (hR i) (hR j) (hs i) (hs j) D (fun p hp q hq => hD i j p q hp hq (.inl hn))
      refine ⟨_,?_,hsub,?_,?_⟩
      · have hb := le_max_left (m i) (m j)
        omega
      · change R i*R j=R i*R i
        rw [←hij]
      · rw [if_pos (show G i from ⟨j,hij,hord⟩)]
        change 2-2*z i*z i < 2-2*z i*z j
        have hh := (same_radius_mirror _ _ _ _ (nZ hn) hij (hs i) (hs j)).2
        nlinarith
    · refine ⟨withinL (m i) (R i) (z i) (hm i) (hR i),withinL_bound (m i) (R i) (z i) (hm i) (hR i),?_,rfl,?_⟩
      · apply withinC_actual_subset _ _ _ (θ i) (hm i) (hs i)
        intro p hp q hq hpq
        have hh := hD i i p q hp hq (.inr hpq)
        simpa only [ringDist,angle,sub_self,zero_pow (by decide : (2:ℕ)≠0),add_zero] using hh
      · rw [if_neg h]
        rfl
  choose L hcard hsub hamp hpos using ex
  have hdiff : ∀ i j, i≠j → ((L i).offset,(L i).amp)≠((L j).offset,(L j).amp) := by
    intro i j h e
    have Ea := congrArg Prod.snd e
    change (L i).amp=(L j).amp at Ea
    rw [hamp i,hamp j] at Ea
    have Hplus : 0<R i+R j := add_pos (hR i) (hR j)
    have E : R i=R j := by
      have hh : (R i-R j)*(R i+R j)=0 := by linear_combination Ea
      exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right (ne_of_gt Hplus))
    have same_sq : z i*z i=z j*z j := by
      have hh := (same_radius_mirror _ _ _ _ (nZ h) E (hs i) (hs j)).1
      rw [hh]
      ring
    have Eo := congrArg Prod.fst e
    change (L i).offset=(L j).offset at Eo
    have atMost {k : ι} (hki : k≠i) (Er : R i=R k) : k=j := by
      apply hz
      exact ((same_radius_mirror _ _ _ _ (nZ hki.symm) Er (hs i) (hs k)).1).trans
        ((same_radius_mirror _ _ _ _ (nZ h) E (hs i) (hs j)).1).symm
    have atMost' {k : ι} (hkj : k≠j) (Er : R j=R k) : k=i := by
      apply hz
      exact ((same_radius_mirror _ _ _ _ (nZ hkj.symm) Er (hs j) (hs k)).1).trans
        ((same_radius_mirror _ _ _ _ (nZ h.symm) E.symm (hs j) (hs i)).1).symm
    have noSelf {p q : ι} (h : outranks m z p q) : p≠q := by
      rintro rfl
      simpa [outranks] using h
    rcases outranks_total (m:=m) (nZ h) with hlt|hlt
    · have gi : G i := ⟨j,E,hlt⟩
      have gj : ¬G j := by
        rintro ⟨k,hr,ho⟩
        have he := atMost' (noSelf ho).symm hr
        subst k
        exact outranks_asymm hlt ho
      have pi := hpos i
      have pj := hpos j
      rw [if_pos gi] at pi
      rw [if_neg gj] at pj
      have eqb : 2-2*z i*z i=2-2*z j*z j := by linear_combination (-2)*same_sq
      exact (ne_of_lt pi) (eqb.trans (pj.symm.trans Eo.symm))
    · have gj : G j := ⟨i,E.symm,hlt⟩
      have gi : ¬G i := by
        rintro ⟨k,hr,ho⟩
        have he := atMost (noSelf ho).symm hr
        subst k
        exact outranks_asymm hlt ho
      have pi := hpos i
      have pj := hpos j
      rw [if_neg gi] at pi
      rw [if_pos gj] at pj
      have eqb : 2-2*z i*z i=2-2*z j*z j := by linear_combination (-2)*same_sq
      exact (ne_of_lt pj) (eqb.symm.trans (pi.symm.trans Eo))
  have H := latitude_distance_count (Finset.univ : Finset ι) (fun i => (L i).values) D (∑ i,m i)
    (by simpa only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one,
      Finset.mul_sum] using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hcard i))
    (fun i _ => hsub i) (fun i _ j _ hn => list_overlap BS _ _ (hdiff i j hn))
  simpa only [Finset.card_univ] using H

#print axioms crossL_actual
#print axioms actual_latitude_bound
end OSP.Erdos660

namespace OSP.Erdos660
open scoped BigOperators
noncomputable def latitudeDistances {ι : Type*} [Fintype ι]
    (m : ι → ℕ) (R z θ : ι → ℝ) : Finset ℂ := by
  classical
  exact (Finset.univ : Finset (ι×ι)).biUnion fun ij =>
    ((((Finset.range (m ij.1)).product (Finset.range (m ij.2))).filter
      (fun pq => ij.1≠ij.2 ∨ pq.1≠pq.2)).image fun pq =>
    ringDist (R ij.1) (R ij.2) (z ij.1) (z ij.2)
      (angle (m ij.1) (θ ij.1) pq.1) (angle (m ij.2) (θ ij.2) pq.2))

theorem erdos660_latitudes {ι : Type*} [Fintype ι] (BS : BeukersSmythDiamond)
    (m : ι → ℕ) (R z θ : ι → ℝ)
    (hm : ∀ i, 3≤m i) (hR : ∀ i,0<R i) (hs : ∀ i,(R i)^2+(z i)^2=1)
    (hz : Function.Injective z) :
    (∑ i, m i) ≤ 2*(latitudeDistances m R z θ).card+
      Fintype.card ι+88*(Fintype.card ι).choose 2 := by
  classical
  apply actual_latitude_bound BS _ _ _ _ hm hR hs hz
  intro i j p q hp hq hpq
  apply Finset.mem_biUnion.mpr
  refine ⟨(i,j),Finset.mem_univ _,Finset.mem_image.mpr ⟨(p,q),?_,rfl⟩⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr hp,Finset.mem_range.mpr hq⟩,hpq⟩

#print axioms erdos660_latitudes
end OSP.Erdos660
