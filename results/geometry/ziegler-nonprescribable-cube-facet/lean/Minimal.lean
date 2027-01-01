import CubeLattice
namespace CubeFacet
open Filter Topology
noncomputable section

def PolyOn {m : ℕ} (A : Fin m→V) (b : Fin m→ℝ) (s : Finset (Fin m)) : Set V :=
  {x | ∀ i∈s, Eval (A i) x≤b i}

lemma minimal_rows {m : ℕ} (A : Fin m→V) (b : Fin m→ℝ) :
    ∃ s : Finset (Fin m), PolyOn A b s=Poly A b ∧
      ∀ i∈s, ∃ y∈PolyOn A b (s.erase i), b i<Eval (A i) y := by
  classical
  let p : ℕ→Prop := fun n => ∃ s : Finset (Fin m), s.card=n ∧ PolyOn A b s=Poly A b
  have he : ∃ n,p n := ⟨m,Finset.univ,by simp,by ext x; simp [PolyOn,Poly]⟩
  obtain ⟨s,hc,hs⟩ := Nat.find_spec he
  refine ⟨s,hs,?_⟩
  intro i hi
  by_contra! h
  have H : PolyOn A b (s.erase i)=Poly A b := by
    rw [← hs]
    ext x; constructor
    · intro hx j hj
      by_cases hj' : j=i
      · subst j; exact h x hx
      · exact hx j (Finset.mem_erase.mpr ⟨hj',hj⟩)
    · intro hx j hj; exact hx j (Finset.mem_of_mem_erase hj)
  have hc' := Nat.find_min' he ⟨s.erase i,rfl,H⟩
  rw [← hc,Finset.card_erase_of_mem hi] at hc'
  have hp := Finset.card_pos.mpr ⟨i,hi⟩
  omega

lemma eval_self_pos {a : V} (ha : a≠0) : 0<Eval a a := by
  obtain ⟨j,hj⟩ : ∃ j,a j≠0 := by
    by_contra! h; exact ha (funext h)
  unfold Eval
  exact Finset.sum_pos' (fun i _=>mul_self_nonneg _) ⟨j,Finset.mem_univ _,mul_self_pos.mpr hj⟩

lemma interior_strict {m : ℕ} {A : Fin m→V} {b : Fin m→ℝ} {x : V}
    (hx : x∈interior (Poly A b)) {i : Fin m} (hn : A i≠0) : Eval (A i) x<b i := by
  have hxP := interior_subset hx
  rcases lt_or_eq_of_le (hxP i) with h|h
  · exact h
  · exfalso
    have hc : Continuous (fun t : ℝ=>x+t • A i) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hN : ∀ᶠ t : ℝ in 𝓝 0, x+t • A i∈Poly A b := by
      have hh := mem_interior_iff_mem_nhds.mp hx
      exact hc.continuousAt.eventually (by simpa using hh :
        ∀ᶠ z in 𝓝 (x+(0:ℝ) • A i),z∈Poly A b)
    obtain ⟨t,htP,ht⟩ := ((hN.filter_mono (nhdsWithin_le_nhds :
      𝓝[>] (0:ℝ)≤𝓝 0)).and self_mem_nhdsWithin).exists
    have hpos : 0<t := ht
    have he := htP i
    rw [eval_add,eval_smul,h] at he
    linarith [mul_pos hpos (eval_self_pos hn)]

lemma irredundant_representation {m : ℕ} (A : Fin m→V) (b : Fin m→ℝ)
    (hI : (interior (Poly A b)).Nonempty) :
    ∃ (n : ℕ) (C : Fin n→V) (d : Fin n→ℝ),
      Poly C d=Poly A b ∧ StrictInterior C d ∧ FacetWitness C d := by
  classical
  obtain ⟨x,hx⟩ := hI
  have hxP := interior_subset hx
  obtain ⟨s,hs,hmin⟩ := minimal_rows A b
  have hstrict (i : Fin m) (hi : i∈s) : Eval (A i) x<b i := by
    apply interior_strict hx
    intro hz
    obtain ⟨y,hy,hy'⟩ := hmin i hi
    have hx' := hxP i
    have hzero (z : V) : Eval (A i) z=0 := by rw [hz,eval_symm,eval_zero]
    rw [hzero] at hx' hy'
    linarith
  let n := s.card
  let e : Fin n≃↥s := s.equivFin.symm
  let C : Fin n→V := fun j=>A (e j).val
  let d : Fin n→ℝ := fun j=>b (e j).val
  have hP : Poly C d=Poly A b := by
    rw [← hs]
    ext y;constructor
    · intro hy i hi
      have h := hy (e.symm ⟨i,hi⟩)
      simpa [C,d] using h
    · intro hy j
      exact hy (e j).val (e j).property
  refine ⟨n,C,d,hP,⟨x,fun j=>hstrict _ (e j).property⟩,?_⟩
  intro j
  let i := (e j).val
  have hi : i∈s := (e j).property
  obtain ⟨y,hy,hy'⟩ := hmin i hi
  let r := (b i-Eval (A i) x)/(Eval (A i) y-Eval (A i) x)
  have hx' := hstrict i hi
  have hden : 0<Eval (A i) y-Eval (A i) x := by linarith
  have hr : 0<r := div_pos (by linarith) hden
  have hr' : r<1 := (div_lt_one hden).mpr (by linarith)
  let z := r • y+(1-r) • x
  refine ⟨z,?_ ,?_⟩
  · change Eval (A i) z=b i
    have he : r*(Eval (A i) y-Eval (A i) x)=b i-Eval (A i) x :=
      div_mul_cancel₀ _ hden.ne'
    dsimp [z]
    rw [eval_add,eval_smul,eval_smul]
    nlinarith
  · intro k hk
    let l := (e k).val
    have hl : l∈s := (e k).property
    have hli : l≠i := fun he => hk (e.injective (Subtype.ext he))
    have hyl := hy l (Finset.mem_erase.mpr ⟨hli,hl⟩)
    have hxl := hstrict l hl
    change Eval (A l) z<b l
    dsimp [z]
    rw [eval_add,eval_smul,eval_smul]
    have he : r*Eval (A l) y≤r*b l := mul_le_mul_of_nonneg_left hyl hr.le
    have hh : (1-r)*Eval (A l) x<(1-r)*b l :=
      mul_lt_mul_of_pos_left hxl (by linarith)
    linarith

end
end CubeFacet
