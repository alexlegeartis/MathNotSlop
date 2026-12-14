import GridAnchors
import Diamond

namespace OSP.HeilbronnRounding
open scoped BigOperators

def cornerCross (t h : ℝ) : Prop :=
  (t<1 ∧ 1<t+h) ∨ (t<2 ∧ 2<t+h) ∨ (t<3 ∧ 3<t+h)

theorem grid_det (t h : ℝ) (_ht : 0≤t) (hh : 0<h) (hH : h≤1/4) (_h4 : t+h≤4) :
    let q := cross (onDiamond t) (onDiamond (t+h))
    h*(1-h/2)≤q ∧ (¬cornerCross t h→q=h) := by
  dsimp
  have flatCase (H : cross (onDiamond t) (onDiamond (t+h))=h) :
      h*(1-h/2)≤cross (onDiamond t) (onDiamond (t+h)) ∧
        (¬cornerCross t h→cross (onDiamond t) (onDiamond (t+h))=h) :=
    ⟨by rw [H]; nlinarith only [sq_nonneg h],fun _=>H⟩
  have turnCase (c:ℝ) (H : cross (onDiamond t) (onDiamond (t+h))=h-2*(c-t)*(t+h-c))
      (hc : cornerCross t h) :
      h*(1-h/2)≤cross (onDiamond t) (onDiamond (t+h)) ∧
        (¬cornerCross t h→cross (onDiamond t) (onDiamond (t+h))=h) := by
    refine ⟨?_,fun Hn=>(Hn hc).elim⟩
    rw [H]
    nlinarith only [sq_nonneg ((c-t)-(t+h-c))]
  by_cases H1 : t+h≤1
  · apply flatCase
    rw [diamond_side0 t (by linarith only [hh,H1]),diamond_side0 _ H1]
    unfold cross
    ring
  by_cases h1 : t<1
  · apply turnCase 1 _ (Or.inl ⟨h1,lt_of_not_ge H1⟩)
    rw [diamond_side0 t h1.le,diamond_side1 _ (by linarith only [lt_of_not_ge H1])
      (by linarith only [h1,hH])]
    unfold cross
    ring
  by_cases H2 : t+h≤2
  · apply flatCase
    rw [diamond_side1 t (le_of_not_gt h1) (by linarith only [hh,H2]),
      diamond_side1 _ (by linarith only [le_of_not_gt h1,hh]) H2]
    unfold cross
    ring
  by_cases h2 : t<2
  · apply turnCase 2 _ (Or.inr (Or.inl ⟨h2,lt_of_not_ge H2⟩))
    rw [diamond_side1 t (le_of_not_gt h1) h2.le,diamond_side2 _
      (by linarith only [lt_of_not_ge H2]) (by linarith only [h2,hH])]
    unfold cross
    ring
  by_cases H3 : t+h≤3
  · apply flatCase
    rw [diamond_side2 t (le_of_not_gt h2) (by linarith only [hh,H3]),
      diamond_side2 _ (by linarith only [le_of_not_gt h2,hh]) H3]
    unfold cross
    ring
  by_cases h3 : t<3
  · apply turnCase 3 _ (Or.inr (Or.inr ⟨h3,lt_of_not_ge H3⟩))
    rw [diamond_side2 t (le_of_not_gt h2) h3.le,diamond_side3 _
      (by linarith only [lt_of_not_ge H3])]
    unfold cross
    ring
  · apply flatCase
    rw [diamond_side3 t (le_of_not_gt h3),
      diamond_side3 _ (by linarith only [hh,le_of_not_gt h3])]
    unfold cross
    ring

theorem corner_between_indices {n i k : ℕ} (hn : 0<n) (_hk : 0<k)
    (hin : (i:ℝ)*(4/(n:ℝ))<(k:ℝ)) (hni : (k:ℝ)<(i:ℝ)*(4/(n:ℝ))+4/(n:ℝ)) :
    i=(n*k-1)/4 := by
  have hN : 0<(n:ℝ) := by exact_mod_cast hn
  have H₁ : (i:ℝ)*4<(n:ℝ)*k := by
    have H := (mul_lt_mul_of_pos_right hin hN)
    field_simp at H
    nlinarith only [H]
  have H₂ : (n:ℝ)*k<((i:ℝ)+1)*4 := by
    have H := (mul_lt_mul_of_pos_right hni hN)
    field_simp at H
    nlinarith only [H]
  have M₁ : i*4<n*k := by exact_mod_cast H₁
  have M₂ : n*k<(i+1)*4 := by exact_mod_cast H₂
  omega

noncomputable def crossingSet (n : ℕ) : Finset (Fin n) := by
  classical
  let Δ : ℝ := 4/(n:ℝ)
  exact Finset.univ.filter (fun i : Fin n => cornerCross ((i.val:ℝ)*Δ) Δ)

theorem crossing_set_small (n : ℕ) [NeZero n] : (crossingSet n).card≤3 := by
  classical
  let v : Fin n→ℕ := fun i=>i.val
  let possible : Finset ℕ := {(n*1-1)/4,(n*2-1)/4,(n*3-1)/4}
  let S : Finset (Fin n) := Finset.univ.filter (fun i=>cornerCross ((i.val:ℝ)*(4/(n:ℝ))) (4/(n:ℝ)))
  have hV : Function.Injective v := fun _ _ h=>Fin.ext h
  have H : S.image v ⊆ possible := by
    intro j hj
    obtain ⟨i,hi,E⟩ := Finset.mem_image.mp hj
    have W := (Finset.mem_filter.mp hi).2
    have Hn : 0<n := Nat.pos_of_ne_zero (NeZero.ne n)
    rcases W with H|H|H
    · have T := corner_between_indices Hn (by decide : 0<1) (by simpa using H.1) (by simpa using H.2)
      rw [← E]
      simp [possible,v,T]
    · have T := corner_between_indices Hn (by decide : 0<2) (by exact_mod_cast H.1) (by exact_mod_cast H.2)
      rw [← E]
      simp [possible,v,T]
    · have T := corner_between_indices Hn (by decide : 0<3) (by exact_mod_cast H.1) (by exact_mod_cast H.2)
      rw [← E]
      simp [possible,v,T]
  change S.card≤3
  rw [← Finset.card_image_of_injective S hV]
  have hp : possible.card≤3 := by
    unfold possible
    exact (Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
  exact (Finset.card_le_card H).trans hp

#print axioms grid_det
#print axioms crossing_set_small
end OSP.HeilbronnRounding
