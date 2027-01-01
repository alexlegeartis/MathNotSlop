import Sample
import Fractional
open MeasureTheory Set Filter
noncomputable section
namespace Maxima

theorem maximum_eq_sup {n : ℕ} (hn : 0<n) (x : Fin n→ℝ) (hx : ∀ i, 0≤x i) :
    maximum n x = Finset.univ.sup' (show (Finset.univ : Finset (Fin n)).Nonempty from ⟨⟨0,hn⟩,Finset.mem_univ _⟩) x := by
  let i : Fin n := ⟨0,hn⟩
  have he : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i,Finset.mem_univ _⟩
  have h0 : 0≤Finset.univ.sup' he x := (hx i).trans (Finset.le_sup' x (Finset.mem_univ i))
  apply le_antisymm
  · exact (maximum_le h0).mpr (fun i=>Finset.le_sup' x (Finset.mem_univ i))
  · exact Finset.sup'_le _ _ (fun j _=>(maximum_le (maximum_nonneg x)).mp le_rfl j)

theorem translated_explicit (m r : ℕ) (x : Fin (m+r)→ℝ) :
    translated m r x =
      maximum m (fun i => x (Fin.castLE (show m≤m+r by omega) i)) +
      ∑ j : Fin r, x (Fin.natAdd m j)/((m+(j:ℕ)+1:ℕ):ℝ) := by
  induction r with
  | zero =>
    simp [translated]
  | succ r ih =>
    rw [translated,ih,Fin.sum_univ_castSucc]
    have h1 : (fun i : Fin m => (Fin.init x) (Fin.castLE (show m≤m+r by omega) i)) =
        (fun i => x (Fin.castLE (show m≤m+(r+1) by omega) i)) := by ext i; rfl
    have h2 (j : Fin r) : (Fin.init x) (Fin.natAdd m j) = x (Fin.natAdd m j.castSucc) := by
      congr 1
    have h3 : Fin.natAdd m (Fin.last r) = Fin.last (m+r) := by apply Fin.ext; rfl
    simp_rw [h1,h2,h3,Fin.val_castSucc,Fin.val_last]
    ring

theorem unit_frac_not_next {K : ℕ} (hK : 1≤K) {A : ℝ} (hA : 0<A) :
    ¬ ContDiffOn ℝ (K+1:ℕ) (unitDensity (frac K)) (Icc 0 A) := by
  intro hf
  let p := normConst (frac K)
  have hc := (frac_smooth K).continuous
  have hn : ∀ t∈Icc (0:ℝ) 1,0≤frac K t := fun t ht=>Real.rpow_nonneg ht.1 _
  have hp : 0<p := normConst_pos hc hn
  let B := min A 1
  have hB : 0<B := by dsimp [B]; positivity
  have hf' := hf.mono (Icc_subset_Icc_right (min_le_left A 1))
  let u := fun t => unitDensity (frac K) t/p-1
  have hud : ContDiffOn ℝ (K+1:ℕ) u (Icc 0 B) :=
    (hf'.div_const p).sub contDiffOn_const
  apply frac_not_next hK hB
  apply hud.congr
  intro t ht
  change frac K t = unitDensity (frac K) t/p-1
  rw [unitDensity,indicator_of_mem (show t∈Icc (0:ℝ) 1 from ⟨ht.1,ht.2.trans (min_le_right A 1)⟩)]
  change frac K t = p*(1+frac K t)/p-1
  field_simp
  ring

end Maxima
