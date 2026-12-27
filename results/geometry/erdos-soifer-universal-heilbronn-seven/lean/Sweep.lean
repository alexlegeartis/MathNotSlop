import Plane
import Chords
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fin.Tuple.Sort

/-!
Order the other six points about an exposed point o. For any i<j the
triangle oij lies in the difference of two angular sectors, up to a line.
Subtracting their areas proves all subsequence inequalities by telescoping.
-/
open Set MeasureTheory
noncomputable section
namespace Soifer
namespace Sweep

def L (t : ℝ) (a : Pt) := a.1 + t*a.2

theorem generic (p : Fin 7 → Pt) (inj : Function.Injective p) :
    ∃ t : ℝ, Function.Injective (fun i => L t (p i)) := by
  have : Infinite ℝ := Infinite.of_injective (fun n : ℕ => (n : ℝ)) Nat.cast_injective
  let bad := fun z : Fin 7 × Fin 7 =>
    ((p z.2).1-(p z.1).1) / ((p z.1).2-(p z.2).2)
  obtain ⟨t,ht⟩ := (finite_range bad).exists_notMem
  refine ⟨t,?_⟩
  intro i j e
  simp only [L] at e
  by_cases y : (p i).2 = (p j).2
  · rw [y] at e
    exact inj (Prod.ext (by linarith) y)
  · exact False.elim (ht ⟨(i,j), (div_eq_iff (sub_ne_zero.mpr y)).2 (by dsimp; linarith)⟩)

def sector (K : Set Pt) (t : ℝ) (o a : Pt) : Set Pt :=
  K ∩ {z | 0 ≤ L t (z-o) ∧ br o a z ≤ 0}

lemma compact_sec {K : Set Pt} (H : Body K) (t : ℝ) (o a : Pt) :
    IsCompact (sector K t o a) := by
  unfold sector L br det
  apply H.compact.inter_right
  rw [ofPred_and]
  exact (isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop))

lemma detL (t : ℝ) (o a b : Pt) :
    br o a b = L t (a-o) * (b-o).2 - L t (b-o) * (a-o).2 := by
  simp [L,br,det]; ring

lemma sweep {K : Set Pt} (H : Body K) {t : ℝ} {o a b : Pt}
    (ho : o ∈ K) (ha : a ∈ K) (hb : b ∈ K)
    (la : 0 < L t (a-o)) (lb : 0 < L t (b-o)) (ab : 0 < br o a b) :
    volume.real (sector K t o a) + br o a b/2 ≤ volume.real (sector K t o b) := by
  have sub : sector K t o a ∪ tri o a b ⊆ sector K t o b := by
    rintro z (⟨hz,hz',hz''⟩|hz)
    · refine ⟨hz,hz',?_⟩
      apply nonpos_of_mul_nonpos_right _ la
      have e : L t (a-o)*br o b z = L t (b-o)*br o a z-L t (z-o)*br o a b := by
        simp [L,br,det]; ring
      rw [e]
      exact sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos lb.le hz'').trans
        (mul_nonneg hz' ab.le))
    · refine ⟨tri_sub H.convex ho ha hb hz,?_⟩
      obtain ⟨⟨r,s⟩,⟨hr,hs,_⟩,rfl⟩ := hz
      dsimp at hr hs
      have e : L t (place o (a-o) (b-o) (r,s)-o) =
          r * L t (a-o) + s * L t (b-o) := by simp [L,place]; ring
      have f : br o b (place o (a-o) (b-o) (r,s)) = -(r*br o a b) := by
        simp [br,det,place]; ring
      exact ⟨e.symm ▸ add_nonneg (mul_nonneg hr la.le) (mul_nonneg hs lb.le),
        f.symm ▸ neg_nonpos.mpr (mul_nonneg hr ab.le)⟩
  have ha0 : a-o ≠ 0 := by
    intro e
    rw [e] at la
    simp [L] at la
  have hnull : volume (sector K t o a ∩ tri o a b) = 0 := by
    apply measure_mono_null _ (vol_line o (a-o))
    rintro z ⟨hz,ht⟩
    have e : br o a z = 0 := by
      refine le_antisymm hz.2.2 ?_
      obtain ⟨⟨r,s⟩,⟨_,hs,_⟩,rfl⟩ := ht
      rw [show br o a (place o (a-o) (b-o) (r,s)) = s * br o a b by
        simp [br,det,place]; ring]
      exact mul_nonneg hs ab.le
    obtain ⟨r,hr⟩ := along (a := z-o) (b := 0) ha0
      (by rw [show det (a-o) (z-o) = 0 from e]; simp [det])
    rw [zero_add] at hr
    exact ⟨r,by change o + r • (a-o) = z; rw [← hr]; simp⟩
  have hu := measureReal_union_add_inter (compact_tri o a b).measurableSet
    (compact_sec H t o a).measure_lt_top.ne (compact_tri o a b).measure_lt_top.ne (μ := volume)
  have zi : volume.real (sector K t o a ∩ tri o a b) = 0 := by rw [measureReal_def,hnull]; rfl
  rw [zi,add_zero,vol_tri,abs_of_pos ab] at hu
  rw [← hu]
  exact measureReal_mono sub (compact_sec H t o b).measure_lt_top.ne

def scaled (o a b : Pt) : ℝ := 9/2 * br o a b

lemma affine (o a b c : Pt) :
    scaled o a b - scaled o a c + scaled o b c = 9/2 * br a b c := by
  simp [scaled,br,det]; ring

lemma plucker (o a b c d : Pt) :
    scaled o a c * scaled o b d - scaled o a b * scaled o c d -
      scaled o a d * scaled o b c = 0 := by
  simp [scaled,br,det]; ring

/-- The inputs to the algebraic certificate, before writing out the 16 paths. -/
theorem prepare {K : Set Pt} (H : Body K) (unit : volume K = 1)
    {p : Fin 7 → Pt} (inj : Function.Injective p) (mem : ∀ i, p i ∈ K) (big : Large (1/9) p) :
    ∃ (o : Pt) (r : Fin 6 → Pt) (y : Fin 6 → ℝ),
      (∀ i, 0 ≤ y i ∧ y i ≤ 9) ∧
      (∀ i j, i < j → 1 < scaled o (r i) (r j) ∧ scaled o (r i) (r j) ≤ y j-y i) ∧
      (∀ i j k, i < j → j < k →
        0 < scaled o (r i) (r j)-scaled o (r i) (r k)+scaled o (r j) (r k)-1 ∨
        0 < -scaled o (r i) (r j)+scaled o (r i) (r k)-scaled o (r j) (r k)-1) := by
  obtain ⟨t,hin⟩ := generic p inj
  obtain ⟨k,_,hmin⟩ := Finset.exists_min_image Finset.univ (fun i => L t (p i))
    Finset.univ_nonempty
  let o := p k
  let angle (i : Fin 6) := (p (k.succAbove i)-o).2 / L t (p (k.succAbove i)-o)
  let f : Fin 6 → Fin 7 := fun i => k.succAbove (Tuple.sort angle i)
  let r := fun i => p (f i)
  have fi : Function.Injective f := Fin.succAbove_right_injective.comp (Tuple.sort angle).injective
  have fk (i : Fin 6) : k ≠ f i := Fin.ne_succAbove _ _
  have pos (i : Fin 6) : 0 < L t (r i-o) := by
    have e := lt_of_le_of_ne (hmin (f i) (Finset.mem_univ _)) (hin.ne (fk i))
    change L t o < L t (r i) at e
    simp [L] at e ⊢
    linarith
  refine ⟨o,r,fun i => 9*volume.real (sector K t o (r i)),?_,?_,?_⟩
  · intro i
    have e : volume.real K = 1 := by rw [measureReal_def,unit]; simp
    have le := measureReal_mono (show sector K t o (r i) ⊆ K from inter_subset_left)
      (μ := volume) H.compact.measure_lt_top.ne
    constructor
    · exact mul_nonneg (by norm_num) measureReal_nonneg
    · linarith
  · intro i j ij
    have bd : 2*(1/9) < |br o (r i) (r j)| :=
      big.any (fk i) (fk j) (fi.ne ij.ne)
    have ord : (r i-o).2/L t (r i-o) ≤ (r j-o).2/L t (r j-o) :=
      Tuple.monotone_sort angle ij.le
    have ha : 0 ≤ br o (r i) (r j) := by
      rw [detL t]
      linarith [(div_le_div_iff₀ (pos i) (pos j)).mp ord]
    rw [abs_of_nonneg ha] at bd
    have h := sweep H (mem k) (mem (f i)) (mem (f j)) (pos i) (pos j)
      (by change 0 < br o (r i) (r j); linarith)
    change volume.real (sector K t o (r i)) + br o (r i) (r j)/2 ≤
      volume.real (sector K t o (r j)) at h
    unfold scaled; constructor <;> linarith
  · intro i j l ij jl
    have bd : 2*(1/9) < |br (r i) (r j) (r l)| :=
      big.any (fi.ne ij.ne) (fi.ne (ij.trans jl).ne) (fi.ne jl.ne)
    have e := affine o (r i) (r j) (r l)
    rcases lt_abs.mp bd with u|u
    · left; linarith
    · right; linarith
end Sweep
end Soifer
