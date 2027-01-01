import Mathlib.Tactic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt

noncomputable section
open Filter Set Finset
open scoped BigOperators Topology
namespace PairSampling

structure Dist where
  p : ℕ→ℝ
  nonneg : ∀ i,0≤p i
  total : HasSum p 1

def mask (f:ℕ→ℝ) (B:Set ℕ) : ℕ→ℝ := B.indicator f
def mass (f:ℕ→ℝ) (B:Set ℕ) : ℝ := ∑' i,mask f B i
lemma mask_nonneg {f:ℕ→ℝ} (hf:∀ i,0≤f i) (B:Set ℕ) (i:ℕ) : 0≤mask f B i := by
  by_cases h:i∈B <;> simp [mask,h,hf]
lemma mask_le {f:ℕ→ℝ} (hf:∀ i,0≤f i) (B:Set ℕ) (i:ℕ) : mask f B i≤f i := by
  by_cases h:i∈B <;> simp [mask,h,hf]
lemma mask_sum {f:ℕ→ℝ} (hf:∀ i,0≤f i) (hs:Summable f) (B:Set ℕ) : Summable (mask f B) :=
  Summable.of_nonneg_of_le (mask_nonneg hf B) (mask_le hf B) hs
lemma mass_nonneg {f:ℕ→ℝ} (hf:∀ i,0≤f i) (B:Set ℕ) : 0≤mass f B := tsum_nonneg (mask_nonneg hf B)
lemma mass_le_total {f:ℕ→ℝ} (hf:∀ i,0≤f i) (hs:Summable f) (B:Set ℕ) : mass f B≤∑'i,f i :=
  Summable.tsum_le_tsum (mask_le hf B) (mask_sum hf hs B) hs
lemma mass_add_compl {f:ℕ→ℝ} (hf:∀ i,0≤f i) (hs:Summable f) (B:Set ℕ) : mass f B+mass f Bᶜ=∑' i,f i := by
  rw [mass,mass,←(mask_sum hf hs B).tsum_add (mask_sum hf hs Bᶜ)]
  congr 1; funext i; by_cases h:i∈B <;> simp [mask,h]
lemma mass_singleton (f:ℕ→ℝ) (i:ℕ) : mass f {i}=f i := by
  unfold mass; rw [tsum_eq_sum (s:={i}) (fun j hj=>by simp [mask,Finset.notMem_singleton.mp hj]),Finset.sum_singleton]; simp [mask]
lemma dist_le_one (p:Dist) (i:ℕ) : p.p i≤1 := by
  have H := p.total.summable.le_tsum i (fun j _=>p.nonneg j)
  rwa [p.total.tsum_eq] at H
lemma dist_pos (p:Dist) : ∃ i,0<p.p i := by
  by_contra! h
  have he : p.p=0:=by funext i; exact le_antisymm (h i) (p.nonneg i)
  have H:=p.total.tsum_eq; rw [he] at H; simpa using H
lemma sq_summable (p:Dist) : Summable (fun i=>p.p i^2) :=
  Summable.of_nonneg_of_le (fun _=>sq_nonneg _) (fun i=>by nlinarith [p.nonneg i,dist_le_one p i,mul_nonneg (p.nonneg i) (sub_nonneg.mpr (dist_le_one p i))]) p.total.summable
def sqTotal (p:Dist) : ℝ := ∑' i,p.p i^2
lemma sqTotal_pos (p:Dist) : 0<sqTotal p := by
  obtain ⟨i,hi⟩:=dist_pos p
  exact (sq_summable p).tsum_pos (fun _=>by positivity) i (sq_pos_of_pos hi)
lemma sqTotal_le_one (p:Dist) : sqTotal p≤1 := by
  rw [←p.total.tsum_eq]
  exact (sq_summable p).tsum_le_tsum (fun i=>by nlinarith [mul_nonneg (p.nonneg i) (sub_nonneg.mpr (dist_le_one p i))]) p.total.summable

def squareDist (p:Dist) : Dist where
  p:=fun i=>p.p i^2/sqTotal p
  nonneg:=fun i=>div_nonneg (sq_nonneg _) (sqTotal_pos p).le
  total:=by
    have H := (sq_summable p).hasSum.div_const (sqTotal p)
    change HasSum _ (sqTotal p/sqTotal p) at H
    simpa only [div_self (sqTotal_pos p).ne'] using H

-- Work with M1 squared probabilities directly. Every source law gives such
-- a law, and every such law with summable square roots is realized by a
-- unique source probability vector after normalizing those roots.
def Valid (w:Dist) : Prop := Summable (fun i=>Real.sqrt (w.p i))
lemma square_valid (p:Dist) : Valid (squareDist p) := by
  have H (i:ℕ) : Real.sqrt ((squareDist p).p i)=p.p i/Real.sqrt (sqTotal p) := by
    change Real.sqrt (p.p i^2/sqTotal p)=_
    rw [Real.sqrt_div (sq_nonneg _),Real.sqrt_sq (p.nonneg i)]
  simp only [Valid,H]; exact p.total.summable.div_const _
def rootTotal (w:Dist) : ℝ := ∑' i,Real.sqrt (w.p i)
lemma rootTotal_pos (w:Dist) (hv:Valid w) : 0<rootTotal w := by
  obtain ⟨i,hi⟩:=dist_pos w
  exact hv.tsum_pos (fun _=>Real.sqrt_nonneg _) i (Real.sqrt_pos.mpr hi)
def unsquare (w:Dist) (hv:Valid w) : Dist where
  p:=fun i=>Real.sqrt (w.p i)/rootTotal w
  nonneg:=fun i=>div_nonneg (Real.sqrt_nonneg _) (rootTotal_pos w hv).le
  total:=by
    have H:=hv.hasSum.div_const (rootTotal w)
    change HasSum _ (rootTotal w/rootTotal w) at H
    simpa only [div_self (rootTotal_pos w hv).ne'] using H
lemma unsquare_sqTotal (w:Dist) (hv:Valid w) : sqTotal (unsquare w hv)=(rootTotal w)^(-2:ℤ) := by
  unfold sqTotal
  have H (i:ℕ) : (unsquare w hv).p i^2=w.p i/(rootTotal w)^2 := by
    change (Real.sqrt (w.p i)/rootTotal w)^2=_; rw [div_pow,Real.sq_sqrt (w.nonneg i)]
  simp_rw [H]; rw [tsum_div_const,w.total.tsum_eq]; simp [zpow_neg,one_div]
lemma square_unsquare (w:Dist) (hv:Valid w) (i:ℕ) : (squareDist (unsquare w hv)).p i=w.p i := by
  change (Real.sqrt (w.p i)/rootTotal w)^2/sqTotal (unsquare w hv)=_
  rw [div_pow,Real.sq_sqrt (w.nonneg i),unsquare_sqTotal,zpow_neg]
  simp only [zpow_ofNat]; field_simp [(rootTotal_pos w hv).ne']
lemma unsquare_square (p:Dist) (i:ℕ) : (unsquare (squareDist p) (square_valid p)).p i=p.p i := by
  have H (j:ℕ) : Real.sqrt ((squareDist p).p j)=p.p j/Real.sqrt (sqTotal p) := by
    change Real.sqrt (p.p j^2/sqTotal p)=_; rw [Real.sqrt_div (sq_nonneg _),Real.sqrt_sq (p.nonneg j)]
  change Real.sqrt ((squareDist p).p i)/(∑' j,Real.sqrt ((squareDist p).p j))=_
  simp_rw [H]; rw [tsum_div_const,p.total.tsum_eq]; field_simp [(Real.sqrt_pos.mpr (sqTotal_pos p)).ne']

-- Exact total variation on countable colors, represented by the maximizing
-- positive-difference event. We prove that it dominates every group event.
def positiveGroup (w y:Dist) : Set ℕ := {i|y.p i<w.p i}
def discrepancy (w y:Dist) : ℝ := mass w.p (positiveGroup w y)-mass y.p (positiveGroup w y)
lemma mass_sub_eq (w y:Dist) (B:Set ℕ) : mass w.p B-mass y.p B=∑' i,(mask w.p B i-mask y.p B i) := by
  unfold mass; rw [←(mask_sum w.nonneg w.total.summable B).tsum_sub (mask_sum y.nonneg y.total.summable B)]
lemma group_diff_le (w y:Dist) (B:Set ℕ) : mass w.p B-mass y.p B≤discrepancy w y := by
  unfold discrepancy; rw [mass_sub_eq,mass_sub_eq]
  apply Summable.tsum_le_tsum
  · intro i; by_cases H:i∈B <;> by_cases J:y.p i<w.p i <;> simp [mask,H,positiveGroup,J] <;> linarith
  · exact (mask_sum w.nonneg w.total.summable B).sub (mask_sum y.nonneg y.total.summable B)
  · exact (mask_sum w.nonneg w.total.summable _).sub (mask_sum y.nonneg y.total.summable _)
lemma discrepancy_nonneg (w y:Dist) : 0≤discrepancy w y:=by
  simpa [mass,mask] using group_diff_le w y ∅
end PairSampling
