import Coefficients
open scoped ENNReal BigOperators
open Set Filter Topology Finset MeasureTheory
namespace KMW
noncomputable section

def rot (u : Circ) (z : ℂ) := (u:ℂ)*z
def unrot (u : Circ) (z : ℂ) := (starRingEnd ℂ (u:ℂ))*z
lemma rot_norm (u : Circ) (z : ℂ) : ‖rot u z‖=‖z‖ := by simp [rot,norm_mul,circ_norm]
lemma unrot_norm (u : Circ) (z : ℂ) : ‖unrot u z‖=‖z‖ := by simp [unrot,norm_mul,circ_norm]
lemma rot_unrot (u : Circ) (z : ℂ) : rot u (unrot u z)=z := by
  rw [rot,unrot,←mul_assoc,Complex.mul_conj']
  simp [circ_norm]
lemma unrot_rot (u : Circ) (z : ℂ) : unrot u (rot u z)=z := by
  rw [unrot,rot,←mul_assoc,Complex.conj_mul']
  simp [circ_norm]
lemma rot_disk (u : Circ) {z : ℂ} (hz : z∈disk) : rot u z∈disk := by simpa [disk,rot_norm] using hz
lemma unrot_disk (u : Circ) {z : ℂ} (hz : z∈disk) : unrot u z∈disk := by simpa [disk,unrot_norm] using hz
lemma unrot_odisk (u : Circ) {z : ℂ} (hz : z∈odisk) : unrot u z∈odisk := by simpa [odisk,unrot_norm] using hz
lemma rot_sub (u : Circ) (z w : ℂ) : rot u z-rot u w=rot u (z-w) := by unfold rot; ring
lemma unrot_sub (u : Circ) (z w : ℂ) : unrot u z-unrot u w=unrot u (z-w) := by unfold unrot; ring
lemma rot_analytic (u : Circ) : Differentiable ℂ (rot u) := (differentiable_const _).mul differentiable_id
lemma unrot_analytic (u : Circ) : Differentiable ℂ (unrot u) := (differentiable_const _).mul differentiable_id

def F {δ L : ℝ} (D : RegularMeasure δ L) (u : Circ) (z : ℂ) := rot u (G D (unrot u z))

variable {δ L : ℝ} (D : RegularMeasure δ L) (u : Circ) (hδ : 0<δ) (hδ1 : δ≤1) (hL : 0<L)
include hδ hδ1 in
lemma F_disk {z : ℂ} (hz : z∈disk) : F D u z∈disk :=
  rot_disk u (G_disk D hδ hδ1 (unrot_disk u hz))
include hδ hδ1 in
lemma F_zero : F D u 0=0 := by unfold F unrot; rw [mul_zero,G_zero D hδ hδ1]; simp [rot]
include hδ hδ1 in
lemma F_peak {z : ℂ} (hz : z∈D.E) : F D u (rot u z)=(u:ℂ) := by unfold F; rw [unrot_rot,G_peak D hδ hδ1 hz]; simp [rot]
include hδ hδ1 in
lemma F_analytic (prior : CauchyAnalyticInput) : DifferentiableOn ℂ (F D u) odisk :=
  (rot_analytic u).differentiableOn.comp ((G_analytic D hδ hδ1 prior).comp (unrot_analytic u).differentiableOn (fun z hz=>unrot_odisk u hz)) (fun _ _=>Set.mem_univ _)
include hδ hδ1 hL in
lemma F_small : HB (fun z=>F D u z-z) (C1 L*c δ) := by
  have H := G_small D hδ hδ1 hL
  have he (z : ℂ) : F D u z-z=rot u (G D (unrot u z)-unrot u z) := by unfold F; rw [←rot_sub,rot_unrot]
  refine ⟨?_,?_⟩
  · intro z hz
    change ‖F D u z-z‖≤_
    rw [he,rot_norm]; exact H.1 _ (unrot_disk u hz)
  · intro z hz w hw
    rw [show F D u z-z-(F D u w-w)=(F D u z-z)-(F D u w-w) by rfl,he,he,rot_sub,rot_norm]
    have HH := H.2 _ (unrot_disk u hz) _ (unrot_disk u hw)
    rwa [unrot_sub,unrot_norm] at HH

lemma HB.one : HB (fun _=> (1:ℂ)) 1 := by constructor <;> intros <;> simp [Real.rpow_nonneg (norm_nonneg _) _]
def powC : ℕ→ℝ | 0=>1 | n+1=>2*2*powC n
lemma powC_nonneg (n : ℕ) : 0≤powC n := by induction n with | zero=>norm_num [powC] | succ n ih=>simp [powC]; positivity
lemma id_pow_HB (n : ℕ) : HB (fun z=>z^n) (powC n) := by
  induction n with
  | zero=>simpa [powC] using HB.one
  | succ n ih=>
    have H := idHB.mul ih
    simpa [pow_succ',powC,id_eq] using H

def gapC : ℕ→ℝ | 0=>0 | n+1=>6*gapC n+2*powC n
lemma gapC_nonneg (n : ℕ) : 0≤gapC n := by induction n with | zero=>norm_num [gapC] | succ n ih=>simp [gapC]; positivity [powC_nonneg n]
lemma HB.zero : HB (fun _=> (0:ℂ)) 0 := by simp [HB]
lemma pow_gap_HB {f : ℂ→ℂ} {e : ℝ} (he : e≤1) (hF : HB (fun z=>f z-z) e) (n : ℕ) :
    HB (fun z=>f z^n-z^n) (gapC n*e) := by
  have Hf : HB f 3 := by
    have H := idHB.add hF
    have heq : (fun z=>id z+(f z-z))=f := by funext z; simp
    rw [heq] at H
    exact H.mono (by linarith)
  induction n with
  | zero=>simpa [gapC] using HB.zero
  | succ n ih=>
    have H := (Hf.mul ih).add (hF.mul (id_pow_HB n))
    have heq : (fun z=>f z*(f z^n-z^n)+(f z-z)*z^n)=(fun z=>f z^(n+1)-z^(n+1)) := by funext z; simp [pow_succ']; ring
    rw [heq] at H
    convert H using 1 <;> simp [gapC] <;> ring

def polC (b : Coeff) (N : ℕ) := ∑ n∈range N,‖b n‖*gapC (n+1)
lemma polC_nonneg (b : Coeff) (N : ℕ) : 0≤polC b N := Finset.sum_nonneg fun n hn=>mul_nonneg (norm_nonneg _) (gapC_nonneg _)
lemma HB.sum {ι : Type*} (s : Finset ι) (f : ι→ℂ→ℂ) (C : ι→ℝ) (h : ∀ i∈s,HB (f i) (C i)) :
    HB (fun z=>∑ i∈s,f i z) (∑ i∈s,C i) := by
  classical
  induction s using Finset.induction_on with
  | empty=>simpa using HB.zero
  | @insert i s hi ih=>
    have H := (h i (mem_insert_self i s)).add (ih (fun j hj=>h j (mem_insert_of_mem hj)))
    simpa [sum_insert hi] using H
lemma pol_gap_HB (b : Coeff) (N : ℕ) {f : ℂ→ℂ} {e : ℝ} (he : e≤1) (hF : HB (fun z=>f z-z) e) :
    HB (fun z=>pol b N (f z)-pol b N z) (polC b N*e) := by
  have H := HB.sum (range N) (fun n z=>b n*(f z^(n+1)-z^(n+1))) (fun n=>‖b n‖*(gapC (n+1)*e))
    (fun n hn=>(pow_gap_HB he hF (n+1)).smul (b n))
  have heq : (fun z=>∑ n∈range N,b n*(f z^(n+1)-z^(n+1)))=(fun z=>pol b N (f z)-pol b N z) := by
    funext z; simp [pol,mul_sub,sum_sub_distrib]
  rw [heq] at H
  convert H using 1
  unfold polC
  simp only [sum_mul,mul_assoc]
end
end KMW
