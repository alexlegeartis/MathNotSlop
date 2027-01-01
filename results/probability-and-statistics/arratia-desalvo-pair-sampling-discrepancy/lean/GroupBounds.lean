import Loss
import Weights

noncomputable section
open Filter Set Finset
open scoped BigOperators Topology
namespace PairSampling

def groupLoss (w:Dist) (B:Set ℕ) (t:ℝ) : ℝ := ∑' i,loss t (mask w.p B i)
def groupSurv (w:Dist) (B:Set ℕ) (t:ℝ) : ℝ := if 0<t then Real.exp (-groupLoss w B t) else 1
lemma sum_exists_pos {f:ℕ→ℝ} (hf:∀ i,0≤f i) (h:0<∑'i,f i) : ∃ i,0<f i := by
  by_contra! h'; have he:f=0:=funext (fun i=>le_antisymm (h' i) (hf i)); simpa [he] using h
lemma groupLoss_summable (w:Dist) (B:Set ℕ) {t:ℝ} (ht:0<t) : Summable (fun i=>loss t (mask w.p B i)) :=
  Summable.of_nonneg_of_le (fun _=>loss_nonneg ht.le) (fun i=>by nlinarith [loss_dust ht (mask_nonneg w.nonneg B i)])
    ((mask_sum w.nonneg w.total.summable B).mul_left (t^2/2))
lemma masked_le_mass (w:Dist) (B:Set ℕ) (i:ℕ) : mask w.p B i≤mass w.p B :=
  (mask_sum w.nonneg w.total.summable B).le_tsum i (fun j _=>mask_nonneg w.nonneg B j)
lemma groupLoss_nonneg (w:Dist) (B:Set ℕ) (t:ℝ) (ht:0≤t) : 0≤groupLoss w B t := tsum_nonneg fun _=>loss_nonneg ht
lemma group_concentrate (w:Dist) (B:Set ℕ) {t:ℝ} (ht:0<t) (hb:0<mass w.p B) :
    loss t (mass w.p B)≤groupLoss w B t := by
  let b:=mass w.p B
  have H := Summable.tsum_le_tsum (fun i=>loss_chord ht hb (mask_nonneg w.nonneg B i) (masked_le_mass w B i))
    (((mask_sum w.nonneg w.total.summable B).div_const b).mul_right (loss t b)) (groupLoss_summable w B ht)
  change ∑' i, (mask w.p B i/b)*loss t b ≤ _ at H
  rw [tsum_mul_right,tsum_div_const] at H
  change b/b*loss t b≤_ at H
  have hb':b≠0:=hb.ne'
  rw [div_self hb',one_mul] at H
  exact H
lemma group_concentrate_strict (w:Dist) (B:Set ℕ) {t:ℝ} (ht:0<t) (hb:0<mass w.p B)
    {i:ℕ} (hi:0<mask w.p B i) (hil:mask w.p B i<mass w.p B) :
    loss t (mass w.p B)<groupLoss w B t := by
  let b:=mass w.p B
  have H := Summable.tsum_lt_tsum (fun j=>loss_chord ht hb (mask_nonneg w.nonneg B j) (masked_le_mass w B j))
    (loss_chord_strict ht hi hil) (((mask_sum w.nonneg w.total.summable B).div_const b).mul_right (loss t b)) (groupLoss_summable w B ht)
  change ∑' j,(mask w.p B j/b)*loss t b < _ at H
  rw [tsum_mul_right,tsum_div_const] at H
  change b/b*loss t b<_ at H
  have hb':b≠0:=hb.ne'
  rw [div_self hb',one_mul] at H
  exact H
lemma group_dust_strict (w:Dist) (B:Set ℕ) {t:ℝ} (ht:0<t) (hb:0<mass w.p B) :
    groupLoss w B t<t^2*mass w.p B/2 := by
  obtain ⟨i,hi⟩:=sum_exists_pos (mask_nonneg w.nonneg B) hb
  have H := Summable.tsum_lt_tsum (fun j=>loss_dust ht (mask_nonneg w.nonneg B j)) (loss_dust_strict ht hi)
    (groupLoss_summable w B ht) (((mask_sum w.nonneg w.total.summable B).mul_left (t^2)).div_const 2)
  rw [tsum_div_const,tsum_mul_left] at H; exact H

-- Equalizing any collection supported on at most n positions. The tangent
-- intercept is strictly positive, so allowing fewer than n also loses.
lemma tangent_intercept_pos {t u:ℝ} (ht:0<t) (hu:0<u) : 0<loss t u-lossSlope t u*u := by
  have H:=loss_tangent_strict ht hu (le_refl 0) hu.ne'.symm
  rw [loss_zero] at H; linarith
lemma finite_equalize (w:Dist) (B:Set ℕ) (s:Finset ℕ) {n:ℕ} (hn:0<n)
    (hs:s.card≤n) (hsupp:∀ i∉s,mask w.p B i=0) {t:ℝ} (ht:0<t) (ha:0<mass w.p B) :
    groupLoss w B t≤(n:ℝ)*loss t (mass w.p B/n) := by
  let a:=mass w.p B
  let u:=a/n
  have hu:0<u:=by dsimp [u]; positivity
  have hnR : 0<(n:ℝ):=by exact_mod_cast hn
  have hsR:(s.card:ℝ)≤n:=by exact_mod_cast hs
  have hsum : ∑ i∈s,mask w.p B i=a := (tsum_eq_sum hsupp).symm
  have hsum' : groupLoss w B t=∑ i∈s,loss t (mask w.p B i) := tsum_eq_sum (fun i hi=>by rw [hsupp i hi,loss_zero])
  have H : ∑ i∈s,loss t (mask w.p B i)≤∑ i∈s,(loss t u-lossSlope t u*u+lossSlope t u*mask w.p B i) := by
    apply sum_le_sum; intro i hi; linarith [loss_tangent ht hu (mask_nonneg w.nonneg B i)]
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum,hsum] at H
  rw [hsum']
  have H2:=mul_le_mul_of_nonneg_right hsR (tangent_intercept_pos ht hu).le
  have heu : (n:ℝ)*u=a:=by dsimp [u]; field_simp
  change _≤(n:ℝ)*loss t u
  have heq : (n:ℝ)*(loss t u-lossSlope t u*u)+lossSlope t u*a=(n:ℝ)*loss t u:=by rw [←heu]; ring
  linarith
lemma finite_equalize_strict (w:Dist) (B:Set ℕ) (s:Finset ℕ) {n:ℕ} (hn:0<n)
    (hs:s.card≤n) (hsupp:∀ i∉s,mask w.p B i=0) {t:ℝ} (ht:0<t) (ha:0<mass w.p B)
    (hbad:s.card<n ∨ ∃ i∈s,mask w.p B i≠mass w.p B/n) :
    groupLoss w B t<(n:ℝ)*loss t (mass w.p B/n) := by
  let a:=mass w.p B
  let u:=a/n
  have hu:0<u:=by dsimp [u]; positivity
  have hnR : 0<(n:ℝ):=by exact_mod_cast hn
  have hsR:(s.card:ℝ)≤n:=by exact_mod_cast hs
  have hsum : ∑ i∈s,mask w.p B i=a := (tsum_eq_sum hsupp).symm
  have hsum' : groupLoss w B t=∑ i∈s,loss t (mask w.p B i) := tsum_eq_sum (fun i hi=>by rw [hsupp i hi,loss_zero])
  have htang : ∀ i∈s,loss t (mask w.p B i)≤loss t u-lossSlope t u*u+lossSlope t u*mask w.p B i := by
    intro i hi; linarith [loss_tangent ht hu (mask_nonneg w.nonneg B i)]
  have heu : (n:ℝ)*u=a:=by dsimp [u]; field_simp
  have H2:=mul_le_mul_of_nonneg_right hsR (tangent_intercept_pos ht hu).le
  rw [hsum']; change _<(n:ℝ)*loss t u
  have heq : (n:ℝ)*(loss t u-lossSlope t u*u)+lossSlope t u*a=(n:ℝ)*loss t u:=by rw [←heu]; ring
  rcases hbad with h|⟨i,hi,hne⟩
  · have H:=sum_le_sum htang
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum,hsum] at H
    have H3:=mul_lt_mul_of_pos_right (show (s.card:ℝ)<n by exact_mod_cast h) (tangent_intercept_pos ht hu)
    linarith
  · have H:=sum_lt_sum htang ⟨i,hi,by linarith [loss_tangent_strict ht hu (mask_nonneg w.nonneg B i) hne]⟩
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum,hsum] at H
    linarith
end PairSampling
