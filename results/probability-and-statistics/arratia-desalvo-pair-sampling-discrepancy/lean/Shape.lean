import Compare
import ScalarFormula

noncomputable section
open Filter Set Finset
open scoped BigOperators Topology
namespace PairSampling

def shapeP (n:ℕ) (r:ℝ) (i:ℕ) : ℝ := if i=0 then r/(r+n) else if i≤n then 1/(r+n) else 0
lemma shapeP_sum (n:ℕ) {r:ℝ} (hr:0<r) : (∑ i∈Finset.range (n+1),shapeP n r i)=1 := by
  rw [sum_range_succ']
  have he : ∑ i∈Finset.range n,shapeP n r (i+1)=(n:ℝ)*(1/(r+n)) := by
    calc
      _=∑ _i∈Finset.range n,(1/(r+n)):=by apply sum_congr rfl; intro i hi; simp [shapeP,show i+1≤n by have := Finset.mem_range.mp hi; omega]
      _=_:=by simp
  rw [he]; simp [shapeP]; field_simp [show r+(n:ℝ)≠0 by positivity] <;> ring
def shapeDist (n:ℕ) (r:ℝ) (hr:0<r) : Dist where
  p:=shapeP n r
  nonneg:=by intro i; unfold shapeP; split_ifs <;> positivity
  total:=by
    have H : HasSum (shapeP n r) (∑ i∈Finset.range (n+1),shapeP n r i) := hasSum_sum_of_ne_finset_zero (s:=Finset.range (n+1)) (f:=shapeP n r) (fun i hi=>by
      have H':n < i:=by simpa [not_lt] using hi
      simp [shapeP,show i≠0 by omega,not_le.mpr H'])
    rw [shapeP_sum n hr] at H; exact H
lemma shapeSqTotal (n:ℕ) {r:ℝ} (hr:0<r) : sqTotal (shapeDist n r hr)=(r^2+n)/(r+n)^2 := by
  unfold sqTotal; change (∑'i,shapeP n r i^2)=_
  rw [tsum_eq_sum (s:=Finset.range (n+1)) (fun i hi=>by
    have H':n < i:=by simpa [not_lt] using hi
    simp [shapeP,show i≠0 by omega,not_le.mpr H']),sum_range_succ']
  have he : ∑ i∈Finset.range n,shapeP n r (i+1)^2=(n:ℝ)*(1/(r+n))^2 := by
    calc
      _ = ∑ _i∈Finset.range n,(1/(r+n))^2 := by apply sum_congr rfl; intro i hi; simp [shapeP,show i+1≤n by have := Finset.mem_range.mp hi; omega]
      _ = _ := by simp
  rw [he]; simp [shapeP]; field_simp [show r+(n:ℝ)≠0 by positivity] <;> ring
lemma shapeWeight (n:ℕ) {r:ℝ} (hr:0<r) (i:ℕ) :
    (squareDist (shapeDist n r hr)).p i=if i=0 then r^2/(r^2+n) else if i≤n then 1/(r^2+n) else 0 := by
  change (shapeP n r i)^2/sqTotal (shapeDist n r hr)=_
  rw [shapeSqTotal n hr]; unfold shapeP; split_ifs <;> field_simp [show r+(n:ℝ)≠0 by positivity,show r^2+(n:ℝ)≠0 by positivity] <;> ring
lemma shape_b (n:ℕ) {r:ℝ} (hr:0<r) : mass (squareDist (shapeDist n r hr)).p {0}=r^2/(r^2+n) := by rw [mass_singleton,shapeWeight n hr]; simp
lemma shape_a (n:ℕ) {r:ℝ} (hr:0<r) : mass (squareDist (shapeDist n r hr)).p {0}ᶜ=(n:ℝ)/(r^2+n) := by
  have H := mass_total_one (squareDist (shapeDist n r hr)) {0}; rw [shape_b n hr] at H
  have hp:0<r^2+(n:ℝ):=by positivity
  field_simp [hp.ne'] at H ⊢; nlinarith
lemma shape_groupLoss (n:ℕ) {r:ℝ} (hr:0<r) (t:ℝ) :
    groupLoss (squareDist (shapeDist n r hr)) {0}ᶜ t=(n:ℝ)*loss t (1/(r^2+n)) := by
  let w:=squareDist (shapeDist n r hr)
  unfold groupLoss; change (∑' i,loss t (mask w.p {0}ᶜ i))=_
  rw [tsum_eq_sum (s:=Finset.range (n+1)) (fun i hi=>by
    have H':n < i:=by simpa [not_lt] using hi
    simp [mask,w,shapeWeight n hr,show i≠0 by omega,not_le.mpr H']),sum_range_succ']
  have he : ∑ i∈Finset.range n,loss t (mask w.p {0}ᶜ (i+1)) = (n:ℝ)*loss t (1/(r^2+n)) := by
    calc
      _ = ∑ _i∈Finset.range n,loss t (1/(r^2+n)) := by
        apply sum_congr rfl; intro i hi; simp [mask,w,shapeWeight n hr,show i+1≤n by have := Finset.mem_range.mp hi; omega]
      _=_:=by simp
  rw [he]; simp [mask]
lemma shape_r_identity (n:ℕ) (hn:0<n) {r:ℝ} (hr:0<r) :
    Real.sqrt (mass (squareDist (shapeDist n r hr)).p {0})/Real.sqrt (mass (squareDist (shapeDist n r hr)).p {0}ᶜ/n)=r := by
  have hp:0<r^2+(n:ℝ):=by positivity
  have hnR : 0<(n:ℝ):=by exact_mod_cast hn
  rw [shape_b n hr,shape_a n hr,show ((n:ℝ)/(r^2+n))/n=1/(r^2+n) by field_simp [hnR.ne',hp.ne'],Real.sqrt_div (sq_nonneg _),Real.sqrt_sq hr.le,Real.sqrt_div zero_le_one,Real.sqrt_one]
  field_simp [(Real.sqrt_pos.mpr hp).ne']
lemma shape_group_diff (gamma:GammaPrior) (n:ℕ) (hn:0<n) {r:ℝ} (hr:0<r) {y:Dist}
    (spec:RaceSpec (squareDist (shapeDist n r hr)) y) :
    mass (squareDist (shapeDist n r hr)).p {0}-mass y.p {0}=finiteRaw n r := by
  let w:=squareDist (shapeDist n r hr)
  have hb:0<mass w.p {0}:=by dsimp [w]; rw [shape_b n hr]; positivity
  have hb1:mass w.p {0}<1:=by dsimp [w]; rw [shape_b n hr]; exact (div_lt_one (by positivity)).mpr (lt_add_of_pos_right _ (by exact_mod_cast hn))
  have HA (t:ℝ) (ht:0<t) : groupLoss w {0}ᶜ t=(n:ℝ)*loss t (mass w.p {0}ᶜ/n) := by
    dsimp [w]; rw [shape_groupLoss n hr,shape_a n hr,show ((n:ℝ)/(r^2+n))/n=1/(r^2+n) by field_simp [show (n:ℝ)≠0 by exact_mod_cast hn.ne',show r^2+(n:ℝ)≠0 by positivity]]
  have HB (t:ℝ) (ht:0<t) : groupLoss w {0} t=loss t (mass w.p {0}) := by rw [singleton_group_loss,mass_singleton]
  rw [exact_group_win gamma spec {0} hb hb1 n hn HB HA,shape_r_identity n hn hr]
lemma finiteRaw_pos (n:ℕ) (hn:0<n) {r:ℝ} (hr:1<r) : 0<finiteRaw n r := by
  rw [finite_raw_formula n hn (by linarith)]; unfold finitePref; exact mul_pos (by positivity) (moment_pos _ _ (by linarith))
lemma finiteRaw_nonpos (n:ℕ) (hn:0<n) {r:ℝ} (hr:0<r) (hr1:r≤1) : finiteRaw n r≤0 := by
  rw [finite_raw_formula n hn hr]; unfold finitePref
  exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hr1)) (by positivity)) (moment_pos _ _ hr).le
lemma shape_discrepancy (gamma:GammaPrior) (n:ℕ) (hn:0<n) {r:ℝ} (hr:1<r) {y:Dist}
    (spec:RaceSpec (squareDist (shapeDist n r (by linarith))) y) :
    discrepancy (squareDist (shapeDist n r (by linarith))) y=finiteRaw n r := by
  let w := squareDist (shapeDist n r (by linarith))
  have hr0:0<r:=by linarith
  have HD := shape_group_diff gamma n hn hr0 spec
  have hdpos:=finiteRaw_pos n hn hr
  change mass w.p {0}-mass y.p {0}=finiteRaw n r at HD
  have h0:y.p 0<w.p 0:=by rw [mass_singleton,mass_singleton] at HD; linarith
  have hy_zero (i:ℕ) (hi:n < i) : y.p i=0 := spec.1 i (by simp [shapeWeight n hr0,show i≠0 by omega,not_le.mpr hi])
  have yother (i:ℕ) (hi:0 < i) (hin:i≤n) : y.p i=y.p 1 := spec.2.1 i 1 (by simp [shapeWeight n hr0,hi.ne',hin,show 1≤n by omega])
  have wother (i:ℕ) (hi:0 < i) (hin:i≤n) : w.p i=w.p 1 := by dsimp [w]; simp [shapeWeight n hr0,hi.ne',hin,show 1≤n by omega]
  have hsum (p:Dist) (hzero:∀ i,n < i → p.p i=0) (hother:∀ i,0 < i → i≤n → p.p i=p.p 1) : p.p 0+(n:ℝ)*p.p 1=1 := by
    have H := p.total.tsum_eq
    rw [tsum_eq_sum (s:=Finset.range (n+1)) (fun i hi=>hzero i (by simpa [not_lt] using hi)),sum_range_succ'] at H
    have he : ∑ i∈Finset.range n,p.p (i+1)=(n:ℝ)*p.p 1 := by
      calc
        _=∑ _i∈Finset.range n,p.p 1:=by apply sum_congr rfl; intro i hi; exact hother _ (by omega) (by have := Finset.mem_range.mp hi; omega)
        _=_:=by simp
    rw [he] at H; linarith
  have Hw:=hsum w (fun i hi=>by dsimp [w]; simp [shapeWeight n hr0,show i≠0 by omega,not_le.mpr hi]) wother
  have Hy:=hsum y hy_zero yother
  have hnR:0<(n:ℝ):=by exact_mod_cast hn
  have h1:w.p 1<y.p 1:=by
    by_contra! h
    linarith [mul_le_mul_of_nonneg_left h hnR.le]
  have HE : positiveGroup w y={0} := by
    ext i; simp only [positiveGroup,mem_setOf_eq,mem_singleton_iff]
    rcases Nat.eq_zero_or_pos i with h|h
    · subst i; simp [h0]
    · have hne:i≠0:=h.ne'; rw [iff_false_intro hne]
      by_cases hi:i≤n
      · rw [wother i h hi,yother i h hi]; exact ⟨not_lt.mpr h1.le,False.elim⟩
      · have hi':n < i:=by omega
        rw [hy_zero i hi']; dsimp [w]; simp [shapeWeight n hr0,hne,hi]
  change mass w.p (positiveGroup w y)-mass y.p (positiveGroup w y)=_
  rw [HE,HD]
end PairSampling
