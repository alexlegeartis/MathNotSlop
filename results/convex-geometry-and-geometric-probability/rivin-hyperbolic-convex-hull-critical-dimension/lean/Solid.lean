import Geometry

namespace RH
open Finset
open scoped BigOperators

lemma dotV_symm {m:ℕ} (a b:V m) : dotV a b=dotV b a:=by
  unfold dotV
  apply Finset.sum_congr rfl
  intro i hi
  ring
lemma dot_symm {m:ℕ} (a b:X m) : dot a b=dot b a:=by
  simp only [dot,dotV_symm]
lemma dot_zero_right {m:ℕ} (w:X m) : dot w 0=0:=by simp [dot,dotV]
lemma sdV_expand {m:ℕ} (a b:V m) : sq (a-b)=sq a-2*dotV a b+sq b:=by
  unfold sq dotV
  have E:∀ i:Fin m,((a-b) i)^2=(a i)^2-(2*(a i*b i))+(b i)^2:=by
    intro i; change (a i-b i)^2=_; ring
  simp_rw [E,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.mul_sum]
lemma sd_expand {m:ℕ} (a b:X m) : sd a b=sqX a-2*dot a b+sqX b:=by
  unfold sd sqX dot
  change sq (a.1-b.1)+sq (a.2-b.2)=_
  rw [sdV_expand,sdV_expand]
  ring
lemma sqX_zero {m:ℕ} : sqX (0:X m)=0:=by simp [sqX,sq_zero]
lemma sqX_tang {m:ℕ} (i:Fin m) : sqX (tang i)=1:=by simp [sqX,tang,sq_e,sq_zero]
lemma sqX_normal {m:ℕ} (i:Fin m) : sqX (normal i)=1:=by simp [sqX,normal,sq_e,sq_zero]
def coordSum {m:ℕ} (x:X m) : ℝ := (∑ i,x.1 i)+(∑ i,x.2 i)

lemma dot_weights {m:ℕ} (w x:X m) :
    dot w x=(∑ i,x.1 i*dot w (tang i))+(∑ i,x.2 i*dot w (normal i)):=by
  simp_rw [fun i=>dot_symm w (tang i),dot_tang,fun i=>dot_symm w (normal i),dot_normal]
  unfold dot dotV
  congr 1 <;> apply sum_congr rfl <;> intro i hi <;> ring

/-- All vertical inequalities imply coordinate bounds when the given
    ideal set lies in the coordinate unit cube. -/
theorem horizontal_bound {m:ℕ} {F:Set (V m)}
    (hF:∀ f∈F,∀ i,0≤f i ∧ f i≤1) {p:H m} (hp:p∈hull F) :
    ∀ i,(0≤p.1.1 i ∧ p.1.1 i≤1) ∧ (0≤p.1.2 i ∧ p.1.2 i≤1) := by
  intro i
  have hS:∀ s∈finiteIdeal F,(0≤s.1 i ∧ s.1 i≤1) ∧ (0≤s.2 i ∧ s.2 i≤1) := by
    intro s hs
    rcases hs with ⟨f,hf,rfl⟩|⟨j,rfl⟩
    · exact ⟨hF f hf i,by simp [base]⟩
    · refine ⟨by simp [normal],?_⟩
      change 0≤e j i ∧ e j i≤1
      unfold e
      split <;> norm_num
  have H1:=hp.2.1 (tang i) 1 (by intro s hs; rw [dot_tang]; exact (hS s hs).1.2)
  have H2:=hp.2.1 (-(tang i)) 0 (by intro s hs; rw [dot_neg_left,dot_tang]; linarith [(hS s hs).1.1])
  have H3:=hp.2.1 (normal i) 1 (by intro s hs; rw [dot_normal]; exact (hS s hs).2.2)
  have H4:=hp.2.1 (-(normal i)) 0 (by intro s hs; rw [dot_neg_left,dot_normal]; linarith [(hS s hs).2.1])
  rw [dot_tang] at H1
  rw [dot_neg_left,dot_tang] at H2
  rw [dot_normal] at H3
  rw [dot_neg_left,dot_normal] at H4
  exact ⟨⟨by linarith,H1⟩,⟨by linarith,H3⟩⟩

/-- If the finite ideal set contains zero and the coordinate bases,
    every horizontal point in the standard simplex above height one
    lies in the exact intersection of hyperbolic halfspaces. The
    hemisphere inequality is the variance identity for a convex
    combination of these vertices. -/
theorem solid_simplex {m:ℕ} {F:Set (V m)} (h0:(0:V m)∈F) (he:∀ i,e i∈F)
    {p:H m} (hx:∀ i,0≤p.1.1 i) (hz:∀ i,0≤p.1.2 i)
    (hS:coordSum p.1≤1) (ht:1≤p.2) : p∈hull F := by
  have hz0:(0:X m)∈finiteIdeal F:=finiteIdeal_base h0
  have htang:∀ i,tang i∈finiteIdeal F:=fun i=>finiteIdeal_base (he i)
  have hSum:0≤coordSum p.1:=add_nonneg (sum_nonneg (fun i _=>hx i)) (sum_nonneg (fun i _=>hz i))
  refine ⟨by linarith,?_,?_⟩
  · intro w b H
    have H0:0≤b:=by simpa [dot_zero_right] using H 0 hz0
    rw [dot_weights]
    have H1:(∑ i,p.1.1 i*dot w (tang i))≤∑ i,p.1.1 i*b:=
      sum_le_sum (fun i _=>mul_le_mul_of_nonneg_left (H _ (htang i)) (hx i))
    have H2:(∑ i,p.1.2 i*dot w (normal i))≤∑ i,p.1.2 i*b:=
      sum_le_sum (fun i _=>mul_le_mul_of_nonneg_left (H _ (finiteIdeal_normal F i)) (hz i))
    rw [←sum_mul] at H1 H2
    have H3:=mul_le_mul_of_nonneg_right hS H0
    unfold coordSum at H3
    nlinarith
  · intro c r hr H
    have H0:r^2≤sqX c:=by
      have hh:=H 0 hz0
      rw [sd_symm,sd_expand,sqX_zero,dot_zero_right] at hh
      linarith
    have H1:∀ i:Fin m,r^2≤1-2*c.1 i+sqX c:=by
      intro i
      simpa [sd_expand,sqX_tang,dot_tang] using H (tang i) (htang i)
    have H2:∀ i:Fin m,r^2≤1-2*c.2 i+sqX c:=by
      intro i
      simpa [sd_expand,sqX_normal,dot_normal] using H (normal i) (finiteIdeal_normal F i)
    have HL:(∑ i,p.1.1 i*(r^2-sqX c))≤∑ i,p.1.1 i*(1-2*c.1 i):=
      sum_le_sum (fun i _=>mul_le_mul_of_nonneg_left (by linarith [H1 i]) (hx i))
    have HR:(∑ i,p.1.2 i*(r^2-sqX c))≤∑ i,p.1.2 i*(1-2*c.2 i):=
      sum_le_sum (fun i _=>mul_le_mul_of_nonneg_left (by linarith [H2 i]) (hz i))
    have E1:∀ i:Fin m,p.1.1 i*(1-2*c.1 i)=p.1.1 i-2*(p.1.1 i*c.1 i):=by intro i; ring
    have E2:∀ i:Fin m,p.1.2 i*(1-2*c.2 i)=p.1.2 i-2*(p.1.2 i*c.2 i):=by intro i; ring
    simp_rw [E1,sum_sub_distrib,←mul_sum] at HL
    simp_rw [E2,sum_sub_distrib,←mul_sum] at HR
    rw [←sum_mul] at HL HR
    have H3:=mul_le_mul_of_nonpos_right hS (sub_nonpos.mpr H0)
    rw [one_mul] at H3
    unfold coordSum at H3 hS
    rw [sd_expand]
    unfold dot dotV
    nlinarith [sqX_nonneg p.1]

end RH
