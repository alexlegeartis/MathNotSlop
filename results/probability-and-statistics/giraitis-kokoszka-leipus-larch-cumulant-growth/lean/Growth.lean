import Selected
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.PSeries
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FieldSimp
namespace Larch
noncomputable section
open scoped BigOperators
open Finset Filter
def powerWeights (d c : ℝ) (j : ℕ) : ℝ := c*((j:ℝ)+1)^(d-1)
lemma powerWeights_pos {d c : ℝ} (hc : 0<c) (j : ℕ) : 0<powerWeights d c j := by
  unfold powerWeights; positivity
@[simp] lemma powerWeights_zero (d c : ℝ) : powerWeights d c 0=c := by simp [powerWeights]
lemma powerWeights_sq_summable {d c : ℝ} (hd : d<1/2) :
    Summable (fun j : ℕ=>powerWeights d c j ^ (2:ℕ)) := by
  have H := (Real.summable_nat_rpow.mpr (show 2*d-2< -1 by linarith)).comp_injective (i:=fun j : ℕ=>j+1) (by intro a b he; change a+1=b+1 at he; omega)
  have H1 := H.mul_left (c^2)
  apply H1.congr
  intro j
  simp only [Function.comp_apply,Nat.cast_add,Nat.cast_one,powerWeights,mul_pow]
  have E : (((j:ℝ)+1)^(d-1))^(2:ℕ)=((j:ℝ)+1)^(2*d-2) := by
    rw [←Real.rpow_natCast,←Real.rpow_mul (by positivity)]
    congr 1
    push_cast
    ring
  rw [E]

def lagConst (d c : ℝ) : ℝ := c^2*(2:ℝ)^(d-1)
lemma lagConst_pos {d c : ℝ} (hc : 0<c) : 0<lagConst d c := by unfold lagConst; positivity
lemma lagSum_growth {d c : ℝ} (hd : d<1/2) (hc : 0<c) {N u : ℕ} (hN : 0<N) (hu : u≤N) :
    lagConst d c*(N:ℝ)^(2*d-1)≤lagSum (powerWeights d c) N u := by
  have hN' : (0:ℝ)<N := by exact_mod_cast hN
  have hc' : 0≤c := hc.le
  have hA (i : Fin N) : c*(N:ℝ)^(d-1)≤powerWeights d c i.val := by
    unfold powerWeights
    apply mul_le_mul_of_nonneg_left _ hc.le
    apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by linarith)
    exact_mod_cast (show i.val+1≤N from i.isLt)
  have hB (i : Fin N) : c*(2*(N:ℝ))^(d-1)≤powerWeights d c (u+i.val) := by
    unfold powerWeights
    apply mul_le_mul_of_nonneg_left _ hc.le
    apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by linarith)
    exact_mod_cast (show u+i.val+1≤2*N by omega)
  have hs : (∑ _i : Fin N,(c*(N:ℝ)^(d-1))*(c*(2*(N:ℝ))^(d-1))) ≤ lagSum (powerWeights d c) N u := by
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul (hA i) (hB i) (by positivity) (powerWeights_pos hc _).le
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  convert hs using 1
  unfold lagConst
  rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) hN'.le]
  have H : (N:ℝ)^(2*d-1)=(N:ℝ)^(d-1)*(N:ℝ)^(d-1)*(N:ℝ) := by
    rw [show 2*d-1=(d-1)+(d-1)+1 by ring,Real.rpow_add hN',Real.rpow_add hN',Real.rpow_one]
  rw [H]; ring

/-- Fixed h=1 cumulants, all pairs from [-N,N]. -/
def fullSum (C : ℤ→ℤ→ℝ) (N : ℕ) : ℝ :=
  ∑ r∈Icc (-(N:ℤ)) (N:ℤ), ∑ s∈Icc (-(N:ℤ)) (N:ℤ), |C r s|
def distinctRS (r s : ℤ) : Prop := r≠0∧r≠1∧s≠0∧s≠1∧r≠s
def strictSum (C : ℤ→ℤ→ℝ) (N : ℕ) : ℝ := by
  classical
  exact ∑ r∈Icc (-(N:ℤ)) (N:ℤ), ∑ s∈Icc (-(N:ℤ)) (N:ℤ), if distinctRS r s then |C r s| else 0
lemma strictSum_le_full (C : ℤ→ℤ→ℝ) (N : ℕ) : strictSum C N≤fullSum C N := by
  classical
  unfold strictSum fullSum
  apply Finset.sum_le_sum
  intro r _
  apply Finset.sum_le_sum
  intro s _
  split_ifs <;> simp
lemma weighted_point_lower {d c : ℝ} (hd : d<1/2) (hc : 0<c) {N r s : ℕ}
    (hN : 0<N) (hr : r≤N) (hs : s≤N) {x : ℝ}
    (H : 4*(powerWeights d c 0)^2*lagSum (powerWeights d c) N r*lagSum (powerWeights d c) N s≤x) :
    4*c^2*(lagConst d c*(N:ℝ)^(2*d-1))^2≤x := by
  have Hr := lagSum_growth hd hc hN hr
  have Hs := lagSum_growth hd hc hN hs
  rw [powerWeights_zero] at H
  apply le_trans _ H
  have hL : 0≤lagConst d c*(N:ℝ)^(2*d-1) := by have := lagConst_pos (d:=d) hc; positivity
  calc
    _ = 4*c^2*(lagConst d c*(N:ℝ)^(2*d-1))*(lagConst d c*(N:ℝ)^(2*d-1)) := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left Hr (by positivity)) Hs hL
      (mul_nonneg (by positivity) (hL.trans Hr))

lemma sum_rectangle_lower (C : ℤ→ℤ→ℝ) {N M : ℕ} (hM : 0<M) (h3 : 3*M≤N) (K : ℝ) (hK : 0≤K)
    (H : ∀ r s : ℕ, M < r → r ≤ 2*M → 2*M < s → s ≤ 3*M → K ≤ C r s) :
    (M:ℝ)^2*K≤strictSum C N := by
  classical
  let R : Finset ℤ := (univ : Finset (Fin M)).image (fun i=>(M:ℤ)+(i.val:ℤ)+1)
  let S : Finset ℤ := (univ : Finset (Fin M)).image (fun i=>(2*M:ℕ)+(i.val:ℤ)+1)
  have hR : R.card=M := by
    dsimp [R]; rw [Finset.card_image_of_injective]; simp
    intro i j he; apply Fin.ext
    change (M:ℤ)+(i.val:ℤ)+1=(M:ℤ)+(j.val:ℤ)+1 at he
    omega
  have hS : S.card=M := by
    dsimp [S]; rw [Finset.card_image_of_injective]; simp
    intro i j he; apply Fin.ext
    change ((2*M:ℕ):ℤ)+(i.val:ℤ)+1=((2*M:ℕ):ℤ)+(j.val:ℤ)+1 at he
    omega
  have rrange (r : ℤ) (hr : r∈R) : ∃ t : ℕ, r=t ∧ M<t ∧ t≤2*M := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hr
    refine ⟨M+i.val+1,by push_cast; ring,by omega,?_⟩
    have := i.isLt; omega
  have srange (s : ℤ) (hs : s∈S) : ∃ t : ℕ,s=t ∧ 2*M<t ∧ t≤3*M := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hs
    refine ⟨2*M+i.val+1,by push_cast; ring,by omega,?_⟩
    have := i.isLt; omega
  have hRsub : R⊆Icc (-(N:ℤ)) (N:ℤ) := by
    intro r hr
    obtain ⟨t,rfl,ht,ht'⟩ := rrange r hr
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have hSsub : S⊆Icc (-(N:ℤ)) (N:ℤ) := by
    intro s hs
    obtain ⟨t,rfl,ht,ht'⟩ := srange s hs
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  calc
    (M:ℝ)^2*K = ∑ _r∈R,∑ _s∈S,K := by simp [hR,hS]; ring
    _ ≤ ∑ r∈R,∑ s∈S,if distinctRS r s then |C r s| else 0 := by
      apply Finset.sum_le_sum
      intro r hr
      apply Finset.sum_le_sum
      intro s hs
      obtain ⟨rr,rfl,hr1,hr2⟩ := rrange r hr
      obtain ⟨ss,rfl,hs1,hs2⟩ := srange s hs
      have hD : distinctRS (rr:ℤ) (ss:ℤ) := by unfold distinctRS; omega
      rw [if_pos hD]
      exact (H rr ss hr1 hr2 hs1 hs2).trans (le_abs_self _)
    _ ≤ strictSum C N := by
      unfold strictSum
      apply le_trans (Finset.sum_le_sum fun r _ =>
        Finset.sum_le_sum_of_subset_of_nonneg hSsub (fun s _ _=>by split_ifs <;> positivity))
      apply Finset.sum_le_sum_of_subset_of_nonneg hRsub
      intro r _ _
      exact Finset.sum_nonneg fun s _=>by split_ifs <;> positivity

def lowerConst (d c : ℝ) := c^2*(lagConst d c)^2/16
lemma lowerConst_pos {d c : ℝ} (hc : 0<c) : 0<lowerConst d c := by
  unfold lowerConst; have := lagConst_pos (d:=d) hc; positivity
theorem growth_lower (C : ℤ→ℤ→ℝ) {d c : ℝ} (hd : d<1/2) (hc : 0<c)
    (H : ∀ (M r s : ℕ), 1<r→1<s→
      4*(powerWeights d c 0)^2*lagSum (powerWeights d c) M r*lagSum (powerWeights d c) M s≤C r s)
    (N : ℕ) (hN : 8≤N) :
    lowerConst d c*(N:ℝ)^(4*d)≤strictSum C N := by
  let M := N/4
  have hM : 0<M := by omega
  have h3 : 3*M≤N := by omega
  have hMR : (N:ℝ)/8≤(M:ℝ) := by
    have h : N≤8*M := by omega
    exact (div_le_iff₀ (by norm_num)).2 (by rw [mul_comm]; exact_mod_cast h)
  let K := 4*c^2*(lagConst d c*(N:ℝ)^(2*d-1))^2
  have HK : 0≤K := by positivity
  have L := sum_rectangle_lower C hM h3 K HK (fun r s hr hr' hs hs'=>
    weighted_point_lower hd hc (by omega) (by omega) (by omega) (H N r s (by omega) (by omega)))
  apply le_trans _ L
  have HN : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  calc
    _ = ((N:ℝ)/8)^2*K := by
      unfold lowerConst K
      rw [show 4*d=(2*d-1)+(2*d-1)+2 by ring,Real.rpow_add HN,Real.rpow_add HN]
      norm_num [pow_two,Real.rpow_natCast]
      ring
    _ ≤ _ := by gcongr

/-- Contradiction to any eventual O(N^(2d)) bound already at fixed h=1. -/
theorem not_growth_small (C : ℤ→ℤ→ℝ) {d c : ℝ} (hd : 0<d) (hd' : d<1/2) (hc : 0<c)
    (H : ∀ (M r s : ℕ), 1<r→1<s→
      4*(powerWeights d c 0)^2*lagSum (powerWeights d c) M r*lagSum (powerWeights d c) M s≤C r s) :
    ¬∃ A : ℝ,∃ N0 : ℕ,∀ N : ℕ,N0≤N→fullSum C N≤A*(N:ℝ)^(2*d) := by
  rintro ⟨A,N0,hA⟩
  have hc0 := lowerConst_pos (d:=d) hc
  have HT : Tendsto (fun n : ℕ=>(n:ℝ)^(2*d)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0<2*d)).comp tendsto_natCast_atTop_atTop
  obtain ⟨N1,hN1⟩ := (tendsto_atTop_atTop.mp HT) (A/lowerConst d c+1)
  let N := max (max N0 8) N1
  have hN : 8≤N := by dsimp [N]; omega
  have hN' : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have Hl := (growth_lower C hd' hc H N hN).trans (strictSum_le_full C N)
  have Hu := hA N (by dsimp [N]; omega)
  have HH := Hl.trans Hu
  rw [show 4*d=2*d+2*d by ring,Real.rpow_add hN'] at HH
  have hp := Real.rpow_pos_of_pos hN' (2*d)
  have HI : lowerConst d c*(N:ℝ)^(2*d)≤A := by
    apply le_of_mul_le_mul_right _ hp
    simpa [mul_assoc] using HH
  have HJ := hN1 N (by dsimp [N]; omega)
  have H'' : (N:ℝ)^(2*d) ≤ A/lowerConst d c := by
    apply (le_div_iff₀ hc0).2
    rw [mul_comm]; exact HI
  linarith
end
end Larch
#print axioms Larch.powerWeights_sq_summable
#print axioms Larch.growth_lower
#print axioms Larch.not_growth_small
