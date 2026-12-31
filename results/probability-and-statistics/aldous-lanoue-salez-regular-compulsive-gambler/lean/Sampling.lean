import BlockTransfer
import FairWord
import Mean
import Mathlib.Data.Fintype.Sigma
open Finset Filter Topology
open scoped BigOperators
namespace ALS
variable {m : ℕ}

noncomputable def goodEquiv (n : ℕ) : {e:Pick m (n+1) // avoid e} ≃ Pick m n where
  toFun e := ⟨fun i=>((e.val i).1,⟨(e.val i).2.val-1,by
    have := (e.val i).2.isLt
    have := e.property i
    omega⟩),by
      intro i j h
      apply e.val.injective
      apply Prod.ext
      · exact congrArg (fun x:Bool×Fin n=>x.1) h
      · apply Fin.ext
        have h1:=congrArg (fun x:Bool×Fin n=>x.2.val) h
        have h2:=e.property i
        have h3:=e.property j
        dsimp at h1
        omega⟩
  invFun e := ⟨⟨fun i=>((e i).1,(e i).2.succ),by
    intro i j h
    apply e.injective
    apply Prod.ext
    · exact congrArg (fun x:Bool×Fin (n+1)=>x.1) h
    · apply Fin.ext
      have hh := congrArg (fun x:Bool×Fin (n+1)=>x.2.val) h
      dsimp at hh; omega⟩,by intro i; change (e i).2.succ.val≠0; simp⟩
  left_inv e := by
    apply Subtype.ext
    apply Function.Embedding.ext
    intro i
    apply Prod.ext
    · rfl
    · apply Fin.ext
      have := e.property i
      change (e.val i).2.val-1+1=(e.val i).2.val
      omega
  right_inv e := by
    apply Function.Embedding.ext
    intro i
    apply Prod.ext
    · rfl
    · apply Fin.ext
      change (e i).2.val+1-1=(e i).2.val
      omega

theorem good_word (n : ℕ) (e : {e:Pick m (n+1) // avoid e}) :
    pickWord (goodEquiv n e)=pickWord e.val := rfl

def fibre_word (w : Fin m→Bool) (n : ℕ) :
    {e:Pick m n // pickWord e=w} ≃ Fibres.Match w n where
  toFun e := ⟨e,fun i=>congrFun e.property i⟩
  invFun e := ⟨e,funext e.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def wordWeight (w : Fin m→Bool) (n : ℕ) : ℝ :=
  (n.descFactorial (Fintype.card (Fibres.Pos w false)):ℝ) *
    (n.descFactorial (Fintype.card (Fibres.Pos w true)):ℝ) / ((2*(n+1)).descFactorial m:ℝ)

theorem weight_marginal (n : ℕ) (f : (Fin m→Bool)→ℝ) :
    (∑ e : Pick m (n+1), if avoid e then f (pickWord e) else 0)/((2*(n+1)).descFactorial m:ℝ) =
      ∑ w : Fin m→Bool, wordWeight w n*f w := by
  classical
  have he : (∑ e : Pick m (n+1), if avoid e then f (pickWord e) else 0)=
      ∑ e : {e:Pick m (n+1) // avoid e}, f (pickWord e.val) := by
    rw [Finset.sum_ite,Finset.sum_const_zero,add_zero]
    exact Finset.sum_subtype _ (by simp) _
  rw [he]
  have hgood : (∑ e : {e:Pick m (n+1) // avoid e}, f (pickWord e.val))=
      ∑ e : Pick m n, f (pickWord e) := Fintype.sum_equiv (goodEquiv n) _ _ (by intro e; rfl)
  rw [hgood]
  have hs : (∑ e : Pick m n,f (pickWord e))=
      ∑ w : Fin m→Bool,∑ e:{e:Pick m n // pickWord e=w},f w := by
    let g : (Σ w : Fin m→Bool, {e:Pick m n // pickWord e=w})→ℝ := fun x=>f x.1
    rw [← Fintype.sum_sigma g]
    exact Fintype.sum_equiv (Equiv.sigmaFiberEquiv (pickWord (m:=m) (r:=n))).symm _ g (by intro e; rfl)
  rw [hs,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro w hw
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_congr (fibre_word w n),Fibres.count]
  unfold wordWeight
  push_cast
  ring

theorem pos_card (w : Fin m→Bool) :
    Fintype.card (Fibres.Pos w false)+Fintype.card (Fibres.Pos w true)=m := by
  classical
  have h := Fintype.card_congr (Equiv.sigmaFiberEquiv w)
  rw [Fintype.card_sigma,Fintype.sum_bool,Fintype.card_fin] at h
  simpa only [Fibres.Pos,add_comm] using h

theorem scaledShift (d c k : ℕ) (hd : 0<d) :
    Tendsto (fun n : ℕ => ((d*n+c).descFactorial k:ℝ)/(n:ℝ)^k) atTop (𝓝 ((d:ℝ)^k)) := by
  induction k with
  | zero => simp [Nat.descFactorial,tendsto_const_nhds]
  | succ k ih =>
    have h : Tendsto (fun n:ℕ=>(d:ℝ)+((c:ℝ)-k)/n) atTop (𝓝 (d:ℝ)) := by
      simpa using (tendsto_const_nhds (x:=(d:ℝ))).add
        (tendsto_const_div_atTop_nhds_zero_nat ((c:ℝ)-k))
    rw [pow_succ (d:ℝ),mul_comm]
    apply (h.mul ih).congr'
    filter_upwards [eventually_ge_atTop (k+1)] with n hn
    have hkn : k≤d*n+c := le_trans (by omega : k≤n) (by
      have := Nat.le_mul_of_pos_left n hd
      omega)
    have hn' : (n:ℝ)≠0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_sub hkn,pow_succ]
    field_simp
    <;> ring

theorem weight_limit (w : Fin m→Bool) :
    Tendsto (wordWeight w) atTop (𝓝 (1/(2:ℝ)^m)) := by
  let i := Fintype.card (Fibres.Pos w false)
  let j := Fintype.card (Fibres.Pos w true)
  have hij : i+j=m := pos_card w
  have h := ((FairWord.scaled 1 i (by decide)).mul (FairWord.scaled 1 j (by decide))).div
    (scaledShift 2 2 m (by decide)) (by simp)
  simp only [one_mul,Nat.cast_one,Nat.cast_ofNat,one_pow] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (n:ℝ)≠0 := Nat.cast_ne_zero.mpr (by omega)
  change _ = wordWeight w n
  unfold wordWeight
  change _=(n.descFactorial i:ℝ)*(n.descFactorial j:ℝ)/((2*(n+1)).descFactorial m:ℝ)
  change (n.descFactorial i:ℝ)/(n:ℝ)^i*((n.descFactorial j:ℝ)/(n:ℝ)^j)/(((2*n+2).descFactorial m:ℝ)/(n:ℝ)^m)=_
  rw [← hij,pow_add,div_mul_div_comm,div_div_div_cancel_right₀ (mul_ne_zero (pow_ne_zero i hn') (pow_ne_zero j hn'))]
  congr 2

noncomputable def prefixLower (N n : ℕ) : ℝ :=
  letI : NeZero (N+16) := ⟨by omega⟩
  (∑ e : Pick (N+16) (n+1), if avoid e then wordLower N (pickWord e) else 0)/
    ((2*(n+1)).descFactorial (N+16):ℝ)

theorem sampling_limit (N : ℕ) : Tendsto (prefixLower N) atTop (𝓝 (totalMean N)) := by
  letI : NeZero (N+16) := ⟨by omega⟩
  have h := tendsto_finsetSum (univ : Finset (Fin (N+16)→Bool))
    (fun w _=> (weight_limit w).mul (tendsto_const_nhds (x:=wordLower N w)))
  rw [← avg_wordLower]
  apply (show Tendsto (fun n=>∑ w : Fin (N+16)→Bool,wordWeight w n*wordLower N w)
    atTop (𝓝 (avgWord (fun w=>wordLower N w))) from h).congr
  intro n
  unfold prefixLower
  exact (weight_marginal n (wordLower N)).symm

end ALS
