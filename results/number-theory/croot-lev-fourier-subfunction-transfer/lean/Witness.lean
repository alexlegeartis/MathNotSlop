import Test
import Params
open Finset Complex
namespace CrootLev
noncomputable section

variable {p : ℕ} [NeZero p] [Fact p.Prime]

def outputConstant : ℝ := 1/(16*484*280)

theorem outputConstant_pos : 0<outputConstant := by norm_num [outputConstant]

/-- Literal quantitative assertion of the pinned note on the prime cyclic group. -/
def RateWitness (p : ℕ) [NeZero p] (c : ℝ) : Prop :=
  ∃ f g h : ZMod p→ℝ,
    (∀ x,0≤f x ∧ f x≤1) ∧ (∀ x,0≤g x ∧ g x≤1) ∧
    avg f=1/2 ∧ avg g=1/2 ∧
    (∀ z,‖hat f z-hat g z‖<Real.exp (-Real.sqrt (Real.log p))) ∧
    (∀ x,0≤h x ∧ h x≤f x) ∧ 1/100≤avg h ∧
    ∀ h0 : ZMod p→ℝ,(∀ x,0≤h0 x ∧ h0 x≤g x)→
      ∃ z≠0,c/(Real.log p*Real.log (Real.log p))≤‖hat h z-hat h0 z‖

theorem witness_large (hu : 1000000≤Real.log p) : RateWitness p outputConstant := by
  have hp0 : 0<p:=NeZero.pos p
  have hp : 3≤p:=by
    by_contra! h
    have H : (p:ℝ)≤2:=by exact_mod_cast (show p≤2 by omega)
    have J:=Real.log_le_log (by exact_mod_cast hp0 : 0<(p:ℝ)) H
    have Hlog:=Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    linarith
  let m:=chooseM p
  let n:=chooseN p
  let M:=(2:ℕ)^n
  let K:=n^6
  let L:=p/M
  let r:=p%M
  let Q:=p/K
  have hn4 : 4≤n:=chooseN_ge hu
  have hn : 0<n:=by omega
  have hn' : 0<(n:ℝ):=by exact_mod_cast hn
  have hM : 0<M:=by dsimp [M]; positivity
  have hK : 0<K:=by dsimp [K]; positivity
  have hp' : 0<(p:ℝ):=by exact_mod_cast hp0
  have hBig : 1000*M*M*K≤p:=by
    have H:=chooseN_big hp0 hu
    change 1000*(2^n)*(2^n)*n^6≤p
    change 1000*2^(2*n)*n^6≤p at H
    rw [two_mul,pow_add] at H
    convert H using 1 <;> ring
  have hMM : M*M≤p:=by
    apply le_trans _ hBig
    have HK : 1≤K := hK
    nlinarith [Nat.mul_le_mul_left (1000*M*M) HK]
  have hKp : K≤p:=by
    apply le_trans _ hBig
    have HM : 1≤M:=hM
    nlinarith [Nat.mul_le_mul (show 1≤1000*M*M by nlinarith) (le_refl K)]
  have hL : M≤L:=(Nat.le_div_iff_mul_le hM).mpr (by simpa [mul_comm] using hMM)
  have hL0 : 0<L:=hM.trans_le hL
  have hQ : 0<Q:=Nat.div_pos hKp hK
  have hr : r<M:=Nat.mod_lt p hM
  have hrL : r<L:=hr.trans_le hL
  have hpEq : p=M*L+r:=(Nat.div_add_mod p M).symm
  have hML : M*L≤p:=by omega
  have hfill : p≤2*(M*L):=by
    have H : M≤M*L:=by nth_rw 1 [←mul_one M]; exact Nat.mul_le_mul_left M hL0
    omega
  have hPQ : p≤2*K*Q:=by
    have H : p=K*Q+p%K:=(Nat.div_add_mod p K).symm
    have Hrem:=Nat.mod_lt p hK
    have HKQ : K≤K*Q:=by nth_rw 1 [←mul_one K]; exact Nat.mul_le_mul_left K hQ
    nlinarith
  let B:=4+2*Real.log (K:ℝ)
  let a:=1/(8*(n:ℝ)^2)
  have hB : 0<B:=by dsimp [B]; linarith [Real.log_natCast_nonneg K]
  have ha : 0<a:=by dsimp [a]; positivity
  have hQp : 6*(Q:ℝ)/p≤6/(n:ℝ)^6:=by
    have H : Q*K≤p:=Nat.div_mul_le_self p K
    have H' : (Q:ℝ)*(n:ℝ)^6≤p:=by exact_mod_cast H
    apply (div_le_div_iff₀ hp' (by positivity)).mpr
    nlinarith
  have hMp : 4*(2:ℝ)^(2*n)/p≤1/(n:ℝ)^6:=by
    have H : 1000*(2:ℝ)^(2*n)*(n:ℝ)^6≤p:=by exact_mod_cast chooseN_big hp0 hu
    apply (div_le_div_iff₀ hp' (by positivity)).mpr
    nlinarith [show 0≤(2:ℝ)^(2*n)*(n:ℝ)^6 by positivity]
  have Herr : 6*(Q:ℝ)/p+4*(2:ℝ)^(2*n)/p≤a:=by
    apply (add_le_add hQp hMp).trans
    dsimp [a]
    rw [←add_div]
    have Hn4 : (4:ℝ)≤n:=by exact_mod_cast hn4
    have Hn4' : 56≤(n:ℝ)^4:=by
      have H : (4:ℝ)^4≤(n:ℝ)^4:=by gcongr
      norm_num at H; linarith
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have H:=mul_le_mul_of_nonneg_right Hn4' (sq_nonneg (n:ℝ))
    nlinarith
  have hcorr := block_corr_lower (p:=p) (chooseM_even p) hML hfill
  have hm := block_mass_lower (p:=p) (chooseM_even p) hML hfill
  have hclose : ∀ z:ZMod p, ‖hat (blockParity n L) z‖<Real.exp (-Real.sqrt (Real.log p)) := by
    intro z
    have E : n=2*(m+1):=by dsimp [n,chooseN,m]; omega
    have H : 2^(2*(m+1))*L≤p:=by rw [←E]; exact hML
    have H' := block_hat_bound H z
    rw [←E] at H'
    exact H'.trans_lt (chooseN_close hu)
  have HTmean := smoothed_mean (p:=p) hp n Q
  have HTl1 := smoothed_spectral_l1 hp hn hK hQ hPQ
  have HTerr := smoothed_block_error hp hn hL0 hQ hpEq hr hrL
  have htotal : a≤ avg (fun x=>blockParity (p:=p) n L x*posPart (blockRaw n L x))-
      avg (fun x=>|smoothedTest p n Q x-blockRaw n L x|) := by
    have H : 2*a≤avg (fun x=>blockParity (p:=p) n L x*posPart (blockRaw n L x)):=by
      have E : 2*a=1/(4*(n:ℝ)^2):=by dsimp [a]; ring
      rw [E]; exact hcorr
    linarith [HTerr.trans Herr]
  obtain ⟨f,g,h,hf,hg,hfm,hgm,hfg,hh,hhm,hsep⟩:=assemble_mask
    (P:=blockParity n L) (R:=blockRaw n L) (T:=smoothedTest p n Q)
    (blockParity_bound n L) (blockParity_mean hn hML) HTmean ha hB hclose htotal HTl1 hm
  refine ⟨f,g,h,hf,hg,hfm,hgm,hfg,hh,hhm,?_⟩
  intro h0 hh0
  obtain ⟨z,hz,hbound⟩:=hsep h0 hh0
  refine ⟨z,hz,?_⟩
  apply le_trans _ hbound
  have Hsq : (n:ℝ)^2≤484*Real.log p:=chooseN_sq_bound hu
  have Hlog : B≤280*Real.log (Real.log p):=by
    dsimp [B,K]; push_cast
    exact chooseN_log_bound hu
  have Hu : 0<Real.log p:=by linarith
  have Huu : 0<Real.log (Real.log p):=by linarith [log_log_ge_one hu]
  have E : a/(2*B)=1/(16*(n:ℝ)^2*B):=by dsimp [a]; ring
  rw [E,outputConstant]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have H := mul_le_mul Hsq Hlog hB.le (by positivity : 0≤484*Real.log p)
  nlinarith

end
end CrootLev
