import Wiener
import NoFixed
noncomputable section
open scoped lp
open Filter Set
namespace Barnes

abbrev L1 := lp (fun _ : ℕ => ℂ) 1

def Irreducible {X:Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] (T:Op X):Prop :=
  ∀ M:Submodule ℂ X, IsClosed (M:Set X) → (∀ x∈M,T x∈M) → M=⊥∨M=⊤

def RepIrreducible {X:Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] (w:Wiener) (π:w.A→ₐ[ℂ]Op X):Prop :=
  ∀ M:Submodule ℂ X, IsClosed (M:Set X) → (∀ f,∀ x∈M,π f x∈M) → M=⊥∨M=⊤

def ReadPrior : Prop :=
  TopologicalSpace.SeparableSpace L1 ∧ ∃ T:Op L1,T≠0 ∧ Irreducible T ∧ PowerDecay T

lemma irreducible_smul {X:Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {T:Op X}
    (h:Irreducible T) {c:ℂ} (hc:c≠0):Irreducible (c•T):=by
  intro M hm hi
  apply h M hm
  intro x hx
  have H:=M.smul_mem c⁻¹ (hi x hx)
  change c⁻¹ • (c • T x) ∈ M at H
  rwa [smul_smul,inv_mul_cancel₀ hc,one_smul] at H

lemma irreducible_injective {X:Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {T:Op X}
    (h:Irreducible T) (hn:T≠0):Function.Injective T:=by
  let M:=T.ker
  have hc:IsClosed (M:Set X):=T.isClosed_ker
  have hi:∀ x∈M,T x∈M:=by
    intro x hx
    have H:T x=0:=hx
    rw [H]; exact M.zero_mem
  rcases h M hc hi with H|H
  · exact LinearMap.ker_eq_bot.mp H
  · exfalso; apply hn; ext x
    have Hx:x∈M:=by rw [H]; exact Submodule.mem_top
    exact Hx

lemma read_scaled (h:ReadPrior):∃ T:Op L1,T≠0∧‖T‖≤1∧Irreducible T∧PowerDecay T:=by
  obtain ⟨_,T,hn,hi,hp⟩:=h
  let c:ℂ:=((1/(‖T‖+1):ℝ):ℂ)
  have hc:c≠0:=by unfold c; exact_mod_cast (show 1/(‖T‖+1)≠0 by positivity)
  have H:‖c•T‖≤1:=by
    rw [norm_smul]; unfold c; rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
    rw [show 1/(‖T‖+1)*‖T‖=‖T‖/(‖T‖+1) by ring]
    exact (div_le_one (by positivity)).mpr (by linarith)
  refine ⟨c•T,?_,H,irreducible_smul hi hc,powerDecay_smul hp c⟩
  intro h0; have hh:=congrArg (fun S:Op L1=>c⁻¹•S) h0
  rw [smul_smul,inv_mul_cancel₀ hc,one_smul,smul_zero] at hh
  exact hn hh

lemma eval_irreducible {X:Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] [Nontrivial X]
    (w:Wiener) {T:Op X} (ht:‖T‖≤1) (hi:Irreducible T):RepIrreducible w (evalAlg w T ht):=by
  intro M hm hM
  apply hi M hm
  intro x hx
  simpa only [evalAlg_gen] using hM (generator w) x hx

lemma eval_injective {X:Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] [Nontrivial X]
    (w:Wiener) {T:Op X} (ht:‖T‖≤1) (hi:Function.Injective T) (hp:PowerDecay T):
    Function.Injective (evalAlg w T ht):=by
  have hz:∀ f:w.A,evalAlg w T ht f=0→f=0:=by
    intro f h
    by_contra hf
    let c:=w.coef f
    have he:∃ k,c k≠0:=by
      by_contra! h
      apply hf; apply w.coef_inj; funext n
      rw [w.coef_zero]; exact h n
    let k:=Nat.find he
    have hk:c k≠0:=Nat.find_spec he
    have hless:∀ j<k,c j=0:=by
      intro j hj
      by_contra hne
      exact (not_lt_of_ge (Nat.find_min' he hne)) hj
    let d:=shift c k
    have hd:Summable (fun n=>‖d n‖):=shift_summable (w.summable f) k
    change evalSeq T c=0 at h
    rw [eval_shift ht (w.summable f) k hless,eval_head ht hd,mul_add,mul_smul_comm,mul_one] at h
    let U:=(- (c k)⁻¹) • evalSeq T (shift d 1)
    have hu:Commute T U:=(eval_commute T ht _ (shift_summable hd 1)).smul_right _
    have H:T^k=T^k*(T*U):=by
      have hh:=congrArg (fun v:Op X=>(c k)⁻¹•v) h
      rw [smul_add,smul_smul,show d 0=c k by simp [d,shift],inv_mul_cancel₀ hk,one_smul,smul_zero] at hh
      unfold U
      rw [mul_smul_comm,mul_smul_comm,neg_smul]
      exact eq_neg_of_add_eq_zero_left hh
    have hzero:=no_fixed_right hp hu H
    have hinj:∀ n:ℕ,Function.Injective (T^n:Op X):=by
      intro n; induction n with
      | zero=> simpa using (Function.injective_id : Function.Injective (id:X→X))
      | succ n ih=>
        rw [pow_succ]
        exact ih.comp hi
    obtain ⟨x,hx⟩:=exists_ne (0:X)
    have hEq:((T^k:Op X) x)= (T^k:Op X) 0:=by rw [hzero]; simp
    exact hx (hinj k hEq)
  intro f g h
  have H:evalAlg w T ht (f-g)=0:=by rw [map_sub,h,sub_self]
  exact sub_eq_zero.mp (hz _ H)
end Barnes
