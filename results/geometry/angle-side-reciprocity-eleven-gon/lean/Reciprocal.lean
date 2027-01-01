import Polygon
import Obstruction

namespace ASR
open Finset Complex
open scoped ComplexConjugate

theorem canonical_obstruction (z : ℂ) (hz : z^11=1) (hn : ‖z‖=1) (h1 : z≠1)
    (L : Fin 11→ℝ) (a b c : ℝ)
    (hl : ∀ i, L i=palette a b c (label i.val))
    (h : ∑ i : Fin 11,(L i:ℂ)*z^i.val=0) :
    a=c ∧ b=c := by
  apply lengths_equal z hz hn h1
  simp_rw [hl] at h
  norm_num [Fin.sum_univ_succ,palette,label,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide] at h
  unfold A B C
  linear_combination h

def rot (k i : Fin 11) : Fin 11 := ⟨(k.val+i.val)%11,by omega⟩
def rev (k i : Fin 11) : Fin 11 := ⟨(k.val+11-i.val)%11,by omega⟩

theorem rot_bijective (k : Fin 11) : Function.Bijective (rot k) := by
  constructor
  · intro i j h
    have hh := congrArg Fin.val h
    change (k.val+i.val)%11=(k.val+j.val)%11 at hh
    apply Fin.ext
    have := k.isLt; have := i.isLt; have := j.isLt
    omega
  · intro j
    refine ⟨⟨(j.val+11-k.val)%11,by omega⟩,?_⟩
    apply Fin.ext
    change (k.val+(j.val+11-k.val)%11)%11=j.val
    have := k.isLt; have := j.isLt
    omega

theorem rev_bijective (k : Fin 11) : Function.Bijective (rev k) := by
  have hi : Function.Involutive (rev k) := by
    intro i
    apply Fin.ext
    change (k.val+11-(k.val+11-i.val)%11)%11=i.val
    have := k.isLt; have := i.isLt
    omega
  exact hi.bijective

theorem rot_pow (z : ℂ) (hz : z^11=1) (k i : Fin 11) :
    z^(rot k i).val=z^k.val*z^i.val := by
  change z^((k.val+i.val)%11)=_
  rw [←pow_eq_pow_mod (k.val+i.val) hz,pow_add]

theorem rev_pow (z : ℂ) (hz : z^11=1) (hn : ‖z‖=1) (k i : Fin 11) :
    z^(rev k i).val=z^k.val*(conj z)^i.val := by
  have h0 : z≠0 := by
    intro e; have h := hn; rw [e,norm_zero] at h; norm_num at h
  apply mul_right_cancel₀ (pow_ne_zero i.val h0)
  rw [←pow_add,mul_assoc,←mul_pow]
  have hc : conj z*z=1 := by
    rw [←Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,hn]
    norm_num
  rw [hc,one_pow,mul_one,pow_eq_pow_mod ((rev k i).val+i.val) hz]
  congr 1
  change ((k.val+11-i.val)%11+i.val)%11=k.val
  have := k.isLt; have := i.isLt
  omega

theorem rotated_zero (z : ℂ) (hz : z^11=1) (hn : ‖z‖=1) (L : Fin 11→ℝ)
    (h : ∑ i : Fin 11,(L i:ℂ)*z^i.val=0) (k : Fin 11) :
    ∑ i : Fin 11,(L (rot k i):ℂ)*z^i.val=0 := by
  have H := (rot_bijective k).sum_comp (fun i : Fin 11 ↦ (L i:ℂ)*z^i.val)
  rw [h] at H
  simp only [Function.comp_apply,rot_pow z hz] at H
  have eq : z^k.val*(∑ i : Fin 11,(L (rot k i):ℂ)*z^i.val)=0 := by
    rw [mul_sum]
    convert H using 1
    apply sum_congr rfl; intro i _; ring
  have hz0 : z≠0 := by intro e; have h' := hn; rw [e,norm_zero] at h'; norm_num at h'
  exact (mul_eq_zero.mp eq).resolve_left (pow_ne_zero _ hz0)

theorem reversed_zero (z : ℂ) (hz : z^11=1) (hn : ‖z‖=1) (L : Fin 11→ℝ)
    (h : ∑ i : Fin 11,(L i:ℂ)*z^i.val=0) (k : Fin 11) :
    ∑ i : Fin 11,(L (rev k i):ℂ)*(conj z)^i.val=0 := by
  have H := (rev_bijective k).sum_comp (fun i : Fin 11 ↦ (L i:ℂ)*z^i.val)
  rw [h] at H
  simp only [Function.comp_apply,rev_pow z hz hn] at H
  have eq : z^k.val*(∑ i : Fin 11,(L (rev k i):ℂ)*(conj z)^i.val)=0 := by
    rw [mul_sum]
    convert H using 1
    apply sum_congr rfl; intro i _; ring
  have hz0 : z≠0 := by intro e; have h' := hn; rw [e,norm_zero] at h'; norm_num at h'
  exact (mul_eq_zero.mp eq).resolve_left (pow_ne_zero _ hz0)

theorem no_reciprocal (P : Polygon) (t : ℝ) (ht : ∀ i, P.angle i=t)
    (k : Fin 11) (a b c : ℝ) (hac : a≠c)
    (hl : (∀ i, P.length (rot k i)=palette a b c (label i.val)) ∨
          (∀ i, P.length (rev k i)=palette a b c (label i.val))) : False := by
  have h := weighted_zero P t ht
  obtain ⟨hz,hn,he⟩ := root_data P t ht
  rcases hl with hr|hr
  · exact hac (canonical_obstruction (unit t) hz hn he
      (fun i ↦ P.length (rot k i)) a b c hr (rotated_zero (unit t) hz hn P.length h k)).1
  · have hp : (conj (unit t))^11=1 := by rw [←map_pow,hz,map_one]
    have hn' : ‖conj (unit t)‖=1 := by simpa using hn
    have he' : conj (unit t)≠1 := by intro e; apply he; simpa using congrArg conj e
    exact hac (canonical_obstruction (conj (unit t)) hp hn' he'
      (fun i ↦ P.length (rev k i)) a b c hr (reversed_zero (unit t) hz hn P.length h k)).1
end ASR
