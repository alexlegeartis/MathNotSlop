import Iterate
open Filter Set
open scoped Topology
noncomputable section
namespace HJ
lemma Recurrence.band_to_zero {m f h} (R : Recurrence m f h) {c c' β : ℝ}
    (hc : 0<c) (hcc : c<c') (hb : 0≤β) (hb1 : β<1)
    (H : Band h c' β) : EarlyZero h c := by
  intro ε hε
  obtain ⟨d,hd,hstride⟩ := choose_stride hc hcc
  obtain ⟨K0,hK0⟩ := H
  let a := (1+β)/2
  have ha : 0<a := by dsimp [a]; positivity
  have ha1 : a<1 := by dsimp [a]; linarith
  obtain ⟨T,hT,hcut⟩ := exp_cut m (show 0<a-β by dsimp [a]; linarith)
  let p : ℝ := 1/2
  let C := (m:ℝ)*Real.exp (((m:ℝ)/p)*T)
  have hmpos : 0<(m:ℝ) := by exact_mod_cast (show 0<m by have := R.hm; omega)
  have hC : 0<C := by dsimp [C]; positivity
  obtain ⟨J1,hJ1⟩ := pow_small ha.le ha1 hε
  obtain ⟨J2,hJ2⟩ := pow_small (a:=p) (by norm_num [p]) (by norm_num [p]) (div_pos hε hC)
  let J := max K0 (max J1 J2)
  refine ⟨d*J, ?_⟩
  intro k hk t ht htk
  let r := k/d
  let j0 := k-r
  obtain ⟨Hr,Hj⟩ := large_parts hd J k hk
  have hsum : j0+r=k := Nat.sub_add_cancel (Nat.div_le_self _ _)
  have hband (i : ℕ) (hi : i≤r) (u : ℝ) (hu : 0≤u) (hu' : u≤c*(k:ℝ)) :
      h (j0+i) u≤β := by
    apply hK0 (j0+i) (by dsimp [J] at Hj; omega) u hu
    exact hu'.trans ((hstride k).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast (show j0≤j0+i by omega)) (by linarith)))
  have hbnd := R.iterate_small (j0:=j0) (r:=r) (S:=c*(k:ℝ)) (T:=T) (b:=β) (a:=a) (p:=p)
    hb ha.le ha1.le (by norm_num [p]) (by norm_num [p]) hband
    (fun u hu => by linarith [hcut u hu]) t ht htk
  change h (j0+r) t≤max (a^r) (C*p^j0) at hbnd
  rw [hsum] at hbnd
  apply hbnd.trans
  apply max_le
  · exact hJ1 r (by dsimp [J] at Hr; omega)
  · have H' := hJ2 j0 (by dsimp [J] at Hj; omega)
    simpa [mul_comm] using (le_div_iff₀ hC).mp H'

lemma exp_power (x : ℝ) (n : ℕ) :
    (Real.exp x)^n=Real.exp (x*(n:ℝ)) := by
  rw [←Real.exp_nat_mul]
  congr 1
  ring

lemma Recurrence.zero_to_super {m f h} (R : Recurrence m f h) {c c' : ℝ}
    (hc : 0<c) (hcc : c<c') (H : EarlyZero h c') : EarlySuper h c := by
  intro B hB
  obtain ⟨d,hd,hstride⟩ := choose_stride hc hcc
  let a := Real.exp (- (2*B*(d:ℝ)))
  let b := a/2
  let p := Real.exp (-(4*B))
  have hdpos : 0<(d:ℝ) := by exact_mod_cast (show 0<d by omega)
  have ha : 0<a := Real.exp_pos _
  have ha1 : a<1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity : 0<2*B*(d:ℝ)))
  have hp : 0<p := Real.exp_pos _
  have hp1 : p<1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hb : 0<b := by dsimp [b]; positivity
  obtain ⟨K0,hK0⟩ := H b hb
  obtain ⟨T,hT,hcut⟩ := exp_cut m (show 0<a-b by dsimp [b]; linarith)
  let C := (m:ℝ)*Real.exp (((m:ℝ)/p)*T)
  have hmpos : 0<(m:ℝ) := by exact_mod_cast (show 0<m by have := R.hm; omega)
  have hC : 0<C := by dsimp [C]; positivity
  obtain ⟨J2,hJ2⟩ := pow_small (a:=Real.exp (-B)) (by positivity)
    (Real.exp_lt_one_iff.mpr (by linarith)) (div_pos one_pos hC)
  let J := max 1 (max K0 J2)
  refine ⟨d*J, ?_⟩
  intro k hk t ht htk
  let r := k/d
  let j0 := k-r
  obtain ⟨Hr,Hj⟩ := large_parts hd J k hk
  have hrpos : 1≤r := by dsimp [J] at Hr; omega
  have hsum : j0+r=k := Nat.sub_add_cancel (Nat.div_le_self _ _)
  have hband (i : ℕ) (hi : i≤r) (u : ℝ) (hu : 0≤u) (hu' : u≤c*(k:ℝ)) :
      h (j0+i) u≤b := by
    apply hK0 (j0+i) (by dsimp [J] at Hj; omega) u hu
    exact hu'.trans ((hstride k).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast (show j0≤j0+i by omega)) (by linarith)))
  have hbnd := R.iterate_small (j0:=j0) (r:=r) (S:=c*(k:ℝ)) (T:=T) (b:=b) (a:=a) (p:=p)
    hb.le ha.le ha1.le hp hp1.le hband (fun u hu => by linarith [hcut u hu]) t ht htk
  change h (j0+r) t≤max (a^r) (C*p^j0) at hbnd
  rw [hsum] at hbnd
  apply hbnd.trans
  apply max_le
  · dsimp [a]
    rw [exp_power]
    apply Real.exp_le_exp.mpr
    have Hk : k≤d*(r+1) := (Nat_div_partition (k:=k) hd).2.2.2.le
    have Hdr : d*(r+1)≤d*(2*r) := Nat.mul_le_mul_left d (by omega)
    have H' : (k:ℝ)≤(d:ℝ)*(2*(r:ℝ)) := by exact_mod_cast Hk.trans Hdr
    nlinarith only [mul_le_mul_of_nonneg_left H' hB.le]
  · have Hkj : k≤2*j0 := by
      have Hj' : r≤j0 := (Nat_div_partition (k:=k) hd).2.2.1
      omega
    have hex : p^j0≤Real.exp (-(2*B*(k:ℝ))) := by
      dsimp [p]
      rw [exp_power]
      apply Real.exp_le_exp.mpr
      have H' : (k:ℝ)≤2*(j0:ℝ) := by exact_mod_cast Hkj
      nlinarith only [mul_le_mul_of_nonneg_left H' hB.le]
    have hk2 : J2≤k := by dsimp [J] at Hj; omega
    have H' := hJ2 k hk2
    rw [exp_power, show -B*(k:ℝ)=-(B*(k:ℝ)) by ring] at H'
    have hCexp : C*Real.exp (-(B*(k:ℝ)))≤1 := by simpa [mul_comm] using (le_div_iff₀ hC).mp H'
    calc
      C*p^j0≤C*Real.exp (-(2*B*(k:ℝ))) := mul_le_mul_of_nonneg_left hex hC.le
      _ = (C*Real.exp (-(B*(k:ℝ))))*Real.exp (-(B*(k:ℝ))) := by
        rw [show -(2*B*(k:ℝ))=-(B*(k:ℝ))+ -(B*(k:ℝ)) by ring,Real.exp_add]; ring
      _ ≤ Real.exp (-(B*(k:ℝ))) := by simpa using mul_le_mul_of_nonneg_right hCexp (le_of_lt (Real.exp_pos _))
end HJ
