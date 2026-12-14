import Hellinger

namespace OSP.HeilbronnRounding
open scoped BigOperators

theorem ear_product {ι : Type*} [Fintype ι] [Nonempty ι]
    (next : Equiv.Perm ι) (l z : ι→ℝ) (hl : ∀i,0≤l i) (hz : ∀i,0≤z i)
    (htotal : (∑ i,l i)≤(Fintype.card ι:ℝ)) {b : ℝ}
    (hb : 0≤b) (hear : ∀i,b≤l i*l (next i)*z i) :
    b^(Fintype.card ι) ≤ ∏ i,z i := by
  classical
  have hn : 0<(Fintype.card ι:ℝ) := by
    exact_mod_cast (Fintype.card_pos (α := ι))
  have H := geometric_cap (Finset.univ : Finset ι) l Finset.univ_nonempty (fun i _=>hl i)
  rw [Finset.card_univ] at H
  have H' : (∏ i,l i)^(1/(Fintype.card ι:ℝ)) ≤ 1 :=
    H.trans ((div_le_iff₀ hn).2 (by simpa using htotal))
  have hL0 : 0≤∏ i,l i := Finset.prod_nonneg (fun i _=>hl i)
  have hL : (∏ i,l i)≤1 := by
    apply (Real.rpow_le_rpow_iff hL0 zero_le_one (by positivity : 0<1/(Fintype.card ι:ℝ))).1
    simpa only [Real.one_rpow] using H'
  have P := Finset.prod_le_prod (fun _ (_ : _∈(Finset.univ : Finset ι)) => hb) (fun i _ => hear i)
  rw [Finset.prod_const,Finset.card_univ,Finset.prod_mul_distrib,Finset.prod_mul_distrib,
    Equiv.prod_comp next l] at P
  refine P.trans (mul_le_of_le_one_left (Finset.prod_nonneg (fun i _=>hz i)) ?_)
  nlinarith only [hL,hL0,mul_nonneg hL0 (sub_nonneg.mpr hL)]

theorem direction_l1 {ι : Type*} [Fintype ι] [Nonempty ι] (q : ι→ℝ)
    (hq : ∀i, 0≤q i) (hQ : (∑ i,q i)≤4) {e : ℝ} (he : 0≤e) (he1 : e≤1)
    (hp : (1-e)^(Fintype.card ι) ≤ ∏ i,(Fintype.card ι:ℝ)/4*q i) :
    (∑ i,|q i-4/(Fintype.card ι:ℝ)|)≤12*Real.sqrt e := by
  classical
  let n : ℝ := Fintype.card ι
  have hn : 0<n := by
    change 0<(Fintype.card ι:ℝ)
    exact_mod_cast (Fintype.card_pos (α := ι))
  let z : ι→ℝ := fun i => n/4*q i
  have hz : ∀i,0≤z i := by intro i; exact mul_nonneg (by positivity) (hq i)
  have hsum : (∑ i,z i)≤n := by
    dsimp [z]
    rw [← Finset.mul_sum]
    nlinarith only [mul_le_mul_of_nonneg_left hQ (show 0≤n/4 by positivity)]
  have M := normalized_l1_stability (Finset.univ : Finset ι) z Finset.univ_nonempty (fun i _=>hz i) he he1
    (by simpa using hsum) (by simpa [z,n] using hp)
  rw [Finset.card_univ] at M
  have E (i : ι) : |z i-1|=n/4*|q i-4/n| := by
    have E' : z i-1=n/4*(q i-4/n) := by dsimp [z]; field_simp
    rw [E',abs_mul,abs_of_pos (by positivity : 0<n/4)]
  simp_rw [E,← Finset.mul_sum] at M
  change n/4*(∑ i,|q i-4/n|)≤3*n*Real.sqrt e at M
  apply le_of_mul_le_mul_left _ (show 0<n/4 by positivity)
  nlinarith only [M]

theorem rounded_lower {ι : Type*} [Fintype ι] [Nonempty ι] (next : Equiv.Perm ι)
    (u v : ι→ℝ × ℝ) (hu : ∀i,unitBox (u i)) (hv : ∀i,unitBox (v i))
    {e δ : ℝ} (he : 0≤e) (hδ : 0≤δ) (hde : δ≤2*e)
    (hbase : (∑ i,|cross (u i) (u (next i))-4/(Fintype.card ι:ℝ)|)≤12*Real.sqrt e)
    (hmoves : ∑ i,move (u i) (v i) ≤8*Real.sqrt δ)
    (s : Finset ι) (hside : ∑ i∈s,cross (v i) (v (next i))=1)
    (hnd : ¬4∣Fintype.card ι) :
    1/(1225*(Fintype.card ι:ℝ)^2)≤e := by
  classical
  have hcost : 16*Real.sqrt δ ≤23*Real.sqrt e := by
    apply le_of_pow_le_pow_left₀ (show (2:ℕ) ≠ 0 by decide) (by positivity : 0≤23*Real.sqrt e)
    · rw [mul_pow,mul_pow,Real.sq_sqrt he,Real.sq_sqrt hδ]
      linarith only [he,hde]
  have H := cycle_move next u v hu hv
  have hs : ∑ i,|cross (v i) (v (next i))-4/(Fintype.card ι:ℝ)| ≤ 35*Real.sqrt e := by
    calc
      _ ≤ ∑ i,(|cross (v i) (v (next i))-cross (u i) (u (next i))| +
          |cross (u i) (u (next i))-4/(Fintype.card ι:ℝ)|) := by
        exact Finset.sum_le_sum (fun _ _ => abs_sub_le _ _ _)
      _ ≤ _ := by
        rw [Finset.sum_add_distrib]
        simp_rw [abs_sub_comm (cross (v _) (v (next _))) (cross (u _) (u (next _)))]
        linarith only [H,hmoves,hbase,hcost]
  exact determinant_rounding_end s Finset.univ _ (Fintype.card ι) Fintype.card_pos hnd
    (Finset.subset_univ _) hside he hs

theorem gap_dual_from_ear {ι : Type*} [Fintype ι] [Nonempty ι]
    (next : Equiv.Perm ι) (u v : ι→ℝ × ℝ) (l : ι→ℝ) (s : Finset ι)
    (hu : ∀i,unitBox (u i)) (hv : ∀i,unitBox (v i)) (hl : ∀i,0≤l i)
    (hq : ∀i,0≤cross (u i) (u (next i))) (hL : (∑ i,l i)≤4)
    (hQ : (∑ i,cross (u i) (u (next i)))≤4)
    (hside : ∑ i∈s,cross (v i) (v (next i))=1)
    (hmoves : (∑ i,move (u i) (v i))≤8*Real.sqrt ((4-∑ i,cross (u i) (u (next i)))/2))
    (hnd : ¬4∣Fintype.card ι) {a : ℝ} (ha : 0≤a)
    (hear : ∀i,2*a≤l i*l (next i)*cross (u i) (u (next i))) :
    1/(1225*(Fintype.card ι:ℝ)^2)≤1-(Fintype.card ι:ℝ)^3*a/32 := by
  classical
  let n : ℝ := Fintype.card ι
  have hn : 0<n := by
    change 0<(Fintype.card ι:ℝ)
    exact_mod_cast (Fintype.card_pos (α := ι))
  let q : ι→ℝ := fun i => cross (u i) (u (next i))
  let z : ι→ℝ := fun i => n/4*q i
  let w : ι→ℝ := fun i => n/4*l i
  let b : ℝ := n^3*a/32
  let e : ℝ := 1-b
  let δ : ℝ := (4-∑ i,q i)/2
  have hz : ∀i,0≤z i := fun i => mul_nonneg (by positivity) (hq i)
  have hw : ∀i,0≤w i := fun i => mul_nonneg (by positivity) (hl i)
  have hb : 0≤b := by dsimp [b]; positivity
  have hδ : 0≤δ := by dsimp [δ,q]; linarith only [hQ]
  have hwtotal : (∑ i,w i)≤n := by
    dsimp [w]
    rw [← Finset.mul_sum]
    nlinarith only [mul_le_mul_of_nonneg_left hL (show 0≤n/4 by positivity)]
  have hear' (i : ι) : b≤w i*w (next i)*z i := by
    have H := mul_le_mul_of_nonneg_left (hear i) (show 0≤(n/4)^3 by positivity)
    have E : w i*w (next i)*z i = (n/4)^3*(l i*l (next i)*cross (u i) (u (next i))) := by
      dsimp [w,z,q]
      ring
    have F : b = (n/4)^3*(2*a) := by dsimp [b]; ring
    rwa [E,F]
  have hprod := ear_product next w z hw hz hwtotal hb hear'
  have key : b≤(∑ i,q i)/4 := by
    have M := Real.rpow_le_rpow (pow_nonneg hb _) hprod (by positivity : 0≤1/n)
    rw [← Real.rpow_natCast_mul hb,show (Fintype.card ι:ℝ)*(1/n)=1 by change n*(1/n)=1; field_simp,
      Real.rpow_one] at M
    have G := geometric_cap (Finset.univ : Finset ι) z Finset.univ_nonempty (fun i _=>hz i)
    rw [Finset.card_univ] at G
    change (∏ i,z i)^(1/n)≤(∑ i,z i)/n at G
    have J := M.trans G
    change b≤(∑ i,z i)/n at J
    convert J using 1
    dsimp [z]
    rw [← Finset.mul_sum]
    field_simp
  have he : 0≤e := by dsimp [e,q] at *; linarith only [key,hQ]
  have he1 : e≤1 := by dsimp [e]; linarith only [hb]
  have hde : δ≤2*e := by dsimp [δ,e]; linarith only [key]
  have hbase := direction_l1 q hq hQ he he1
    (by simpa [z,n,e] using hprod)
  exact rounded_lower next u v hu hv he hδ hde hbase hmoves s hside hnd

#print axioms ear_product
#print axioms direction_l1
#print axioms rounded_lower
#print axioms gap_dual_from_ear
end OSP.HeilbronnRounding
