import Calc
open Set Filter
open scoped Topology
noncomputable section
namespace Alsina
lemma Sol.z_bounds {f} (S : Sol f) (L : LocLip f) {a b : ℝ} (ha : 0<a) (hab : a≤b) :
    ∃ A B : ℝ, 0<A ∧ 0≤B ∧ ∀ x y, a≤x → x≤b → 0<y → y≤1 →
      A*y≤x-z f x y ∧ x-z f x y≤B*y := by
  have hb := ha.trans_le hab
  have hfa := S.pos a ha
  have hfb := S.pos b hb
  obtain ⟨B,hB,HB⟩ := L (f b) (f a+1) hfb (by linarith [S.anti a b ha hab])
  let l := f (f a+1)
  have hl : 0<l := S.pos _ (by linarith)
  have hla : l<a := by
    have H := S.strict hfa (show f a<f a+1 by linarith)
    simpa [l,S.inv a ha] using H
  obtain ⟨C,hC,HC⟩ := L l b hl (hla.le.trans hab)
  let A := 1/(C+1)
  have hA : 0<A := by positivity
  refine ⟨A,B,hA,hB,fun x y hax hxb hy hy1 => ?_⟩
  have hx := ha.trans_le hax
  have hfx := S.pos x hx
  have Hz := S.z_pos hx hy
  have Hzx := S.z_lt hx hy
  have Hfz := S.f_z hx hy
  have Hup := HB (f x) (f x+y) (S.anti x b hx hxb) (by linarith)
    (by linarith [S.anti a x ha hax])
  have Hup' : x-z f x y≤B*y := by
    rw [S.inv x hx,show f (f x+y)=z f x y from rfl,abs_of_nonpos (sub_nonpos.mpr Hzx.le)] at Hup
    linarith
  have hlz : l≤z f x y := S.anti _ _ (by linarith) (by linarith [S.anti a x ha hax])
  have Hlo := HC (z f x y) x hlz Hzx.le hxb
  rw [Hfz,abs_of_nonpos (by linarith : f x-(f x+y)≤0)] at Hlo
  refine ⟨?_,Hup'⟩
  dsimp [A]
  rw [div_mul_eq_mul_div,one_mul]
  apply (div_le_iff₀ (by positivity : 0<C+1)).2
  nlinarith only [Hlo,sub_nonneg.mpr Hzx.le]

lemma Sol.d_key_le {f} (S : Sol f) {x y : ℝ} (hx : 0<x) (hy : 0<y) :
    d f y (f x)≤D f y x-D f y (z f x y) := by
  rw [S.key hx hy]
  have Hd := S.d_pos hy hx
  have Hd' := S.d_lt hy hx.le
  have Hz := S.z_pos hx hy
  linarith [S.anti (z f x y+y-d f y x) (z f x y+y) (by linarith) (by linarith)]
lemma Sol.smallD {f} (S : Sol f) :
    ∀ c>0, ∀ ε>0, ∃ δ>0, ∀ y,0<y→y<δ→d f y c≤ε*y := by
  intro c hc ε hε
  have hfc := S.pos c hc
  obtain ⟨x,hx,g,hg⟩ := anti_dense S.antiOn (show 0<f c/2 by positivity) (show f c/2<f c by linarith)
  have hx' : 0<x := (show 0<f c/2 by positivity).trans hx.1
  have hcx : c<f x := by
    have H := S.strict hx' hx.2
    simpa [S.inv c hc] using H
  obtain ⟨A,B,hA,hB,HB⟩ := S.z_bounds S.locLip hx' le_rfl
  let η := ε/(2*(1+B))
  have hη : 0<η := by positivity
  obtain ⟨δ,hδ,Hδ⟩ := diff_est hg hη
  refine ⟨min 1 (δ/(1+B)),lt_min zero_lt_one (by positivity),fun y hy hyδ => ?_⟩
  have hy1 : y≤1 := (hyδ.le.trans (min_le_left ..))
  have Hyδ : (1+B)*y<δ := by
    have H := (lt_div_iff₀ (by positivity : 0<1+B)).mp (hyδ.trans_le (min_le_right ..))
    linarith
  have HZ := (HB x y le_rfl le_rfl hy hy1).2
  have hz := S.z_lt hx' hy
  let v := z f x y-x
  have hv : v≤0 := sub_nonpos.mpr hz.le
  have hva : |v|≤B*y := by rw [abs_of_nonpos hv]; dsimp [v]; linarith
  have hvy : |v+y|≤(1+B)*y := by
    linarith [abs_add_le v y,abs_of_pos hy]
  have Hyabs : |y|=y := abs_of_pos hy
  have H1 := abs_le.mp (Hδ y (by rw [Hyabs]; nlinarith only [Hyδ,mul_nonneg hB hy.le]))
  have H2 := abs_le.mp (Hδ v (by nlinarith only [hva,Hyδ,hy]))
  have H3 := abs_le.mp (Hδ (v+y) (hvy.trans_lt Hyδ))
  have E1 : x+v=z f x y := by dsimp [v]; ring
  have E2 : x+(v+y)=z f x y+y := by dsimp [v]; ring
  rw [E1] at H2
  rw [E2] at H3
  rw [Hyabs] at H1
  have Hkey := (S.d_mono hy hc.le hcx.le).trans (S.d_key_le hx' hy)
  unfold D at Hkey
  have Hη : η*(2*(1+B))=ε := by dsimp [η]; field_simp
  have Hmul := mul_le_mul_of_nonneg_left hva hη.le
  have Hmul' := mul_le_mul_of_nonneg_left hvy hη.le
  nlinarith only [H1.2,H2.2,H3.1,Hkey,Hmul,Hmul',congrArg (fun t : ℝ => t*y) Hη]

lemma left_chord {f : ℝ→ℝ} (F : ConvexOn ℝ (Ioi 0) f) {x a b : ℝ}
    (ha : 0<a) (hab : a<b) (hbx : b≤x) :
    f b-f a≤derivWithin f (Iio x) x*(b-a) := by
  have hbi := ha.trans hab
  have hxi : x∈interior (Ioi (0:ℝ)) := by simpa [interior_Ioi] using hbi.trans_le hbx
  apply (div_le_iff₀ (sub_pos.mpr hab)).mp
  change (f b-f a)/(b-a)≤_
  by_cases h : b=x
  · subst b
    simpa [slope_def_field] using F.slope_le_leftDeriv_of_mem_interior ha hxi hab
  · have H := F.slope_mono_adjacent (x:=a) (y:=b) (z:=x) ha (interior_subset hxi) hab (lt_of_le_of_ne hbx h)
    exact (by simpa [slope_def_field] using H : (f b-f a)/(b-a)≤(f x-f b)/(x-b)).trans
      (by simpa [slope_def_field] using F.slope_le_leftDeriv_of_mem_interior hbi hxi (lt_of_le_of_ne hbx h))
lemma right_chord {f : ℝ→ℝ} (F : ConvexOn ℝ (Ioi 0) f) {x a b : ℝ}
    (hx : 0<x) (hxa : x≤a) (hab : a<b) :
    derivWithin f (Ioi x) x*(b-a)≤f b-f a := by
  have hxi : x∈interior (Ioi (0:ℝ)) := by simpa [interior_Ioi] using hx
  have ha := hx.trans_le hxa
  have hb := ha.trans hab
  apply (le_div_iff₀ (sub_pos.mpr hab)).mp
  change _≤(f b-f a)/(b-a)
  by_cases h : x=a
  · subst a
    simpa [slope_def_field] using F.rightDeriv_le_slope_of_mem_interior hxi hb hab
  · have H := F.slope_mono_adjacent (x:=x) (y:=a) (z:=b) hx hb (lt_of_le_of_ne hxa h) hab
    exact (by simpa [slope_def_field] using F.rightDeriv_le_slope_of_mem_interior hxi ha (lt_of_le_of_ne hxa h) :
      derivWithin f (Ioi x) x≤(f a-f x)/(a-x)).trans (by simpa [slope_def_field] using H)
lemma corner_lower {f : ℝ→ℝ} (F : ConvexOn ℝ (Ioi 0) f) {x z y : ℝ}
    (hz : 0<z) (hzx : z<x) (hy : 0<y) :
    (derivWithin f (Ioi x) x-derivWithin f (Iio x) x)*min y (x-z) ≤ D f y x-D f y z := by
  have hx := hz.trans hzx
  by_cases h : y≤x-z
  · rw [min_eq_left h]
    have L := left_chord F (x:=x) (a:=z) (b:=z+y) hz (by linarith) (by linarith)
    have R := right_chord F (x:=x) (a:=x) (b:=x+y) hx le_rfl (by linarith)
    unfold D
    nlinarith only [L,R]
  · have h' := le_of_not_ge h
    rw [min_eq_right h']
    have L := left_chord F (x:=x) (a:=z) (b:=x) hz hzx le_rfl
    have R := right_chord F (x:=x) (a:=z+y) (b:=x+y) hx (by linarith) (by linarith)
    unfold D
    nlinarith only [L,R]

-- Upper bound on the right-side increment using the local Lipschitz constant
-- on a compact interval enclosing both arguments; no derivative required.
lemma Sol.key_upper {f : ℝ→ℝ} (S : Sol f) {a b : ℝ} (ha : 0<a) (hab : a≤b) :
    ∃ C : ℝ, 0≤C ∧ ∀ x y, a≤x → x≤b → 0<y → y≤1 →
      D f y x-D f y (z f x y) ≤ d f y (f x)+C*d f y x := by
  let l := f (f a+1)
  have hl : 0<l := S.pos _ (by linarith [S.pos a ha])
  have hla : l<a := by
    have H := S.strict (S.pos a ha) (show f a<f a+1 by linarith)
    simpa [l,S.inv a ha] using H
  obtain ⟨C,hC,HC⟩ := S.locLip l (b+1) hl (by linarith)
  refine ⟨C,hC,fun x y hax hxb hy hy1 => ?_⟩
  have hx := ha.trans_le hax
  have hz := S.z_lt hx hy
  have Hd := S.d_lt hy hx.le
  have Hd' := S.d_pos hy hx
  have hlz : l≤z f x y := S.anti _ _ (by linarith [S.pos x hx]) (by linarith [S.anti a x ha hax])
  have H := HC (z f x y+y-d f y x) (z f x y+y) (by linarith) (by linarith) (by linarith)
  rw [abs_of_nonpos (sub_nonpos.mpr
    (S.anti _ _ (by linarith [hlz]) (by linarith)))] at H
  rw [S.key hx hy]
  nlinarith only [H]
lemma Sol.no_corner {f} (S : Sol f) (F : ConvexOn ℝ (Ioi 0) f) {x : ℝ} (hx : 0<x) :
    derivWithin f (Iio x) x=derivWithin f (Ioi x) x := by
  have hxi : x∈interior (Ioi (0:ℝ)) := by simpa [interior_Ioi] using hx
  apply le_antisymm (F.leftDeriv_le_rightDeriv_of_mem_interior hxi)
  by_contra hn
  let d₀ := derivWithin f (Ioi x) x-derivWithin f (Iio x) x
  have hd0 : 0<d₀ := sub_pos.mpr (lt_of_not_ge hn)
  obtain ⟨A,B,hA,hB,HZ⟩ := S.z_bounds S.locLip hx le_rfl
  obtain ⟨C,hC,HC⟩ := S.key_upper hx le_rfl
  let p := min A 1
  have hp : 0<p := lt_min hA zero_lt_one
  let ε := (d₀*p)/(2*(1+C))
  have hε : 0<ε := by positivity
  obtain ⟨δ1,hδ1,H1⟩ := S.smallD (f x) (S.pos x hx) ε hε
  obtain ⟨δ2,hδ2,H2⟩ := S.smallD x hx ε hε
  let y := (min 1 (min δ1 δ2))/2
  have hy : 0<y := by dsimp [y]; positivity
  have hy1 : y≤1 := by dsimp [y]; linarith [min_le_left (1:ℝ) (min δ1 δ2)]
  have hyr : y<δ1 := by
    dsimp [y]; linarith [(min_le_right (1:ℝ) (min δ1 δ2)).trans (min_le_left δ1 δ2)]
  have hyr' : y<δ2 := by
    dsimp [y]; linarith [(min_le_right (1:ℝ) (min δ1 δ2)).trans (min_le_right δ1 δ2)]
  have Hz := HZ x y le_rfl le_rfl hy hy1
  have Hc := corner_lower F (S.z_pos hx hy) (S.z_lt hx hy) hy
  have Hcu := HC x y le_rfl le_rfl hy hy1
  have Hpmin : p*y≤min y (x-z f x y) := by
    apply le_min
    · simpa using mul_le_mul_of_nonneg_right (show p≤1 from min_le_right ..) hy.le
    · exact (mul_le_mul_of_nonneg_right (show p≤A from min_le_left ..) hy.le).trans Hz.1
  have Hlow := mul_le_mul_of_nonneg_left Hpmin hd0.le
  have H2' := mul_le_mul_of_nonneg_left (H2 y hy hyr') hC
  have Hε : ε*(2*(1+C))=d₀*p := by dsimp [ε]; field_simp
  change d₀*min y (x-z f x y)≤_ at Hc
  nlinarith only [Hlow,Hc,Hcu,H1 y hy hyr,H2',congrArg (fun t : ℝ => t*y) Hε,mul_pos (mul_pos hd0 hp) hy]

lemma Sol.hasDeriv {f} (S : Sol f) (F : ConvexOn ℝ (Ioi 0) f) {x : ℝ} (hx : 0<x) :
    HasDerivAt f (deriv f x) x := by
  have hxi : x∈interior (Ioi (0:ℝ)) := by simpa [interior_Ioi] using hx
  have L := F.hasDerivWithinAt_leftDeriv_of_mem_interior hxi
  have R := F.hasDerivWithinAt_rightDeriv_of_mem_interior hxi
  rw [S.no_corner F hx] at L
  have H := L.Iic_of_Iio.union R.Ici_of_Ioi
  have hU : Iic x∪Ici x=univ := by ext t; simp
  rw [hU,hasDerivWithinAt_univ] at H
  rwa [←H.deriv] at H
lemma Sol.deriv_neg {f} (S : Sol f) (F : ConvexOn ℝ (Ioi 0) f) {x : ℝ} (hx : 0<x) :
    deriv f x<0 := by
  have H := F.le_slope_of_hasDerivAt hx (show x+1∈Ioi (0:ℝ) by simp; linarith) (show x<x+1 by linarith) (S.hasDeriv F hx)
  rw [slope_def_field] at H
  have H' := S.strict hx (show x<x+1 by linarith)
  simp at H
  linarith
lemma Sol.deriv_mono {f} (S : Sol f) (F : ConvexOn ℝ (Ioi 0) f) : MonotoneOn (deriv f) (Ioi 0) :=
  F.monotoneOn_deriv (fun _ hx => (S.hasDeriv F hx).differentiableAt)
end Alsina
