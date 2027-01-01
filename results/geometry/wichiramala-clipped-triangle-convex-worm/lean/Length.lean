import Arc
import Euclid
import Mathlib.Topology.EMetricSpace.BoundedVariation

noncomputable section
open Set
open scoped ENNReal NNReal
namespace Wichiramala

def gamma (t:ℝ):Plane := toPlane (curve (d*t))
def tauL : ℝ := 119/1108
def tauR : ℝ := 989/1108
def speedL : ℝ≥0 := ⟨d*(1015/119),by unfold d; positivity⟩
def speedM : ℝ≥0 := ⟨d,d_pos.le⟩
@[simp] lemma speedL_coe : (speedL:ℝ)=d*(1015/119):=rfl
@[simp] lemma speedM_coe : (speedM:ℝ)=d:=rfl

lemma gamma_cont : Continuous gamma :=
  continuous_toPlane.comp (curve_cont.comp (continuous_const.mul continuous_id))
lemma gamma_inj : Function.Injective gamma:=by
  intro t u he
  have H:=curve_inj (toPlane_inj he)
  exact (mul_left_cancel₀ d_pos.ne' H)

lemma gamma_coord_left {t:ℝ} (h:t∈Icc 0 tauL):
    fromPlane (gamma t)=(d*t,(slope*d)*t+0):=by
  have H:d*t≤xL:=by
    have H:=h.2; norm_num [d,xL,tauL] at *; linarith
  rw [gamma,from_to,curve_left H]
  apply Prod.ext <;> simp <;> ring
lemma gamma_coord_middle {t:ℝ} (h:t∈Icc tauL tauR):
    fromPlane (gamma t)=(d*t,0*t+ht):=by
  have H1:xL≤d*t:=by
    have H:=h.1; norm_num [d,xL,tauL] at *; linarith
  have H2:d*t≤xR:=by
    have H:=h.2; norm_num [d,xR,tauR] at *; linarith
  rw [gamma,from_to,curve_middle H1 H2]; simp
lemma gamma_coord_right {t:ℝ} (h:t∈Icc tauR 1):
    fromPlane (gamma t)=(d*t,(-slope*d)*t+slope*d):=by
  have H:xR≤d*t:=by
    have H:=h.1; norm_num [d,xR,tauR] at *; linarith
  rw [gamma,from_to,curve_right H]
  apply Prod.ext <;> simp <;> ring

-- The induced Euclidean distance on each affine piece is exactly a constant
-- multiple of distance in the parameter.
lemma affine_distance (f:ℝ→Plane) (s:Set ℝ) {a b k e:ℝ} (hk:0≤k)
    (hs:a^2+b^2=k^2) (h:∀ x∈s,fromPlane (f x)=(a*x,b*x+e))
    {x y:ℝ} (hx:x∈s) (hy:y∈s):dist (f x) (f y)=k*dist x y:=by
  apply (sq_eq_sq₀ dist_nonneg (mul_nonneg hk dist_nonneg)).mp
  rw [plane_dist_sq,h x hx,h y hy,Real.dist_eq,mul_pow,sq_abs]
  unfold sqdist
  calc
    _ = (a^2+b^2)*(x-y)^2:=by ring
    _ = _ := by rw [hs]

lemma gamma_dist_left {x y:ℝ} (hx:x∈Icc 0 tauL) (hy:y∈Icc 0 tauL):
    dist (gamma x) (gamma y)=(speedL:ℝ)*dist x y:=by
  exact affine_distance gamma (Icc 0 tauL) speedL.coe_nonneg
    (by norm_num [speedL_coe,d,slope] : d^2+(slope*d)^2=(speedL:ℝ)^2)
    (fun t ht=>gamma_coord_left ht) hx hy
lemma gamma_dist_middle {x y:ℝ} (hx:x∈Icc tauL tauR) (hy:y∈Icc tauL tauR):
    dist (gamma x) (gamma y)=(speedM:ℝ)*dist x y:=by
  exact affine_distance gamma (Icc tauL tauR) speedM.coe_nonneg
    (by simp [speedM_coe] : d^2+(0:ℝ)^2=(speedM:ℝ)^2)
    (fun t ht=>gamma_coord_middle ht) hx hy
lemma gamma_dist_right {x y:ℝ} (hx:x∈Icc tauR 1) (hy:y∈Icc tauR 1):
    dist (gamma x) (gamma y)=(speedL:ℝ)*dist x y:=by
  exact affine_distance gamma (Icc tauR 1) speedL.coe_nonneg
    (by norm_num [speedL_coe,d,slope] : d^2+(-slope*d)^2=(speedL:ℝ)^2)
    (fun t ht=>gamma_coord_right ht) hx hy

-- Exact metric variation, not just a stipulated sum of polygonal lengths.
lemma variation_scaled {E:Type*} [PseudoMetricSpace E] {f:ℝ→E} {l r:ℝ} {K:ℝ≥0}
    (hlr:l≤r) (h:∀ x∈Icc l r,∀ y∈Icc l r,dist (f x) (f y)=(K:ℝ)*dist x y):
    eVariationOn f (Icc l r)=ENNReal.ofReal ((K:ℝ)*(r-l)):=by
  have hLip:LipschitzOnWith K f (Icc l r):=
    lipschitzOnWith_iff_dist_le_mul.mpr (fun x hx y hy => (h x hx y hy).le)
  have hU:=hLip.comp_eVariationOn_le (g:=id) (s:=Icc l r) (fun x hx=>hx)
  change eVariationOn f (Icc l r)≤(K:ENNReal)*eVariationOn id (Icc l r) at hU
  rw [eVariationOn_id_Icc,←ENNReal.ofReal_coe_nnreal,←ENNReal.ofReal_mul K.coe_nonneg] at hU
  have hsub:({l,r}:Set ℝ)⊆Icc l r:=by
    intro x hx; rcases mem_insert_iff.mp hx with rfl|hx
    · exact ⟨le_rfl,hlr⟩
    · have hxr:=mem_singleton_iff.mp hx; subst x; exact ⟨hlr,le_rfl⟩
  have hL:=eVariationOn.mono f hsub
  have hd:dist l r=r-l:=by rw [Real.dist_eq,abs_of_nonpos (by linarith)]; ring
  rw [eVariationOn.pair,edist_dist,h l ⟨le_rfl,hlr⟩ r ⟨hlr,le_rfl⟩,hd] at hL
  exact le_antisymm hU hL

lemma var_left : eVariationOn gamma (Icc 0 tauL)=ENNReal.ofReal (7/20):=by
  rw [variation_scaled (K:=speedL) (by norm_num [tauL]) (fun x hx y hy=>gamma_dist_left hx hy)]
  norm_num [speedL_coe,d,tauL]
lemma var_middle : eVariationOn gamma (Icc tauL tauR)=ENNReal.ofReal (3/10):=by
  rw [variation_scaled (K:=speedM) (by norm_num [tauL,tauR]) (fun x hx y hy=>gamma_dist_middle hx hy)]
  norm_num [speedM_coe,d,tauL,tauR]
lemma var_right : eVariationOn gamma (Icc tauR 1)=ENNReal.ofReal (7/20):=by
  rw [variation_scaled (K:=speedL) (by norm_num [tauR]) (fun x hx y hy=>gamma_dist_right hx hy)]
  norm_num [speedL_coe,d,tauR]

theorem gamma_length : eVariationOn gamma (Icc 0 1)=1:=by
  have H1:=eVariationOn.Icc_add_Icc gamma (s:=univ) (a:=0) (b:=tauL) (c:=tauR)
    (by norm_num [tauL]) (by norm_num [tauL,tauR]) (mem_univ _)
  have H2:=eVariationOn.Icc_add_Icc gamma (s:=univ) (a:=0) (b:=tauR) (c:=1)
    (by norm_num [tauR]) (by norm_num [tauR]) (mem_univ _)
  simp only [univ_inter] at H1 H2
  rw [←H2,←H1,var_left,var_middle,var_right]
  rw [←ENNReal.ofReal_add (by norm_num) (by norm_num),←ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

end Wichiramala
