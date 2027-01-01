import Base
import Mathlib.Analysis.Convex.Slope

namespace ZE
open Set Filter
open scoped BigOperators Topology

def h (G:GroupLog) (x:ℝ) : ℝ:=G.L (1+x)

lemma h_zero (G:GroupLog) : h G 0=0:=by simp [h,G.one_zero]
lemma h_pos (G:GroupLog) {x:ℝ} (hx:0<x) : 0<h G x:=L_pos (by linarith)
lemma h_nonneg (G:GroupLog) {x:ℝ} (hx:0≤x) : 0≤h G x:=L_nonneg (by linarith)
lemma h_mono (G:GroupLog) {x y:ℝ} (hx:0≤x) (hxy:x≤y) : h G x≤h G y:=
  G.strictMono_pos.monotoneOn (show 0<1+x by linarith) (show 0<1+y by linarith) (by linarith)

lemma h_concave (G:GroupLog) : ConcaveOn ℝ (Ici 0) (h G):=by
  refine ⟨convex_Ici 0,?_⟩
  intro x hx y hy a b ha hb hab
  have hx':0≤x:=hx
  have hy':0≤y:=hy
  have H:=G.strictConcave_pos.concaveOn.2
    (show 0<1+x by linarith)
    (show 0<1+y by linarith) ha hb hab
  simp only [smul_eq_mul] at H ⊢
  unfold h
  convert H using 2 <;> ring_nf <;> linarith

lemma h_scale_lower (G:GroupLog) {x s:ℝ} (hx:0≤x) (hs:0≤s) (hs1:s≤1) :
    s*h G x≤h G (s*x):=by
  have H:=(h_concave G).2 (show x∈Ici 0 from hx) (show (0:ℝ)∈Ici 0 by norm_num)
    hs (sub_nonneg.mpr hs1) (show s+(1-s)=1 by ring)
  simpa [smul_eq_mul,h_zero] using H

lemma h_scale_upper (G:GroupLog) {x A:ℝ} (hx:0≤x) (hA:1≤A) :
    h G (A*x)≤A*h G x:=by
  have ha:0<A:=by linarith
  have H:=h_scale_lower G (mul_nonneg ha.le hx) (by positivity : 0≤1/A)
    ((div_le_iff₀ ha).mpr (by simpa using hA))
  rw [show (1/A)*(A*x)=x by field_simp] at H
  calc
    h G (A*x)=A*((1/A)*h G (A*x)):=by field_simp
    _≤A*h G x:=mul_le_mul_of_nonneg_left H ha.le

lemma h_subadd (G:GroupLog) {x y:ℝ} (hx:0≤x) (hy:0≤y) :
    h G (x+y)≤h G x+h G y:=by
  by_cases hn:x+y=0
  · rw [hn,h_zero]; exact add_nonneg (h_nonneg G hx) (h_nonneg G hy)
  have hp:0<x+y:=lt_of_le_of_ne (by positivity) (Ne.symm hn)
  have Hx:=h_scale_lower G hp.le (div_nonneg hx hp.le) ((div_le_one hp).mpr (by linarith : x≤x+y))
  have Hy:=h_scale_lower G hp.le (div_nonneg hy hp.le) ((div_le_one hp).mpr (by linarith : y≤x+y))
  rw [div_mul_cancel₀ _ hn] at Hx Hy
  have H:=add_le_add Hx Hy
  rw [←add_mul,←add_div,div_self hn,one_mul] at H
  exact H

lemma h_diff (G:GroupLog) {x y s:ℝ} (hx:0≤x) (hy:0≤y) (hs:0≤s)
    (hxy:|x-y|≤s) : |h G x-h G y|≤h G s:=by
  apply abs_le.mpr
  have H₁:=h_mono G hy (show y≤x+s by linarith [(abs_le.mp hxy).1])
  have H₂:=h_mono G hx (show x≤y+s by linarith [(abs_le.mp hxy).2])
  rw [add_comm x s] at H₁
  rw [add_comm y s] at H₂
  constructor <;> linarith [h_subadd G hs hx,h_subadd G hs hy]

/-- A fixed upper bound on the slope at zero, from the left secant of L. -/
lemma h_upper_linear (G:GroupLog) : ∃ C:ℝ,0<C ∧ ∀ x:ℝ,0≤x → h G x≤C*x:=by
  let C:ℝ := -2*G.L (1/2)
  have hc:0<C:=by unfold C; linarith [L_neg (G:=G) (x:=1/2) (by norm_num) (by norm_num)]
  refine ⟨C,hc,?_⟩
  intro x hx
  rcases hx.eq_or_lt with he|hx
  · rw [←he,h_zero,mul_zero]
  · have H:=G.strictConcave_pos.concaveOn.slope_anti_adjacent
      (show (1/2:ℝ)∈Ioi 0 by norm_num) (show 0<1+x by linarith)
      (y:=1) (by norm_num) (by linarith)
    rw [G.one_zero,sub_zero,show (1+x)-1=x by ring] at H
    unfold h C
    norm_num at H
    have H':G.L (1+x)/x≤-2*G.L (1/2):=by
      rw [show -G.L (1/2)/(1/2)= -2*G.L (1/2) by ring] at H
      exact H
    exact (div_le_iff₀ hx).mp H'

/-- Uniform local dilation obtained from two concavity secant bounds.
    Adapted from IV-0228/Small.lean. -/
lemma small_dilation (G:GroupLog) {A X:ℝ} (ha:1<A) (hX:0<X) :
    ∃ r:ℝ,1<r ∧ ∀ x:ℝ,0<x → x≤X → r*h G x≤h G (A*x):=by
  obtain ⟨C,hc,hC⟩:=h_upper_linear G
  let Z:=2+A*X
  let D:=G.L Z-G.L (1+A*X)
  have hp:0<A:=by linarith
  have hz:0<Z:=by unfold Z; positivity
  have hd:0<D:=sub_pos.mpr (G.strictMono_pos
    (show 0<1+A*X by positivity) (show Z∈Ioi 0 from hz) (by unfold Z;linarith))
  let k:=D/Z*(A-1)
  have hk:0<k:=mul_pos (div_pos hd hz) (by linarith)
  refine ⟨1+k/C,by linarith [div_pos hk hc],?_⟩
  intro x hx hxx
  have hy:1+x<1+A*x:=by nlinarith
  have hu:1+A*x≤1+A*X:=by linarith [mul_le_mul_of_nonneg_left hxx hp.le]
  have hv:1+A*x<Z:=by unfold Z;linarith
  have low:D/Z≤(G.L Z-G.L (1+A*x))/(Z-(1+A*x)):=by
    apply (div_le_div_iff₀ hz (sub_pos.mpr hv)).mpr
    calc
      D*(Z-(1+A*x))≤D*Z:=mul_le_mul_of_nonneg_left (by linarith [mul_pos hp hx]) hd.le
      _≤(G.L Z-G.L (1+A*x))*Z:=mul_le_mul_of_nonneg_right
        (sub_le_sub_left (G.strictMono_pos.monotoneOn
        (show 0<1+A*x by positivity) (show 0<1+A*X by positivity) hu) _) hz.le
  have e:=low.trans (G.strictConcave_pos.concaveOn.slope_anti_adjacent
    (show 0<1+x by positivity) (show Z∈Ioi 0 from hz) hy hv)
  have g: k*x≤h G (A*x)-h G x:=by
    have H:=(le_div_iff₀ (sub_pos.mpr hy)).mp e
    rw [show D/Z*(1+A*x-(1+x))=k*x by unfold k;ring] at H
    exact H
  have u:=mul_le_mul_of_nonneg_left (hC x hx.le) (div_pos hk hc).le
  rw [←mul_assoc,div_mul_cancel₀ _ hc.ne'] at u
  linarith

/-- Faithful tail form of liminf h(Ax)/h(x)>1 for a fixed A. -/
def Dilation (G:GroupLog) : Prop :=
  ∃ A:ℝ,1<A ∧ ∃ r:ℝ,1<r ∧ ∃ M:ℝ,0<M ∧ ∀ x:ℝ,M≤x → r*h G x≤h G (A*x)

lemma dilation_global (G:GroupLog) (H:Dilation G) :
    ∃ A:ℝ,1<A ∧ ∃ r:ℝ,1<r ∧ ∀ x:ℝ,0<x → r*h G x≤h G (A*x):=by
  obtain ⟨A,hA,r,hr,M,hM,e⟩:=H
  obtain ⟨r',hr',e'⟩:=small_dilation G hA hM
  refine ⟨A,hA,min r r',lt_min hr hr',?_⟩
  intro x hx
  rcases le_total M x with hh|hh
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (h_nonneg G hx.le)).trans (e x hh)
  · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (h_nonneg G hx.le)).trans (e' x hx hh)
end ZE
