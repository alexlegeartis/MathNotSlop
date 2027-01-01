import Core
import Mathlib.Analysis.Convex.Combination
noncomputable section
open Set Finset
namespace Wichiramala

def qv (i:Fin 4):Pt :=
  if i=0 then (0,0) else if i=1 then (1,0) else if i=2 then (2/3,1/3) else (a,a)

def Q : Set Pt := convexHull ℝ (Set.range qv)
def CutSet : Set Pt := {z|Cut z}

lemma convex_cut : Convex ℝ CutSet:=by
  intro x hx y hy s t hs ht hst
  change Cut x at hx; change Cut y at hy
  rcases hx with ⟨hx0,hx1,hx2,hx3⟩
  rcases hy with ⟨hy0,hy1,hy2,hy3⟩
  have H0:=add_le_add (mul_le_mul_of_nonneg_left hx0 hs) (mul_le_mul_of_nonneg_left hy0 ht)
  have H1:=add_le_add (mul_le_mul_of_nonneg_left hx1 hs) (mul_le_mul_of_nonneg_left hy1 ht)
  have H2:=add_le_add (mul_le_mul_of_nonneg_left hx2 hs) (mul_le_mul_of_nonneg_left hy2 ht)
  have H3:=add_le_add (mul_le_mul_of_nonneg_left hx3 hs) (mul_le_mul_of_nonneg_left hy3 ht)
  change Cut (s•x+t•y)
  change -(s*x.2+t*y.2)≤0 ∧ (s*x.2+t*y.2)-(s*x.1+t*y.1)≤0 ∧
    (s*x.2+t*y.2)+(s*x.1+t*y.1)≤1 ∧ p*(s*x.1+t*y.1)+q*(s*x.2+t*y.2)≤c
  exact ⟨by linarith only [H0],by linarith only [H1],by nlinarith only [H2,hst],by nlinarith only [H3,congrArg (fun z:ℝ=>c*z) hst]⟩

lemma qv_cut (i:Fin 4):Cut (qv i):=by
  fin_cases i <;> norm_num [qv,Cut,p,q,c,a,Fin.ext_iff]

lemma hull_subset_cut : Q⊆CutSet:=by
  apply convexHull_min _ convex_cut
  rintro z ⟨i,rfl⟩
  exact qv_cut i

lemma qv_mem (i:Fin 4):qv i∈Q:=subset_convexHull ℝ _ (mem_range_self i)

lemma convex_three {s:Set Pt} (hs:Convex ℝ s) {x y z:Pt} (hx:x∈s) (hy:y∈s) (hz:z∈s)
    {r t u:ℝ} (hr:0≤r) (ht:0≤t) (hu:0≤u) (h:r+t+u=1):
    r•x+t•y+u•z∈s:=by
  let w:Fin 3→ℝ:=![r,t,u]
  let zz:Fin 3→Pt:=![x,y,z]
  have hw:∀ i∈(univ:Finset (Fin 3)),0≤w i:=by intro i hi; fin_cases i <;> simp [w] <;> assumption
  have hsum:∑ i:Fin 3,w i=1:=by simpa [w,Fin.sum_univ_three] using h
  have hzz:∀ i∈(univ:Finset (Fin 3)),zz i∈s:=by intro i hi; fin_cases i <;> simp [zz] <;> assumption
  have hh:=hs.sum_mem hw hsum hzz
  simpa [w,zz,Fin.sum_univ_three,add_assoc] using hh

-- The two triangles separated by the line through (0,0) and (2/3,1/3)
-- prove that the four inequalities describe exactly the source quadrilateral.
theorem cut_eq_hull : CutSet=Q:=by
  apply Subset.antisymm _ hull_subset_cut
  rintro ⟨x,y⟩ h
  change Cut (x,y) at h
  rcases h with ⟨hy,hxy,hsum,hclip⟩
  have hy0:0≤y:=by linarith
  by_cases H:y≤x/2
  · have H0:0≤1-x-y:=by linarith
    have H1:0≤x-2*y:=by linarith
    have H2:0≤3*y:=by positivity
    have Hs:(1-x-y)+(x-2*y)+3*y=1:=by ring
    have hh:=convex_three (convex_convexHull ℝ (Set.range qv)) (qv_mem 0) (qv_mem 1) (qv_mem 2) H0 H1 H2 Hs
    have he:(1-x-y)•qv 0+(x-2*y)•qv 1+(3*y)•qv 2=(x,y):=by
      apply Prod.ext <;> norm_num [qv,Fin.ext_iff,smul_eq_mul] <;> ring
    rw [he] at hh
    exact hh
  · let r:=3*(x-y)
    let t:ℝ:=(2*y-x)/a
    have har:0<a:=by norm_num [a]
    have hr:0≤r:=by unfold r; linarith
    have ht:0≤t:=div_nonneg (by linarith) har.le
    have Hsum:r+t≤1:=by
      have hh:a*(r+t)=3*(p*x+q*y):=by unfold r t p q; field_simp [har.ne']; ring
      apply (mul_le_mul_iff_right₀ har).mp
      rw [hh,mul_one]
      calc _ ≤ 3*c := mul_le_mul_of_nonneg_left hclip (by norm_num)
           _ = a := by unfold c; ring
    have H0:0≤1-r-t:=by linarith
    have Hs:(1-r-t)+r+t=1:=by ring
    have hh:=convex_three (convex_convexHull ℝ (Set.range qv)) (qv_mem 0) (qv_mem 2) (qv_mem 3) H0 hr ht Hs
    have he:(1-r-t)•qv 0+r•qv 2+t•qv 3=(x,y):=by
      apply Prod.ext <;> norm_num [qv,Fin.ext_iff,smul_eq_mul,r,t,a] <;> ring
    rw [he] at hh
    exact hh

end Wichiramala
