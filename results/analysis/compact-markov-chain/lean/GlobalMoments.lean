import SummableData
import LocalMoments
import RootAvg
import NoiseAvg
namespace CompactChain
open scoped BigOperators
noncomputable section

lemma F_zero (u:Vertex) : ∑' s:State,weight s*F s u=0 := by
  rw [weighted_layers _ (summable_F u)]
  have he (l:ℕ) : (∑ i:Color,∑ x:Point l, q l/((Fintype.card Color:ℝ)*Fintype.card (Point l))*F (i,some ⟨l,x⟩) u)=0 := by
    simp_rw [←Finset.mul_sum,F_mean]
    rw [←Finset.mul_sum,root_zero,mul_zero,mul_zero]
  simp only [he,tsum_zero]
lemma G_zero (u:Vertex) : ∑' s:State,weight s*G s u=0 := by
  rw [weighted_layers _ (summable_G u)]
  have he (l:ℕ) : (∑ i:Color,∑ x:Point l, q l/((Fintype.card Color:ℝ)*Fintype.card (Point l))*G (i,some ⟨l,x⟩) u)=0 := by
    simp_rw [←Finset.mul_sum,G_mean]
    rw [←Finset.mul_sum,root_zero,mul_zero,mul_zero]
  simp only [he,tsum_zero]

def baseCov (u v:Vertex) : ℝ := if u=v ∧ u.2.1=0 then 2 else 0
def edgeCov (l:ℕ) (u v:Vertex) : ℝ :=
  2*(Fintype.card Rest:ℝ)*(if u=v then (if u.2.1=l then 64 else 0)-(if u.2.1=l+1 then 1 else 0) else 0)

lemma layer_GF (l:ℕ) (u v:Vertex) :
  (∑ i:Color,∑ x:Point l, q l/((Fintype.card Color:ℝ)*Fintype.card (Point l))*(G (i,some ⟨l,x⟩) u*F (i,some ⟨l,x⟩) v)) =
   (-q l*baseCov u v+lam l*edgeCov l u v)/(Fintype.card Color:ℝ) := by
  let C := (Fintype.card Color:ℝ)
  let X := (Fintype.card (Point l):ℝ)
  have hc : 0<C := by dsimp [C];rw [card_color];exact mul_pos (by norm_num) (dpos 0)
  have hx : 0<X := by dsimp [X];rw [card_point];exact mul_pos (by norm_num) (dpos l)
  have he (i:Color) : (if active i l then X*(amp l)^2*∑ a:Layer l,V i l a u*U i l a v else 0)=
      X*(amp l)^2*(if active i l then ∑ a:Layer l,V i l a u*U i l a v else 0) := by split <;> simp
  change (∑ i:Color,∑ x:Point l,q l/(C*X)*(G (i,some ⟨l,x⟩) u*F (i,some ⟨l,x⟩) v)) = _
  simp_rw [←Finset.mul_sum,GF_moment]
  simp only [Finset.sum_add_distrib,←Finset.mul_sum]
  have hsum : (∑ i:Color, if active i l then (Fintype.card (Point l):ℝ)*(amp l)^2*∑ a:Layer l,V i l a u*U i l a v else 0) =
      X*(amp l)^2*(∑ i:Color, if active i l then ∑ a:Layer l,V i l a u*U i l a v else 0) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact he i
  rw [root_pair,hsum,noise_pair]
  change q l/(C*X)*(-X*baseCov u v+X*(amp l)^2*edgeCov l u v)=_
  have H := amp_sq l
  calc
    _ = (-q l*baseCov u v+(q l*(amp l)^2)*edgeCov l u v)/C := by
      field_simp [hc.ne',hx.ne']
      <;> ring
    _ = _ := by rw [H]

lemma edge_sum (k:ℕ) :
  ∑' l:ℕ,lam l*((if k=l then 64 else 0) - (if k=l+1 then 1 else 0)) =
    if k=0 then 64*lam 0 else 0 := by
  cases k with
  | zero=>
    rw [tsum_eq_single 0 (fun l h=>by simp [Ne.symm h]),if_pos rfl];norm_num;ring
  | succ k=>
    rw [if_neg (by omega : k+1≠0)]
    rw [tsum_eq_sum (s:={k,k+1}) (fun l hl=>by
      have h₁ : k+1≠l := by intro h; exact hl (by simp [←h])
      have h₂ : k+1≠l+1 := by intro h; exact hl (by simp [show l=k by omega])
      simp only [if_neg h₁,if_neg h₂,sub_self,mul_zero])]
    rw [Finset.sum_insert (by simp),Finset.sum_singleton]
    simp [show k+1≠k by omega]
    have h := lam_succ k
    linarith

lemma edge_sum_summable (k:ℕ) : Summable (fun l:ℕ=>lam l*((if k=l then 64 else 0) - (if k=l+1 then 1 else 0))) := by
  apply summable_of_ne_finset_zero (s:={k,k-1})
  intro l hl
  have h₁ : k≠l := by intro h;exact hl (by simp [←h])
  have h₂ : k≠l+1 := by intro h;exact hl (by simp [show k-1=l by omega])
  simp [h₁,h₂]

lemma GF_zero (u v:Vertex) : ∑' s:State,weight s*G s u*F s v=0 := by
  have hs : Summable (fun s:State=>weight s*(G s u*F s v)) := (summable_GF u v).congr (fun _=>by ring)
  have hfun : (fun s:State=>weight s*G s u*F s v)=(fun s=>weight s*(G s u*F s v)) := by funext s;ring
  rw [hfun,weighted_layers _ hs]
  simp_rw [layer_GF]
  by_cases h:u=v
  · subst v
    let k:=u.2.1
    let C:ℝ := Fintype.card Color
    let A:ℝ := 2*Fintype.card Rest
    have H (l:ℕ) : (-q l*baseCov u u+lam l*edgeCov l u u)/C =
       (-(if k=0 then 2 else 0)/C)*q l+(A/C)*(lam l*((if k=l then 64 else 0)-(if k=l+1 then 1 else 0))) := by
      simp only [baseCov,edgeCov,k,A,true_and,if_true]
      ring
    change (∑' l:ℕ,(-q l*baseCov u u+lam l*edgeCov l u u)/C)=0
    simp_rw [H]
    have hq0 : HasSum q 1 := weight_mass
    have hq : Summable (fun l:ℕ => (-(if k=0 then (2:ℝ) else 0)/C)*q l) := hq0.summable.mul_left _
    have he: Summable (fun l:ℕ=>(A/C)*(lam l*((if k=l then 64 else 0)-(if k=l+1 then 1 else 0)))) := (edge_sum_summable k).mul_left _
    rw [Summable.tsum_add hq he,tsum_mul_left,tsum_mul_left,hq0.tsum_eq,edge_sum]
    by_cases hk:k=0
    · simp only [hk,if_true,A,C,card_rest,card_color,lam]
      have hd: d 0≠0 := (dpos 0).ne'
      field_simp [hd]
      <;> ring
    · simp [hk]
  · simp only [baseCov,edgeCov,h,false_and,if_false,mul_zero,zero_add,zero_div,tsum_zero]

theorem centered : Centered weight F G := ⟨summable_F,summable_G,summable_GF,F_zero,G_zero,GF_zero⟩
theorem kernelIdentities : KernelIdentities weight p := identities total_weight.summable total_weight.tsum_eq centered
end
end CompactChain
