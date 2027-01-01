import Mass
import Forest
import Mathlib.Analysis.Normed.Group.InfiniteSum
namespace CompactChain
open scoped BigOperators
open Filter
noncomputable section

lemma root_abs (i:Color) (u:Vertex) : |rootVec i u|≤1 := by
  classical
  rw [rootVec,Finsupp.single_apply];split <;> simp [abs_sign]
lemma edge_eval_zero (i:Color) (l:ℕ) (u:Layer l) (v:Vertex)
  (h₁:l≠v.2.1) (h₂:l+1≠v.2.1) : U i l u v=0 ∧ V i l u v=0 := by
  classical
  have p : vert (other i) l u ≠ v := fun h=>h₁ (congrArg (fun z:Vertex=>z.2.1) h)
  have c : vert (other i) (l+1) (child u (branch i)) ≠ v := fun h=>h₂ (congrArg (fun z:Vertex=>z.2.1) h)
  simp [U,V,parentVec,childVec,Finsupp.add_apply,Finsupp.sub_apply,Finsupp.single_apply,p,c]
lemma noise_eval_zero (i:Color) (l:ℕ) (x:Point l) (v:Vertex) (h₁:l≠v.2.1) (h₂:l+1≠v.2.1) :
  noise U i (some ⟨l,x⟩) v=0 ∧ noise V i (some ⟨l,x⟩) v=0 := by
  by_cases h:active i l
  · simp [noise,h,Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul,(edge_eval_zero i l _ v h₁ h₂).1,(edge_eval_zero i l _ v h₁ h₂).2]
  · simp [noise,h]

lemma eventually_noise (u:Vertex) : ∀ᶠ s:State in cofinite, noise U s.1 s.2 u=0 ∧ noise V s.1 s.2 u=0 := by
  let n:=u.2.1
  let low : (Σ l:Fin (n+1),Color×Point l.val)→State := fun a=>(a.2.1,some ⟨a.1.val,a.2.2⟩)
  have hf : (Set.range low).Finite := Set.finite_range _
  filter_upwards [hf.eventually_cofinite_notMem] with s hs
  rcases s with ⟨i,_|⟨l,x⟩⟩
  · simp [noise]
  have hl : n<l := by
    by_contra! h
    exact hs ⟨⟨⟨l,by omega⟩,i,x⟩,rfl⟩
  exact noise_eval_zero i l x u (by dsimp [n] at hl;omega) (by dsimp [n] at hl;omega)

lemma summable_F (u:Vertex) : Summable (fun s:State=>weight s*F s u) := by
  have H : Summable (fun s:State=>weight s*rootVec s.1 u) := total_weight.summable.of_norm_bounded (fun s=>by
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (weight_nonneg s)]
    simpa using mul_le_mul_of_nonneg_left (root_abs s.1 u) (weight_nonneg s))
  apply H.congr_cofinite
  filter_upwards [eventually_noise u] with s hs
  simp [F,Finsupp.add_apply,hs.1]
lemma summable_G (u:Vertex) : Summable (fun s:State=>weight s*G s u) := by
  have H : Summable (fun s:State=>weight s*(-rootVec s.1 u)) := total_weight.summable.of_norm_bounded (fun s=>by
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (weight_nonneg s),abs_neg]
    simpa using mul_le_mul_of_nonneg_left (root_abs s.1 u) (weight_nonneg s))
  apply H.congr_cofinite
  filter_upwards [eventually_noise u] with s hs
  simp [G,Finsupp.add_apply,Finsupp.neg_apply,hs.2]
lemma summable_GF (u v:Vertex) : Summable (fun s:State=>weight s*G s u*F s v) := by
  have H : Summable (fun s:State=>weight s*(-rootVec s.1 u)*rootVec s.1 v) := total_weight.summable.of_norm_bounded (fun s=>by
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (weight_nonneg s),abs_neg]
    have he := mul_le_mul (root_abs s.1 u) (root_abs s.1 v) (abs_nonneg _) zero_le_one
    -- association handled by ring
    calc
      _ = weight s*(|rootVec s.1 u| * |rootVec s.1 v|) := by ring
      _ ≤ weight s*1 := by apply mul_le_mul_of_nonneg_left _ (weight_nonneg s);simpa using he
      _ = _ := mul_one _)
  apply H.congr_cofinite
  filter_upwards [eventually_noise u,eventually_noise v] with s hu hv
  simp [F,G,Finsupp.add_apply,Finsupp.neg_apply,hu.2,hv.1]
end
end CompactChain
