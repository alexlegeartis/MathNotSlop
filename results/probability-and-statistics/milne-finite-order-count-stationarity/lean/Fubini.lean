import Density
namespace MFC
open scoped BigOperators ENNReal Matrix
open MeasureTheory Set Matrix
noncomputable section

def moment {k:ℕ} (v:Fin k→ℝ→ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j=>∫ x, g i x*v j x

def GoodTest {k:ℕ} (v:Fin k→ℝ→ℝ) : Prop :=
  (∀ j,Measurable (v j)) ∧ ∀ j s, |v j s|≤1

lemma g_mul_integrable {k:ℕ} {v:Fin k→ℝ→ℝ} (hv:GoodTest v)
    (i j:Fin k) : Integrable (fun s=>g i s * v j s) volume :=
  (g_integrable i).mul_bdd (hv.1 j).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun s=>by simpa [Real.norm_eq_abs] using hv.2 j s))

lemma prod_gv_integrable {k:ℕ} (v:Fin k→ℝ→ℝ) (hv:GoodTest v)
    (σ:Equiv.Perm (Fin k)) :
    Integrable (fun x:Fin k→ℝ=>∏ j,g (σ j) (x j)*v j (x j)) volume :=
  Integrable.fintype_prod (f:=fun j s=>g (σ j) s * v j s)
    (fun j=>g_mul_integrable hv (σ j) j)

lemma h_mul_prod_eq {k:ℕ} (v:Fin k→ℝ→ℝ) (x:Fin k→ℝ) :
    h x * (∏ j,v j (x j)) =
      ∑ σ:Equiv.Perm (Fin k), (↑↑(Equiv.Perm.sign σ):ℝ) *
        ∏ j,g (σ j) (x j)*v j (x j) := by
  simp only [h,Matrix.det_apply',Matrix.of_apply,Finset.sum_mul,Finset.prod_mul_distrib]
  apply Finset.sum_congr rfl
  intro σ _
  ring

lemma h_mul_prod_integrable {k:ℕ} (v:Fin k→ℝ→ℝ) (hv:GoodTest v) :
    Integrable (fun x:Fin k→ℝ=>h x*(∏ j,v j (x j))) volume := by
  simp_rw [h_mul_prod_eq]
  exact integrable_finsetSum _ (fun σ _=>(prod_gv_integrable v hv σ).const_mul _)

lemma int_h_prod {k:ℕ} (v:Fin k→ℝ→ℝ) (hv:GoodTest v) :
    ∫ x:Fin k→ℝ,h x*(∏ j,v j (x j)) = (moment v).det := by
  simp_rw [h_mul_prod_eq]
  rw [integral_finsetSum _ (fun σ _=>(prod_gv_integrable v hv σ).const_mul _)]
  simp only [moment,Matrix.det_apply',Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro σ _
  rw [integral_const_mul,integral_fintype_prod_volume_eq_prod (f:=fun j s=>g (σ j) s*v j s)]

lemma one_good (k:ℕ) : GoodTest (fun _ : Fin k => fun _ : ℝ => (1:ℝ)) :=
  ⟨fun _=>measurable_const,fun _ _=>by norm_num⟩

lemma h_integrable (k:ℕ) : Integrable (@h k) volume := by
  simpa using h_mul_prod_integrable _ (one_good k)

lemma int_h_zero (k:ℕ) (hk:0<k) : ∫ x:Fin k→ℝ,h x=0 := by
  have E:=int_h_prod _ (one_good k)
  simp only [Finset.prod_const_one,mul_one] at E
  rw [E]
  apply Matrix.det_eq_zero_of_column_eq_zero (⟨0,hk⟩:Fin k)
  intro i
  simp [moment,int_g_zero]

lemma moment_column_one {k:ℕ} (v:Fin k→ℝ→ℝ) (j:Fin k) (hj:∀ s,v j s=1) :
    (moment v).det=0 := by
  apply Matrix.det_eq_zero_of_column_eq_zero j
  intro i
  simp [moment,hj,int_g_zero]

lemma int_signed_delta {k:ℕ} (hk:0<k) (v:Fin k→ℝ→ℝ) (hv:GoodTest v) :
    (∫ x:Fin k→ℝ, ((∏ j,v j (x j))-1) * (eps k*h x)) =
      eps k*(moment v).det := by
  have H : (fun x:Fin k→ℝ=>((∏ j,v j (x j))-1) * (eps k*h x)) =
      fun x=>eps k*(h x*(∏ j,v j (x j))-h x) := by
    funext x
    ring
  rw [H,integral_const_mul,integral_sub (h_mul_prod_integrable v hv) (h_integrable k),
    int_h_prod v hv,int_h_zero k hk,sub_zero]

end
end MFC

