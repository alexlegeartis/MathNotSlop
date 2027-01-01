import Forest
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.FieldSimp
namespace CompactChain
noncomputable section
abbrev ActiveData := Σ l : ℕ, Color × Point l
def addPoint (a : ActiveData) : State := (a.2.1,some ⟨a.1,a.2.2⟩)
lemma add_inj : Function.Injective addPoint := by
  rintro ⟨l,i,x⟩ ⟨k,j,y⟩ h
  simp [addPoint] at h
  obtain ⟨rfl,rfl,h⟩ := h
  cases h
  rfl
lemma null_extra (s : State) (hs : s ∉ Set.range addPoint) : weight s = 0 := by
  rcases s with ⟨i,_|⟨l,x⟩⟩
  · rfl
  exact (hs ⟨⟨l,i,x⟩,rfl⟩).elim
lemma total_weight : HasSum weight 1 := by
  apply (add_inj.hasSum_iff null_extra).mp
  have H (l : ℕ) : (∑' a : Color × Point l, weight (addPoint ⟨l,a⟩)) = q l := by
    rw [tsum_fintype]
    change (∑ _ : Color × Point l, q l / ((Fintype.card Color : ℝ) * Fintype.card (Point l))) = _
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_prod,Nat.cast_mul,
      card_color,card_point]
    have h₁ := dpos 0
    have h₂ := dpos l
    field_simp
  have hq : HasSum q 1 := weight_mass
  have hs : Summable (weight ∘ addPoint) := by
    apply (summable_sigma_of_nonneg (f := weight ∘ addPoint)
      (fun a => weight_nonneg (addPoint a))).mpr
    refine ⟨fun _ => Summable.of_finite,?_⟩
    simp only [Function.comp_apply,H]
    exact hq.summable
  have he := hs.tsum_sigma
  simp only [Function.comp_apply,H,hq.tsum_eq] at he
  convert hs.hasSum using 1
  exact he.symm

lemma weighted_layers (f : State → ℝ) (hf : Summable (fun s => weight s * f s)) :
    (∑' s, weight s * f s) = ∑' l : ℕ, ∑ i : Color, ∑ x : Point l,
      q l / ((Fintype.card Color : ℝ) * Fintype.card (Point l)) * f (i,some ⟨l,x⟩) := by
  have h0 : ∀ s, s ∉ Set.range addPoint → weight s * f s = 0 :=
    fun s h => by rw [null_extra s h,zero_mul]
  have h := (add_inj.hasSum_iff (f := fun s => weight s * f s) h0).mpr hf.hasSum
  rw [← h.tsum_eq,h.summable.tsum_sigma]
  apply tsum_congr
  intro l
  rw [tsum_fintype,Fintype.sum_prod_type]
  rfl
end
end CompactChain
