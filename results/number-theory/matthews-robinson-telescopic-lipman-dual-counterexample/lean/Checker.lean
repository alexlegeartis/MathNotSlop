import Data
namespace MR
noncomputable section

lemma demand_eq (i:ℕ) (r s:R):demand (row i) r s=demandNat i r.val s.val := by
  have E:s=0 ↔ s.val=0:=⟨fun h=>by simp [h],fun h=>Fin.ext h⟩
  unfold demand demandNat posHeight
  change heightNat i ((r.val+s.val)%77) -
    ((if s=0 then 1 else heightNat i s.val)+(r.val+s.val)/77) = _
  by_cases h:s=0
  · rw [if_pos h,if_pos (E.mp h)]
  · rw [if_neg h,if_neg (fun h' => h (E.mpr h'))]

lemma fold_max_le (l:List ℕ) (f:ℕ→ℕ) (a q:ℕ) :
    l.foldl (fun a s=>max a (f s)) a≤q ↔ a≤q ∧ ∀ s∈l,f s≤q:=by
  induction l generalizing a with
  | nil=>simp
  | cons x xs ih=>
    rw [List.foldl_cons,ih,max_le_iff]
    simp [and_assoc,or_imp,forall_and]

lemma maxNat_le_iff (i r q:ℕ) : maxNat i r≤q ↔ ∀ s:R,demandNat i r s.val≤q:=by
  rw [maxNat,fold_max_le]
  simp only [zero_le,true_and,List.mem_range]
  exact ⟨fun H s=>H s.val s.isLt,fun H s hs=>H ⟨s,hs⟩⟩

lemma step_eq_maxNat (i:ℕ) (r:R) : step (row i) r=maxNat i r.val := by
  apply le_antisymm
  · rw [step_le_iff]
    have H: ∀ s:R,demandNat i r.val s.val≤maxNat i r.val:=(maxNat_le_iff _ _ _).mp le_rfl
    intro s
    rw [demand_eq]
    exact H s
  · rw [maxNat_le_iff]
    have H: ∀ s:R,demand (row i) r s≤step (row i) r:=(step_le_iff _ _ _).mp le_rfl
    intro s
    rw [←demand_eq]
    exact H s

lemma checkRow_sound (i:ℕ) (H:checkRow i=true) : ∀ r:R,step (row i) r=row (i+1) r :=by
  intro r
  rw [step_eq_maxNat]
  unfold checkRow at H
  have E: (maxNat i r.val == heightNat (i+1) r.val)=true:=
    List.all_eq_true.mp H _ (List.mem_range.mpr r.isLt)
  exact Nat.beq_eq_true_eq _ _ ▸ E

end
end MR
