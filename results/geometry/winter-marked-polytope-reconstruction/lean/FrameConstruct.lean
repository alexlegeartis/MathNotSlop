import FrameBase
open scoped BigOperators
namespace Winter
noncomputable section

/-- Assemble the ridge frame from standard affine-span completion and
    orthogonal projection. The nonopposite rays and full spanning identity
    are checked, as is the positive side of each ray in FrameBase. -/
theorem ridge_structure (rp0 : RidgePairInput) (op : OrthogonalProjectionInput)
    (fs : FacetSpanInput) (rs : RidgeSpanInput) : RidgeStructureInput := by
  refine ⟨rp0,?_⟩
  intro V _ _ d p F G hp hr rp hrel
  have hex (b : Bool) := Finset.exists_of_ssubset (rp.2.1 b).2
  let i (b : Bool) := Classical.choose (hex b)
  have hi (b : Bool) : i b ∈ G b ∧ i b ∉ F := Classical.choose_spec (hex b)
  let ray (b : Bool) := Classical.choice
    (ray_data op fs hp (facet_of_ridge hr rp b) hrel (i b) (hi b).1 (hi b).2)
  have hn : 0 < r2 ((ray false).u+(ray true).u) := by
    obtain ⟨a,c,hc⟩ := hr.1
    have hc0 := (support_slack hrel hc).2.mpr (Finset.Subset.refl F)
    subst c
    have hz : ∀ j ∈ F, ip a (p j)=0 := fun j hj => (hc j).2.mp hj
    have hneg (b : Bool) : ip a (ray b).u < 0 := by
      have hh : ip a (p (i b))<0 := lt_of_le_of_ne (hc _).1
        (fun h => (hi b).2 ((hc _).2.mpr h))
      rw [(ray b).decomp _ (hi b).1,ip_add,ip_supported_zero hz ((ray b).supp _ (hi b).1),
        zero_add,ip_sm] at hh
      exact neg_of_mul_neg_right hh ((ray b).positive _ (hi b).1 (hi b).2).le
    have hne : (ray false).u+(ray true).u ≠ 0 := by
      intro hh
      have hsum : ip a ((ray false).u+(ray true).u) = ip a (ray false).u+ip a (ray true).u :=
        ip_add _ _ _
      rw [hh] at hsum
      have h0 : ip a (0 : Pt d)=0 := by simp [ip]
      rw [h0] at hsum
      linarith [hneg false,hneg true]
    exact lt_of_le_of_ne (r2_nonneg _) (Ne.symm (fun h => hne (r2_eq_zero.mp h)))
  refine ⟨{
    u := fun b => (ray b).u
    unit := fun b => (ray b).unit
    orth := fun b => (ray b).orth
    notOpposite := hn
    w := fun b => (ray b).w
    lam := fun b => (ray b).lam
    supp := fun b => (ray b).supp
    nonneg := fun b => (ray b).nonneg
    positive := fun b => (ray b).positive
    decomp := fun b => (ray b).decomp
    span := ?_ }⟩
  intro k
  obtain ⟨w,a,b,hw,hde⟩ := rs p F G hp hr rp hrel
    (i false) (hi false).1 (hi false).2 (i true) (hi true).1 (hi true).2 k
  let W := w+(fun j => a*(ray false).w (i false) j)+
    (fun j => b*(ray true).w (i true) j)
  refine ⟨W,a*(ray false).lam (i false),b*(ray true).lam (i true),?_,?_⟩
  · intro j hj
    simp [W,hw j hj,(ray false).supp _ (hi false).1 j hj,
      (ray true).supp _ (hi true).1 j hj]
  · rw [hde,(ray false).decomp _ (hi false).1,(ray true).decomp _ (hi true).1,
      sm_add,sm_add,sm_sm,sm_sm,show W=w+(fun j => a*(ray false).w (i false) j)+
        (fun j => b*(ray true).w (i true) j) from rfl,combo_add,combo_add,
      combo_sm p ((ray false).w (i false)) a,combo_sm p ((ray true).w (i true)) b]
    abel
end
end Winter
