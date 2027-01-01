import Characters
open Set Filter Topology
noncomputable section
namespace Stroethoff
def coords (m:M) : HInf→ℂ := fun f=>m f
lemma coords_inj : Function.Injective coords := by
  intro a b h; exact AlgHom.ext (fun f=>congrFun h f)
lemma coords_embedding : IsEmbedding coords := ⟨⟨rfl⟩,coords_inj⟩
def IsCharacter (g:HInf→ℂ) : Prop :=
  g 0=0 ∧ g 1=1 ∧ (∀ x y,g (x+y)=g x+g y) ∧ (∀ x y,g (x*y)=g x*g y) ∧
  (∀ c:ℂ,g (algebraMap ℂ HInf c)=c)
lemma range_chars : range coords={g | IsCharacter g} := by
  ext g
  constructor
  · rintro ⟨m,rfl⟩
    exact ⟨map_zero _,map_one _,map_add _,map_mul _,m.commutes⟩
  · rintro ⟨h0,h1,ha,hm,hc⟩
    let m : M := {
      toFun := g
      map_zero' := h0
      map_one' := h1
      map_add' := ha
      map_mul' := hm
      commutes' := hc }
    exact ⟨m,rfl⟩
lemma closed_char_range : IsClosed (range coords) := by
  rw [range_chars]
  have E : {g | IsCharacter g} =
      {g : HInf → ℂ | g 0=0} ∩ {g | g 1=1} ∩
      (⋂ x:HInf,⋂ y:HInf,{g | g (x+y)=g x+g y}) ∩
      (⋂ x:HInf,⋂ y:HInf,{g | g (x*y)=g x*g y}) ∩
      (⋂ c:ℂ,{g | g (algebraMap ℂ HInf c)=c}) := by ext g; simp [IsCharacter,and_assoc]
  rw [E]
  have H0 : IsClosed {g : HInf→ℂ | g 0=0} := isClosed_eq (continuous_apply _) continuous_const
  have H1 : IsClosed {g : HInf→ℂ | g 1=1} := isClosed_eq (continuous_apply _) continuous_const
  have Ha : IsClosed (⋂ x:HInf,⋂ y:HInf,{g : HInf→ℂ | g (x+y)=g x+g y}) :=
    isClosed_iInter fun x=>isClosed_iInter fun y=>isClosed_eq (continuous_apply _) ((continuous_apply (A:=fun _ : HInf=>ℂ) x).add (continuous_apply y))
  have Hm : IsClosed (⋂ x:HInf,⋂ y:HInf,{g : HInf→ℂ | g (x*y)=g x*g y}) :=
    isClosed_iInter fun x=>isClosed_iInter fun y=>isClosed_eq (continuous_apply _) ((continuous_apply (A:=fun _ : HInf=>ℂ) x).mul (continuous_apply y))
  have Hc : IsClosed (⋂ c:ℂ,{g : HInf→ℂ | g (algebraMap ℂ HInf c)=c}) :=
    isClosed_iInter fun c=>isClosed_eq (continuous_apply _) continuous_const
  exact (((H0.inter H1).inter Ha).inter Hm).inter Hc
lemma compact_char (C:CoronaInput) : CompactSpace M := by
  choose B hB using hf_bounded
  let K : Set (HInf→ℂ) := {g | ∀ f:HInf, g f∈Metric.closedBall (0:ℂ) (B f)}
  have hK : IsCompact K := isCompact_pi_infinite (fun f=>isCompact_closedBall _ _)
  have hsub : range coords ⊆ K := by
    rintro _ ⟨m,rfl⟩
    intro f
    simpa [coords,Metric.mem_closedBall,dist_zero_right] using char_bound C f (B f) (hB f) m
  have hc := hK.of_isClosed_subset closed_char_range hsub
  refine ⟨coords_embedding.isCompact_iff.mpr ?_⟩
  simpa only [image_univ] using hc
end Stroethoff
