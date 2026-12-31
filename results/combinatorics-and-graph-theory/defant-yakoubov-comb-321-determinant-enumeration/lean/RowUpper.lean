import TwoRow
import UpperAux

namespace DY
open Finset Function
noncomputable section

def downLabel {s} (p:GoodPerm (alphaEdges s 2)) (w:excedanceValues p.val) : Label s :=
  ⟨w.val.val-s,by
    have hh:w.val.val<s*2:=w.val.isLt
    have hs:=alpha_tail p w.val w.prop
    omega⟩

def downSet {s} (p:GoodPerm (alphaEdges s 2)) : Finset (Label s) :=
  (excedanceValues p.val).attach.image (downLabel p)

theorem top_downLabel {s} (p:GoodPerm (alphaEdges s 2)) (w:excedanceValues p.val) :
    topEmbed s (downLabel p w)=w.val := by
  apply Fin.ext
  change s+(w.val.val-s)=w.val.val
  have hs:=alpha_tail p w.val w.prop
  omega

theorem top_downSet {s} (p:GoodPerm (alphaEdges s 2)) :
    topSet (downSet p)=excedanceValues p.val := by
  ext a
  constructor
  · intro ha
    obtain ⟨v,hv,rfl⟩:=mem_map.mp ha
    obtain ⟨w,_,rfl⟩:=mem_image.mp hv
    rw [top_downLabel]
    exact w.prop
  · intro ha
    refine mem_map.mpr ⟨downLabel p ⟨a,ha⟩,?_,top_downLabel p ⟨a,ha⟩⟩
    exact mem_image.mpr ⟨⟨a,ha⟩,mem_attach _ _,rfl⟩

theorem exc_pos_card {N} (p:Perm N) :
    (excPositions p).card=(excedanceValues p).card :=
  card_image_of_injective _ p.injective

theorem down_card {s} (p:GoodPerm (alphaEdges s 2)) :
    (downSet p).card=(excPositions p.val).card := by
  rw [←top_card (downSet p),top_downSet,exc_pos_card]

/-- Recover any 321-avoiding permutation uniquely from the sets of
canonical values and their positions. -/
theorem match_recover_sets {N} (p:Perm N) (hA:Avoid321 p) :
    matchPerm (excedanceValues p) (excPositions p) (exc_pos_card p).symm=p := by
  let W:=excedanceValues p
  let I:=excPositions p
  have hc:W.card=I.card:=(exc_pos_card p).symm
  have hclass (a:Label N):p a∈I↔a∈W:=by
    constructor
    · intro h
      obtain ⟨b,hb,hba⟩:=mem_image.mp h
      rw [←p.injective hba]
      exact hb
    · intro ha; exact mem_image_of_mem p ha
  change matchPerm W I hc=p
  apply Equiv.ext
  intro a
  by_cases ha:a∈W
  · rw [matchPerm_mem W I hc ha]
    symm
    exact matchSet_unique W I hc (fun b=>p b)
      (fun b hb=>(hclass b).2 hb) (fun b c hb hc hbc=>excedance_mono p hA hb hbc) ⟨a,ha⟩
  · rw [matchPerm_notMem W I hc ha]
    symm
    refine matchSet_unique Wᶜ Iᶜ _ (fun b=>p b) ?_ ?_ ⟨a,mem_compl.mpr ha⟩
    · intro b hb
      exact mem_compl.mpr (fun hh=>mem_compl.mp hb ((hclass b).1 hh))
    · intro b c hb hc hbc
      exact complement_mono p (mem_compl.mp hc) hbc

theorem matchPerm_congr {N} (W W' I I':Finset (Label N))
    (h:W.card=I.card) (h':W'.card=I'.card) (hw:W=W') (hi:I=I') :
    matchPerm W I h=matchPerm W' I' h' := by subst W'; subst I'; rfl

theorem pair_inj_actual {s} (p q:GoodPerm (alphaEdges s 2))
    (hw:downSet p=downSet q) (hi:excPositions p.val=excPositions q.val) : p=q := by
  have he:=congrArg topSet hw
  rw [top_downSet,top_downSet] at he
  apply Subtype.ext
  rw [←match_recover_sets p.val p.prop.1,←match_recover_sets q.val q.prop.1]
  exact matchPerm_congr _ _ _ _ _ _ he hi

theorem row_upper (s:ℕ) : countGood (alphaEdges s 2)≤(3*s).choose s :=
  CombAux.upper downSet (fun p=>excPositions p.val) down_card pair_inj_actual

/-- Identity permutation is a valid linear extension and avoids 321;
in particular the logarithmic growth proof never takes log 0. -/
theorem count_positive {N} (R:Constraints N) (hR:Natural R) : 0<countGood R := by
  haveI : Nonempty (GoodPerm R) := ⟨⟨Equiv.refl _,⟨by
    intro a b c hab hbc hcb hba
    exact (not_lt_of_gt hbc) hcb,fun a b h=>hR a b h⟩⟩⟩
  exact Fintype.card_pos

end
end DY
