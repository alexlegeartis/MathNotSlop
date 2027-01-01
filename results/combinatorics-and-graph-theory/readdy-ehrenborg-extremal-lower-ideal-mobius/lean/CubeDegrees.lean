import CubeRank
import Up
import DownOnto

noncomputable section
open Finset
namespace Readdy
attribute [local instance] Classical.propDecidable
variable {r n : ℕ}

lemma cube_up_bot : upDegree (cubeData r n) 0 (⊥ : Cube r n) = (rankSet (cubeData r n) 1).card := by
  unfold upDegree
  congr 1
  ext y
  simp [adjacent,mem_rankSet]

lemma cube_down_one {y : Cube r n} (hy : cubeRank y=1) : downDegree (cubeData r n) 0 y=1 := by
  have he : univ.filter (fun x=>adjacent (cubeData r n) 0 x y) = {⊥} := by
    ext x; simp only [mem_filter,mem_univ,true_and,mem_singleton,adjacent,cubeData_rank,zero_add,hy]
    rw [←cubeData_rank r n x,rank_zero_iff]
    exact ⟨And.left,fun h=>⟨h,by rw [h]; exact bot_le⟩⟩
  rw [downDegree,he,card_singleton]

lemma cube_up_coe (f : String r n) :
    upDegree (cubeData r n) (starCount f+1) (f:Cube r n) = n-starCount f := by
  classical
  let p := fun y : Cube r n => adjacent (cubeData r n) (starCount f+1) (f:Cube r n) y
  let F : {i : Fin n // i∉stars f} → {y // p y} := fun i=>
    ⟨(Function.update f i.val Symbol.star : String r n), by
      have H := make_star f i.val (fun h=>i.property ((mem_stars f _).mpr h))
      change starCount f+1=starCount f+1 ∧ cubeRank ((Function.update f i.val Symbol.star : String r n):Cube r n)=starCount f+1+1 ∧ (f:Cube r n)≤_
      exact ⟨rfl,by rw [cubeRank_coe,H.2],WithBot.coe_le_coe.mpr H.1⟩⟩
  have hb : Function.Bijective F := by
    constructor
    · intro a b h
      apply Subtype.ext
      exact up_inj f (fun h=>a.property ((mem_stars f _).mpr h)) (fun h=>b.property ((mem_stars f _).mpr h))
        (WithBot.coe_injective (congrArg Subtype.val h))
    · rintro ⟨y,hy⟩
      have H : cubeRank y=starCount f+1+1 ∧ (f:Cube r n)≤y := hy.2
      cases y with
      | none => have H' := H.1; change 0=starCount f+1+1 at H'; omega
      | some g =>
        have hle : f≤g := WithBot.coe_le_coe.mp H.2
        have hr : starCount g=starCount f+1 := by have H' := H.1; change starCount g+1=starCount f+1+1 at H'; omega
        obtain ⟨i,hi,he⟩:=single_new_star hle hr
        refine ⟨⟨i,fun hm=>hi ((mem_stars f _).mp hm)⟩,Subtype.ext ?_⟩
        exact congrArg (fun z : String r n => (z:Cube r n)) he.symm
  have hc := (Fintype.card_congr (Equiv.ofBijective F hb)).symm
  rw [card_pred,Fintype.card_subtype_compl (fun i:Fin n=>i∈stars f)] at hc
  change (univ.filter p).card = Fintype.card (Fin n)-Fintype.card {i:Fin n // i∈stars f} at hc
  rw [Fintype.card_fin,Fintype.card_coe] at hc
  exact hc

lemma cube_down_coe (g : String r n) (j:ℕ) (hg : starCount g=j+1) :
    downDegree (cubeData r n) (j+1) (g:Cube r n)= (j+1)*r := by
  classical
  let p := fun x : Cube r n => adjacent (cubeData r n) (j+1) x (g:Cube r n)
  let F : (↥(stars g)) × Fin r → {x // p x} := fun a=>
    ⟨(lowerAt g a:Cube r n),by
      have H:=lowerAt_ok g a
      change starCount (lowerAt g a)+1=j+1 ∧ starCount g+1=j+1+1 ∧ (lowerAt g a:Cube r n)≤(g:Cube r n)
      exact ⟨H.2.trans hg,by rw [hg],WithBot.coe_le_coe.mpr H.1⟩⟩
  have hb : Function.Bijective F := by
    constructor
    · intro a b h
      exact lowerAt_inj g (WithBot.coe_injective (congrArg Subtype.val h))
    · rintro ⟨x,hx⟩
      have H : cubeRank x=j+1 ∧ (x:Cube r n)≤(g:Cube r n) := ⟨hx.1,hx.2.2⟩
      cases x with
      | none => have H' := H.1; change 0=j+1 at H'; omega
      | some f =>
        have hle : f≤g := WithBot.coe_le_coe.mp H.2
        have hr : starCount f+1=starCount g := H.1.trans hg.symm
        obtain ⟨a,ha⟩:=lowerAt_onto hle hr
        exact ⟨a,Subtype.ext (congrArg (fun z : String r n=>(z:Cube r n)) ha)⟩
  have hc := (Fintype.card_congr (Equiv.ofBijective F hb)).symm
  rw [card_pred,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin] at hc
  change (univ.filter p).card=starCount g*r at hc
  rw [hg] at hc
  exact hc

lemma cube_biregular (hr : 0<r) {i:ℕ} (hi:i<n+1) : biregular (cubeData r n) i := by
  cases i with
  | zero =>
    refine ⟨(rankSet (cubeData r n) 1).card,1,(cube_rank_nonempty hr (by omega)).card_pos,zero_lt_one,?_,?_⟩
    · intro x hx
      have h := (mem_rankSet (cubeData r n) 0 x).mp hx
      rw [(rank_zero_iff _ _).mp h]; exact cube_up_bot
    · intro y hy
      exact cube_down_one ((mem_rankSet (cubeData r n) 1 y).mp hy)
  | succ j =>
    refine ⟨n-j,(j+1)*r,by omega,Nat.mul_pos (by omega) hr,?_,?_⟩
    · intro x hx
      have h:= (mem_rankSet (cubeData r n) (j+1) x).mp hx
      cases x with
      | none => change 0=j+1 at h; omega
      | some f =>
        change starCount f+1=j+1 at h
        have he : starCount f=j := by omega
        have H := cube_up_coe f
        rw [he] at H; exact H
    · intro y hy
      have h:= (mem_rankSet (cubeData r n) (j+1+1) y).mp hy
      cases y with
      | none => change 0=j+1+1 at h; omega
      | some g =>
        change starCount g+1=j+1+1 at h
        exact cube_down_coe g j (by omega)
end Readdy
