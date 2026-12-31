import BasePlane
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Lattice.Fold
namespace Nandakumar
noncomputable section
open Set
open scoped BigOperators
local instance (p : Prop) : Decidable p := Classical.propDecidable p
abbrev Tri := V×Bool
def vertexSet (t : Tri) : Finset V :=
  if t.2 then {t.1+e1+e2,t.1+e1,t.1+e2} else {t.1,t.1+e1,t.1+e2}
def Hull (p : V→P) (s : Finset V) : Set P :=
  {z | ∃ w : V→ℝ, (∀ v∈s,0≤w v) ∧ (∑ v∈s,w v)=1 ∧ z=∑ v∈s,w v • p v}
def Cell (t : Tri) : Set P := {z |
  let a:=z.1-(t.1.1:ℝ)
  let b:=z.2-(t.1.2:ℝ)
  0≤a ∧ a≤1 ∧ 0≤b ∧ b≤1 ∧ (if t.2 then 1≤a+b else a+b≤1)}
lemma gp_e1 (v : V) : gp (v+e1)=gp v+(1,0) := by ext <;> simp [gp,e1]
lemma gp_e2 (v : V) : gp (v+e2)=gp v+(0,1) := by ext <;> simp [gp,e2]
lemma gp_e12 (v : V) : gp (v+e1+e2)=gp v+(1,1) := by ext <;> simp [gp,e1,e2] <;> ring
lemma corner_ne1 (v : V) : v≠v+e1 := by intro h; have H:=congrArg Prod.fst h; simp [e1] at H
lemma corner_ne2 (v : V) : v≠v+e2 := by intro h; have H:=congrArg Prod.snd h; simp [e2] at H
lemma corner_ne12 (v : V) : v+e1≠v+e2 := by intro h; have H:=congrArg Prod.fst h; simp [e1,e2] at H
lemma corner_top_ne1 (v : V) : v+e1+e2≠v+e1 := by intro h; have H:=congrArg Prod.snd h; simp [e1,e2] at H
lemma corner_top_ne2 (v : V) : v+e1+e2≠v+e2 := by intro h; have H:=congrArg Prod.fst h; simp [e1,e2] at H
lemma vertices_card (t : Tri) : (vertexSet t).card=3 := by
  rcases t with ⟨v,b⟩
  cases b
  · rw [show vertexSet (v,false) = {v,v+e1,v+e2} by simp [vertexSet]]
    exact Finset.card_eq_three.mpr ⟨v,v+e1,v+e2,corner_ne1 v,corner_ne2 v,corner_ne12 v,rfl⟩
  · rw [show vertexSet (v,true) = {v+e1+e2,v+e1,v+e2} by simp [vertexSet]]
    exact Finset.card_eq_three.mpr ⟨v+e1+e2,v+e1,v+e2,corner_top_ne1 v,corner_top_ne2 v,corner_ne12 v,rfl⟩
lemma sum_three {M : Type*} [AddCommMonoid M] (g : V→M) {a b c : V}
    (hab : a≠b) (hac : a≠c) (hbc : b≠c) :
    (∑ v∈({a,b,c}:Finset V),g v)=g a+g b+g c := by
  simp [hab,hac,hbc,add_assoc]

lemma hull_three (p : V→P) {a b c : V} (hab : a≠b) (hac : a≠c) (hbc : b≠c) (z : P) :
    z∈Hull p {a,b,c} ↔ ∃ A B C : ℝ, 0≤A ∧ 0≤B ∧ 0≤C ∧ A+B+C=1 ∧
      z=A•p a+B•p b+C•p c := by
  constructor
  · rintro ⟨w,hw,hs,hz⟩
    refine ⟨w a,w b,w c,hw a (by simp),hw b (by simp),hw c (by simp),?_,?_⟩
    · simpa [hab,hac,hbc,add_assoc] using hs
    · simpa [hab,hac,hbc,add_assoc] using hz
  · rintro ⟨A,B,C,hA,hB,hC,hS,hz⟩
    let w : V→ℝ := fun v=>if v=a then A else if v=b then B else C
    refine ⟨w,?_,?_,?_⟩
    · intro v hv
      simp only [Finset.mem_insert,Finset.mem_singleton] at hv
      rcases hv with rfl|rfl|rfl <;> simp [w,hab,hac,hbc,Ne.symm hab,Ne.symm hac,Ne.symm hbc,hA,hB,hC]
    · simpa [w,hab,hac,hbc,Ne.symm hab,Ne.symm hac,Ne.symm hbc,add_assoc] using hS
    · simpa [w,hab,hac,hbc,Ne.symm hab,Ne.symm hac,Ne.symm hbc,add_assoc] using hz

lemma cell_eq_hull (t : Tri) : Cell t=Hull gp (vertexSet t) := by
  rcases t with ⟨v,b⟩
  cases b
  · ext z
    rw [show vertexSet (v,false) = {v,v+e1,v+e2} by simp [vertexSet],hull_three gp (corner_ne1 v) (corner_ne2 v) (corner_ne12 v)]
    constructor
    · intro h
      change 0≤z.1-(v.1:ℝ) ∧ z.1-(v.1:ℝ)≤1 ∧ 0≤z.2-(v.2:ℝ) ∧ z.2-(v.2:ℝ)≤1 ∧ z.1-(v.1:ℝ)+ (z.2-(v.2:ℝ))≤1 at h
      refine ⟨1-(z.1-(v.1:ℝ))-(z.2-(v.2:ℝ)),z.1-(v.1:ℝ),z.2-(v.2:ℝ),by linarith [h.2.2.2.2],h.1,h.2.2.1,by ring,?_⟩
      rw [gp_e1,gp_e2]
      apply Prod.ext <;> simp [gp] <;> ring
    · rintro ⟨A,B,C,hA,hB,hC,hS,rfl⟩
      rw [gp_e1,gp_e2]
      change _∈Cell (v,false)
      simp [Cell,gp]
      constructor <;> try nlinarith
      · nlinarith [congrArg (fun x:ℝ=>x*(v.1:ℝ)) hS]
      · constructor
        · nlinarith [congrArg (fun x:ℝ=>x*(v.1:ℝ)) hS]
        · constructor
          · nlinarith [congrArg (fun x:ℝ=>x*(v.2:ℝ)) hS]
          · constructor
            · nlinarith [congrArg (fun x:ℝ=>x*(v.2:ℝ)) hS]
            · nlinarith [congrArg (fun x:ℝ=>x*(v.1:ℝ)) hS,congrArg (fun x:ℝ=>x*(v.2:ℝ)) hS]
  · ext z
    rw [show vertexSet (v,true) = {v+e1+e2,v+e1,v+e2} by simp [vertexSet],
      hull_three gp (corner_top_ne1 v) (corner_top_ne2 v) (corner_ne12 v)]
    constructor
    · intro h
      change 0≤z.1-(v.1:ℝ) ∧ z.1-(v.1:ℝ)≤1 ∧ 0≤z.2-(v.2:ℝ) ∧ z.2-(v.2:ℝ)≤1 ∧ 1≤z.1-(v.1:ℝ)+ (z.2-(v.2:ℝ)) at h
      refine ⟨(z.1-(v.1:ℝ))+(z.2-(v.2:ℝ))-1,1-(z.2-(v.2:ℝ)),1-(z.1-(v.1:ℝ)),by linarith [h.2.2.2.2],
        by linarith [h.2.2.2.1],by linarith [h.2.1],by ring,?_⟩
      rw [gp_e12,gp_e1,gp_e2]
      apply Prod.ext <;> simp [gp] <;> ring
    · rintro ⟨A,B,C,hA,hB,hC,hS,rfl⟩
      rw [gp_e12,gp_e1,gp_e2]
      simp [Cell,gp]
      constructor <;> try nlinarith
      · nlinarith [congrArg (fun x:ℝ=>x*(v.1:ℝ)) hS]
      · constructor
        · nlinarith [congrArg (fun x:ℝ=>x*(v.1:ℝ)) hS]
        · constructor
          · nlinarith [congrArg (fun x:ℝ=>x*(v.2:ℝ)) hS]
          · constructor
            · nlinarith [congrArg (fun x:ℝ=>x*(v.2:ℝ)) hS]
            · nlinarith [congrArg (fun x:ℝ=>x*(v.1:ℝ)) hS,congrArg (fun x:ℝ=>x*(v.2:ℝ)) hS]

def chosenCell (x : P) : Tri :=
  let v : V := (⌊x.1⌋,⌊x.2⌋)
  (v, if (x.1-(v.1:ℝ))+(x.2-(v.2:ℝ))≤1 then false else true)
lemma chosen_mem (x : P) : x∈Cell (chosenCell x) := by
  unfold chosenCell Cell
  dsimp
  refine ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le,Int.fract_nonneg _,(Int.fract_lt_one _).le,?_⟩
  by_cases h : Int.fract x.1+Int.fract x.2≤1
  · simp [h]
  · simp [h,le_of_lt (lt_of_not_ge h)]

lemma cell_covers : (⋃ t : Tri, Cell t)=univ := by
  ext x; simp only [mem_iUnion,mem_univ,iff_true]
  exact ⟨chosenCell x,chosen_mem x⟩

def h0 (a b : ℝ) : ℝ := max 0 (1-max |a| (max |b| |a+b|))
def hat (x : P) (v : V) : ℝ := h0 (x.1-(v.1:ℝ)) (x.2-(v.2:ℝ))
lemma hat_nonneg (x : P) (v : V) : 0≤hat x v := le_max_left _ _
lemma h0_zero_left {a b : ℝ} (h : 1≤|a|) : h0 a b=0 :=
  max_eq_left (sub_nonpos.mpr (h.trans (le_max_left _ _)))
lemma h0_zero_right {a b : ℝ} (h : 1≤|b|) : h0 a b=0 :=
  max_eq_left (sub_nonpos.mpr (h.trans ((le_max_left _ _).trans (le_max_right _ _))))
lemma h0_zero_sum {a b : ℝ} (h : 1≤|a+b|) : h0 a b=0 :=
  max_eq_left (sub_nonpos.mpr (h.trans ((le_max_right _ _).trans (le_max_right _ _))))
lemma lower_hats {a b : ℝ} (ha : 0≤a) (hb : 0≤b) (hs : a+b≤1) :
    h0 a b=1-a-b ∧ h0 (a-1) b=a ∧ h0 a (b-1)=b ∧ h0 (a-1) (b-1)=0 := by
  refine ⟨?_,?_,?_,?_⟩
  · unfold h0
    rw [abs_of_nonneg ha,abs_of_nonneg hb,abs_of_nonneg (by linarith : 0≤a+b),
      max_eq_right (show b≤a+b by linarith),max_eq_right (show a≤a+b by linarith),
      max_eq_right (show 0≤1-(a+b) by linarith)]
    ring
  · unfold h0
    rw [abs_of_nonpos (by linarith : a-1≤0),abs_of_nonneg hb,abs_of_nonpos (by linarith : a-1+b≤0),
      max_eq_left (show max b (-(a-1+b))≤ -(a-1) from max_le (by linarith) (by linarith)),
      max_eq_right (show 0≤1- (-(a-1)) by linarith)]
    ring
  · unfold h0
    rw [abs_of_nonneg ha,abs_of_nonpos (by linarith : b-1≤0),abs_of_nonpos (by linarith : a+(b-1)≤0),
      max_eq_left (show -(a+(b-1))≤ -(b-1) by linarith),
      max_eq_right (show a≤ -(b-1) by linarith),
      max_eq_right (show 0≤1- (-(b-1)) by linarith)]
    ring
  · apply h0_zero_sum
    rw [abs_of_nonpos (by linarith)]
    linarith
lemma upper_hats {a b : ℝ} (ha : 0≤a) (ha' : a≤1) (hb : 0≤b) (hb' : b≤1) (hs : 1≤a+b) :
    h0 a b=0 ∧ h0 (a-1) b=1-b ∧ h0 a (b-1)=1-a ∧ h0 (a-1) (b-1)=a+b-1 := by
  refine ⟨?_,?_,?_,?_⟩
  · apply h0_zero_sum
    rwa [abs_of_nonneg (by linarith)]
  · unfold h0
    rw [abs_of_nonpos (by linarith : a-1≤0),abs_of_nonneg hb,abs_of_nonneg (by linarith : a-1+b≥0),
      max_eq_left (show a-1+b≤b by linarith),
      max_eq_right (show -(a-1)≤b by linarith),
      max_eq_right (show 0≤1-b by linarith)]
  · unfold h0
    rw [abs_of_nonneg ha,abs_of_nonpos (by linarith : b-1≤0),abs_of_nonneg (by linarith : a+(b-1)≥0),
      max_eq_left (show max (-(b-1)) (a+(b-1))≤a from max_le (by linarith) (by linarith)),
      max_eq_right (show 0≤1-a by linarith)]
  · unfold h0
    rw [abs_of_nonpos (by linarith : a-1≤0),abs_of_nonpos (by linarith : b-1≤0),
      abs_of_nonpos (by linarith : a-1+(b-1)≤0),
      max_eq_right (show -(b-1)≤ -(a-1+(b-1)) by linarith),
      max_eq_right (show -(a-1)≤ -(a-1+(b-1)) by linarith),
      max_eq_right (show 0≤1- (-(a-1+(b-1))) by linarith)]
    ring
lemma cell_box {t : Tri} {x : P} (hx : x∈Cell t) :
    (t.1.1:ℝ)≤x.1 ∧ x.1≤(t.1.1:ℝ)+1 ∧ (t.1.2:ℝ)≤x.2 ∧ x.2≤(t.1.2:ℝ)+1 := by
  change 0≤x.1-(t.1.1:ℝ) ∧ x.1-(t.1.1:ℝ)≤1 ∧ 0≤x.2-(t.1.2:ℝ) ∧ x.2-(t.1.2:ℝ)≤1 ∧ _ at hx
  exact ⟨by linarith [hx.1],by linarith [hx.2.1],by linarith [hx.2.2.1],by linarith [hx.2.2.2.1]⟩
lemma hat_out_box {t : Tri} {x : P} (hx : x∈Cell t) (v : V)
    (h : ¬(v.1=t.1.1∨v.1=t.1.1+1)∨¬(v.2=t.1.2∨v.2=t.1.2+1)) : hat x v=0 := by
  have H := cell_box hx
  rcases h with h|h
  · apply h0_zero_left
    have hh : v.1≤t.1.1-1∨t.1.1+2≤v.1 := by omega
    rcases hh with hh|hh
    · have hg : (v.1:ℝ)≤(t.1.1:ℝ)-1 := by exact_mod_cast hh
      rw [abs_of_nonneg (by linarith [H.1])]
      linarith [H.1]
    · have hg : (t.1.1:ℝ)+2≤(v.1:ℝ) := by exact_mod_cast hh
      rw [abs_of_nonpos (by linarith [H.2.1])]
      linarith [H.2.1]
  · apply h0_zero_right
    have hh : v.2≤t.1.2-1∨t.1.2+2≤v.2 := by omega
    rcases hh with hh|hh
    · have hg : (v.2:ℝ)≤(t.1.2:ℝ)-1 := by exact_mod_cast hh
      rw [abs_of_nonneg (by linarith [H.2.2.1])]
      linarith [H.2.2.1]
    · have hg : (t.1.2:ℝ)+2≤(v.2:ℝ) := by exact_mod_cast hh
      rw [abs_of_nonpos (by linarith [H.2.2.2])]
      linarith [H.2.2.2]
lemma cell_hats_lower {a : V} {x : P} (hx : x∈Cell (a,false)) :
    hat x a=1-(x.1-(a.1:ℝ))-(x.2-(a.2:ℝ)) ∧ hat x (a+e1)=x.1-(a.1:ℝ) ∧
      hat x (a+e2)=x.2-(a.2:ℝ) ∧ hat x (a+e1+e2)=0 := by
  have H := lower_hats hx.1 hx.2.2.1 hx.2.2.2.2
  rcases H with ⟨H1,H2,H3,H4⟩
  unfold hat
  simp [e1,e2]; refine ⟨H1,?_,?_,?_⟩
  · convert H2 using 1 <;> ring
  · convert H3 using 1 <;> ring
  · convert H4 using 1 <;> ring
lemma cell_hats_upper {a : V} {x : P} (hx : x∈Cell (a,true)) :
    hat x a=0 ∧ hat x (a+e1)=1-(x.2-(a.2:ℝ)) ∧
      hat x (a+e2)=1-(x.1-(a.1:ℝ)) ∧ hat x (a+e1+e2)=(x.1-(a.1:ℝ))+(x.2-(a.2:ℝ))-1 := by
  have H := upper_hats hx.1 hx.2.1 hx.2.2.1 hx.2.2.2.1 hx.2.2.2.2
  rcases H with ⟨H1,H2,H3,H4⟩
  unfold hat
  simp [e1,e2]; refine ⟨H1,?_,?_,?_⟩
  · convert H2 using 1 <;> ring
  · convert H3 using 1 <;> ring
  · convert H4 using 1 <;> ring
lemma hat_off_cell {t : Tri} {x : P} (hx : x∈Cell t) {v : V} (hv : v∉vertexSet t) :
    hat x v=0 := by
  by_cases h : (v.1=t.1.1∨v.1=t.1.1+1) ∧ (v.2=t.1.2∨v.2=t.1.2+1)
  · rcases t with ⟨a,b⟩
    rcases h with ⟨h1|h1,h2|h2⟩
    · have H : v=a := Prod.ext h1 h2
      subst v
      cases b
      · exact False.elim (hv (by simp [vertexSet]))
      · exact (cell_hats_upper hx).1
    · have H : v=a+e2 := Prod.ext (by simpa [e2] using h1) (by simpa [e2] using h2)
      subst v; exact False.elim (hv (by cases b <;> simp [vertexSet]))
    · have H : v=a+e1 := Prod.ext (by simpa [e1] using h1) (by simpa [e1] using h2)
      subst v; exact False.elim (hv (by cases b <;> simp [vertexSet]))
    · have H : v=a+e1+e2 := Prod.ext (by simpa [e1,e2] using h1) (by simpa [e1,e2] using h2)
      subst v
      cases b
      · exact (cell_hats_lower hx).2.2.2
      · exact False.elim (hv (by simp [vertexSet]))
  · exact hat_out_box hx v (not_and_or.mp h)
lemma hat_partition {t : Tri} {x : P} (hx : x∈Cell t) :
    (∑ v∈vertexSet t,hat x v)=1 := by
  rcases t with ⟨a,b⟩
  cases b
  · have H:=cell_hats_lower hx
    rw [show vertexSet (a,false)={a,a+e1,a+e2} by simp [vertexSet],
      sum_three _ (corner_ne1 a) (corner_ne2 a) (corner_ne12 a),H.1,H.2.1,H.2.2.1]
    ring
  · have H:=cell_hats_upper hx
    rw [show vertexSet (a,true)={a+e1+e2,a+e1,a+e2} by simp [vertexSet],
      sum_three _ (corner_top_ne1 a) (corner_top_ne2 a) (corner_ne12 a),H.2.2.2,H.2.1,H.2.2.1]
    ring
lemma hat_reconstruct {t : Tri} {x : P} (hx : x∈Cell t) :
    (∑ v∈vertexSet t,hat x v • gp v)=x := by
  rcases t with ⟨a,b⟩
  cases b
  · have H:=cell_hats_lower hx
    rw [show vertexSet (a,false)={a,a+e1,a+e2} by simp [vertexSet],
      sum_three _ (corner_ne1 a) (corner_ne2 a) (corner_ne12 a),H.1,H.2.1,H.2.2.1,gp_e1,gp_e2]
    apply Prod.ext <;> simp [gp] <;> ring
  · have H:=cell_hats_upper hx
    rw [show vertexSet (a,true)={a+e1+e2,a+e1,a+e2} by simp [vertexSet],
      sum_three _ (corner_top_ne1 a) (corner_top_ne2 a) (corner_ne12 a),H.2.2.2,H.2.1,H.2.2.1,gp_e12,gp_e1,gp_e2]
    apply Prod.ext <;> simp [gp] <;> ring

lemma Hull_mono {p : V→P} {s t : Finset V} (hst : s⊆t) : Hull p s⊆Hull p t := by
  intro x hx
  obtain ⟨w,hw,hs,hx⟩ := hx
  let w' := fun v=>if v∈s then w v else 0
  refine ⟨w',?_,?_,?_⟩
  · intro v hv; by_cases h : v∈s <;> simp [w',h,hw]
  · have E := Finset.sum_subset hst (fun v _ hv => show w' v=0 from if_neg hv)
    rw [←E]
    simpa [w'] using hs
  · have E := Finset.sum_subset (f:=fun v=>w' v • p v) hst (fun v _ hv=>by simp [w',hv])
    rw [←E]
    simpa [w'] using hx
lemma cell_inter (t u : Tri) : Cell t∩Cell u=Hull gp (vertexSet t∩vertexSet u) := by
  ext x
  constructor
  · intro hx
    have hx1 := hx.1
    have hx2 := hx.2
    refine ⟨hat x,fun v _=>hat_nonneg _ _,?_,?_⟩
    · have H := Finset.sum_subset (Finset.inter_subset_left : vertexSet t∩vertexSet u⊆vertexSet t)
          (f:=hat x) (fun v hv hnot=>hat_off_cell hx2 (fun hu=>hnot (Finset.mem_inter.mpr ⟨hv,hu⟩)))
      rw [H,hat_partition hx1]
    · have H := Finset.sum_subset (Finset.inter_subset_left : vertexSet t∩vertexSet u⊆vertexSet t)
          (f:=fun v=>hat x v • gp v) (fun v hv hnot=>by rw [hat_off_cell hx2 (fun hu=>hnot (Finset.mem_inter.mpr ⟨hv,hu⟩)),zero_smul])
      rw [H,hat_reconstruct hx1]
  · intro hx
    exact ⟨cell_eq_hull t ▸ Hull_mono Finset.inter_subset_left hx,cell_eq_hull u ▸ Hull_mono Finset.inter_subset_right hx⟩
end
end Nandakumar
#print axioms Nandakumar.cell_eq_hull
#print axioms Nandakumar.cell_covers
#print axioms Nandakumar.cell_inter
