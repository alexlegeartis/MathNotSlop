import Combs
import Mathlib.Data.Fintype.Powerset

namespace DY
open Finset Function
noncomputable section

/-- Two-row alpha comb: top labels are s+v for 0≤v<s. -/
def topEmbed (s:ℕ) : Label s ↪ Label (s*2) :=
  ⟨fun v=>⟨s+v.val,by have hv:=v.isLt; omega⟩,by
    intro a b h
    apply Fin.ext
    have hh:=congrArg Fin.val h
    change s+a.val=s+b.val at hh
    omega⟩

theorem top_val {s} (v:Label s) : (topEmbed s v).val=s+v.val:=rfl

theorem top_strict (s:ℕ) : StrictMono (topEmbed s) := by
  intro a b hab
  change s+a.val<s+b.val
  change a.val<b.val at hab
  omega

def topSet {s} (W:Finset (Label s)) : Finset (Label (s*2)) := W.map (topEmbed s)

theorem top_card {s} (W:Finset (Label s)) : (topSet W).card=W.card := card_map _

theorem top_mem {s} {W:Finset (Label s)} {b:Label (s*2)} (hb:b∈topSet W) :
    s≤b.val := by
  obtain ⟨a,ha,rfl⟩:=mem_map.mp hb
  simp [top_val]

theorem top_set_inj {s} : Injective (@topSet s) := by
  intro W W' h
  exact Finset.map_inj.mp h

theorem top_enum {s} (W:Finset (Label s)) (j:Fin W.card) :
    (topSet W).orderEmbOfFin (top_card W) j=topEmbed s (enum W j) := by
  have he:(fun j:Fin W.card=>topEmbed s (enum W j))=(topSet W).orderEmbOfFin (top_card W):=
    Finset.orderEmbOfFin_unique _ (fun j=>mem_map.mpr ⟨_,enum_mem W j,rfl⟩)
      ((top_strict s).comp (enum W).strictMono)
  exact (congrFun he j).symm

theorem parent_rank_twoRow {s} (W:Finset (Label s)) (a:Label (s*2)) (ha:a.val<s) :
    countLE (topSet W)ᶜ a=a.val+1 := by
  have he:countLE (topSet W) a=0:=by
    unfold countLE
    have hf:(topSet W).filter (·≤a)=∅:=by
      apply eq_empty_iff_forall_notMem.mpr
      intro b hb
      obtain ⟨hbm,hba⟩:=mem_filter.mp hb
      have hh:=top_mem hbm
      change b.val≤a.val at hba
      omega
    rw [hf,card_empty]
  have hc:=countLE_compl (topSet W) a
  omega

/-- Unrestricted equal-cardinality pair of selected tooth values
and positions, used in the upper bound. -/
def EqualPair (s:ℕ) :=
  {d:Finset (Label s) × Finset (Label (s*2)) // d.1.card=d.2.card}
instance (s:ℕ) : Finite (EqualPair s) := Subtype.finite
instance (s:ℕ) : Fintype (EqualPair s) := Fintype.ofFinite _

/-- Admissible pair in the two-row characterization. It uses
zero-based tooth v and position i; Defant's one-based inequalities
become v+j+1 ≤ i < s+v. -/
def PairBounds {s} (d:EqualPair s) : Prop :=
  ∀ j:Fin d.val.1.card,
    (enum d.val.1 j).val+j.val+1≤(d.val.2.orderEmbOfFin d.prop.symm j).val ∧
    (d.val.2.orderEmbOfFin d.prop.symm j).val<s+(enum d.val.1 j).val

def RowPair (s:ℕ) := {d:EqualPair s // PairBounds d}
instance (s:ℕ) : Finite (RowPair s) := Subtype.finite
instance (s:ℕ) : Fintype (RowPair s) := Fintype.ofFinite _

def rowPosFun {s} (d:RowPair s) (j:Fin (topSet d.val.val.1).card) : Label (s*2) :=
  d.val.val.2.orderEmbOfFin (by rw [top_card,d.val.prop]) j

theorem rowPosFun_eq {s} (d:RowPair s) (j:Fin (topSet d.val.val.1).card) :
    rowPosFun d j=d.val.val.2.orderEmbOfFin d.val.prop.symm (Fin.cast (top_card _) j) := by
  apply Fin.ext
  rfl

theorem enum_top_cast {s} (W:Finset (Label s)) (j:Fin (topSet W).card) :
    enum (topSet W) j=topEmbed s (enum W (Fin.cast (top_card _) j)) := by
  have h:=top_enum W (Fin.cast (top_card W) j)
  exact h

def rowPositionData {s} (d:RowPair s) : PosData (alphaEdges s 2) (topSet d.val.val.1) := by
  let W:=topSet d.val.val.1
  let i:=rowPosFun d
  refine ⟨i,?_,?_,?_⟩
  · exact (d.val.val.2.orderEmbOfFin (by rw [top_card,d.val.prop])).strictMono
  · intro j
    have hb:=(d.prop (Fin.cast (top_card d.val.val.1) j)).2
    change (i j).val<(enum W j).val
    rw [enum_top_cast,top_val]
    exact hb
  · intro j a hrel ha
    have hb:=d.prop (Fin.cast (top_card d.val.val.1) j)
    have hw:(enum W j).val=s+(enum d.val.val.1 (Fin.cast (top_card _) j)).val:=by
      rw [enum_top_cast,top_val]
    have hn:s≤(enum W j).val:=by omega
    have hr:a.val+s=(enum W j).val:=by
      change alphaEdges s 2 a (enum W j) at hrel
      simpa [alphaEdges,not_lt_of_ge hn] using hrel
    have hav:a.val=(enum d.val.val.1 (Fin.cast (top_card _) j)).val:=by omega
    have ha':a.val<s:=by rw [hav]; exact (enum _ _).isLt
    have hpos:(i j).val=(d.val.val.2.orderEmbOfFin d.val.prop.symm (Fin.cast (top_card _) j)).val:=rfl
    rw [parent_rank_twoRow _ a ha']
    change a.val+1≤(i j).val-j.val
    have hj : (Fin.cast (top_card d.val.val.1) j).val=j.val:=rfl
    have hh:=hb.1
    omega

def rowPerm {s} (hs:0<s) (d:RowPair s) : GoodPerm (alphaEdges s 2) :=
  decodeData _ (alpha_natural s 2 hs) ⟨topSet d.val.val.1,rowPositionData d⟩

theorem rowPerm_W {s} (hs:0<s) (d:RowPair s) :
    excedanceValues (rowPerm hs d).val=topSet d.val.val.1 :=
  posPerm_canonical _ _ (rowPositionData d).prop.1 (rowPositionData d).prop.2.1

def excPositions {N} (p:Perm N) : Finset (Label N) := (excedanceValues p).image p

theorem image_of_posPerm {N} (W:Finset (Label N)) (i:Fin W.card→Label N)
    (hi:StrictMono i) : W.image (posPerm W i hi)=posSet i := by
  ext a
  constructor
  · intro ha
    obtain ⟨b,hb,rfl⟩:=mem_image.mp ha
    obtain ⟨j,rfl⟩:=enum_surj hb
    rw [posPerm_enum]
    exact mem_image_of_mem i (mem_univ j)
  · intro ha
    obtain ⟨j,_,rfl⟩:=mem_image.mp ha
    exact mem_image.mpr ⟨enum W j,enum_mem W j,posPerm_enum W i hi j⟩

theorem rowPerm_I {s} (hs:0<s) (d:RowPair s) :
    excPositions (rowPerm hs d).val=d.val.val.2 := by
  unfold excPositions
  rw [rowPerm_W]
  change (topSet d.val.val.1).image (posPerm _ (rowPosFun d) (rowPositionData d).prop.1)=d.val.val.2
  exact (image_of_posPerm (topSet d.val.val.1) (rowPosFun d) (rowPositionData d).prop.1).trans (by
    unfold posSet rowPosFun
    exact Finset.image_orderEmbOfFin_univ _ _)

theorem rowPerm_inj {s} (hs:0<s) : Injective (rowPerm (s:=s) hs) := by
  intro d e h
  have hw:=congrArg (fun p:GoodPerm (alphaEdges s 2)=>excedanceValues p.val) h
  rw [rowPerm_W,rowPerm_W] at hw
  have hW:=top_set_inj hw
  have hI:=congrArg (fun p:GoodPerm (alphaEdges s 2)=>excPositions p.val) h
  rw [rowPerm_I,rowPerm_I] at hI
  apply Subtype.ext
  apply Subtype.ext
  exact Prod.ext hW hI

theorem row_count_lower {s} (hs:0<s) :
    Fintype.card (RowPair s)≤countGood (alphaEdges s 2) :=
  Fintype.card_le_of_injective _ (rowPerm_inj hs)

end
end DY
