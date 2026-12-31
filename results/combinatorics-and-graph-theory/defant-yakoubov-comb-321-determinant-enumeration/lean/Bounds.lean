import Encoding
import Mathlib.Data.Finset.Lattice.Fold

namespace DY
open Finset Function
noncomputable section

/-- Zero-based j and labels: u_j=w_j-1-j, exactly as with
one-based labels and indices. Use integers so infeasible negative
upper bounds are not truncated. -/
def upper {N} (W:Finset (Label N)) (j:Fin W.card) : ℤ :=
  ((enum W j).val:ℤ)-(j.val:ℤ)-1

def lowerRaw {N} (R:Constraints N) (W:Finset (Label N)) (j:Fin W.card) : ℕ := by
  classical
  exact (univ.filter (fun a=>R a (enum W j) ∧ a∉W)).sup (countLE Wᶜ)

def lower {N} (R:Constraints N) (W:Finset (Label N)) (j:Fin W.card) : ℕ :=
  (Finset.Iic j).sup (lowerRaw R W)

theorem countLT_mono {N} (W:Finset (Label N)) : Monotone (countLT W) := by
  intro a b hab
  apply card_le_card
  intro x hx
  obtain ⟨hx,hxa⟩:=mem_filter.mp hx
  exact mem_filter.mpr ⟨hx,hxa.trans_le hab⟩

theorem upper_eq {N} (W:Finset (Label N)) (j:Fin W.card) :
    upper W j=(countLT Wᶜ (enum W j):ℤ)-1 := by
  have hc:=countLT_compl W (enum W j)
  rw [countLT_enum] at hc
  unfold upper
  omega

theorem upper_mono {N} (W:Finset (Label N)) : Monotone (upper W) := by
  intro j k hjk
  rw [upper_eq,upper_eq]
  have hc:=countLT_mono Wᶜ ((enum W).monotone hjk)
  omega

theorem upper_le {N} (W:Finset (Label N)) (j:Fin W.card) : upper W j≤(N:ℤ) := by
  unfold upper
  have h: (enum W j).val<N:=(enum W j).isLt
  omega

theorem lower_mono {N} (R:Constraints N) (W:Finset (Label N)) : Monotone (lower R W) := by
  intro j k hjk
  unfold lower
  apply sup_mono
  intro a ha
  exact mem_Iic.mpr ((mem_Iic.mp ha).trans hjk)

theorem lowerRaw_le_lower {N} (R:Constraints N) (W:Finset (Label N)) (j:Fin W.card) :
    lowerRaw R W j≤lower R W j := le_sup (mem_Iic.mpr le_rfl)

theorem lowerRaw_le_iff {N} (R:Constraints N) (W:Finset (Label N)) (j:Fin W.card) (x:ℕ) :
    lowerRaw R W j≤x↔∀a,R a (enum W j)→a∉W→countLE Wᶜ a≤x := by
  classical
  unfold lowerRaw
  rw [Finset.sup_le_iff]
  simp

/-- Prefix maxima are equivalent to the local lower constraints
for any nondecreasing x. -/
theorem prefix_lower_iff {N} (R:Constraints N) (W:Finset (Label N))
    (x:Fin W.card→ℕ) (hx:Monotone x) :
    (∀j,lower R W j≤x j)↔∀j,lowerRaw R W j≤x j := by
  constructor
  · intro h j; exact (lowerRaw_le_lower R W j).trans (h j)
  · intro h j
    apply Finset.sup_le
    intro k hk
    exact (h k).trans (hx (mem_Iic.mp hk))

/-- The finite space of bounded monotone integer heights. Fin(N+1)
contains every integer 0..N, including endpoints. -/
def BoundedData (N k:ℕ) (l u:Fin k→ℤ) :=
  {x:Fin k→Fin (N+1) // Monotone x ∧ ∀j,l j≤(x j).val ∧ ((x j).val:ℤ)≤u j}

instance (N k:ℕ) (l u:Fin k→ℤ) : Finite (BoundedData N k l u) := Subtype.finite
instance (N k:ℕ) (l u:Fin k→ℤ) : Fintype (BoundedData N k l u) := Fintype.ofFinite _

abbrev BoundData {N} (R:Constraints N) (W:Finset (Label N)) :=
  BoundedData N W.card (fun j=>(lower R W j:ℤ)) (upper W)

def posHeight {N k} (i:Fin k→Label N) (j:Fin k) : Fin (N+1) :=
  ⟨(i j).val-j.val,by have hh:=(i j).isLt; omega⟩

theorem index_le_position {N k} {i:Fin k→Label N} (hi:StrictMono i) (j:Fin k) :
    j.val≤(i j).val := by
  have hc:=countLT_compl (posSet i) (i j)
  have he:countLT (posSet i) (i j)=j.val:=by
    rw [←congrFun (posSet_enum hi) j,countLT_orderEmb]
  rw [he] at hc
  omega

theorem posHeight_mono {N k} {i:Fin k→Label N} (hi:StrictMono i) :
    Monotone (posHeight i) := by
  intro j k hjk
  change (i j).val-j.val≤(i k).val-k.val
  rw [←complement_before hi j,←complement_before hi k]
  exact countLT_mono _ (hi.monotone hjk)

def toBounds {N} (R:Constraints N) (W:Finset (Label N)) (d:PosData R W) : BoundData R W := by
  let x:=posHeight d.val
  have hm:=posHeight_mono d.prop.1
  have hm':Monotone (fun j=>(x j).val):=fun j k h=>hm h
  have hl:∀j,lower R W j≤(x j).val:=
    (prefix_lower_iff R W _ hm').2 (fun j=>(lowerRaw_le_iff R W j _).2 (d.prop.2.2 j))
  refine ⟨x,hm,fun j=>⟨by change (lower R W j:ℤ)≤((x j).val:ℤ); exact_mod_cast hl j,?_⟩⟩
  have hj:=index_le_position d.prop.1 j
  have he:d.val j<enum W j:=d.prop.2.1 j
  change (d.val j).val < (enum W j).val at he
  change (((d.val j).val-j.val:ℕ):ℤ)≤upper W j
  unfold upper
  omega

def fromBoundsPos {N} (R:Constraints N) (W:Finset (Label N)) (d:BoundData R W) (j:Fin W.card) :
    Label N :=
  ⟨j.val+(d.val j).val,by
    have hu:((d.val j).val:ℤ)≤upper W j:=(d.prop.2 j).2
    have hN:=(enum W j).isLt
    unfold upper at hu
    omega⟩

def fromBounds {N} (R:Constraints N) (W:Finset (Label N)) (d:BoundData R W) : PosData R W := by
  let i:=fromBoundsPos R W d
  refine ⟨i,?_,?_,?_⟩
  · intro j k hjk
    have hm:=d.prop.1 hjk.le
    change (d.val j).val≤(d.val k).val at hm
    change j.val+(d.val j).val<k.val+(d.val k).val
    omega
  · intro j
    have hu:((d.val j).val:ℤ)≤upper W j:=(d.prop.2 j).2
    unfold upper at hu
    change j.val+(d.val j).val<(enum W j).val
    omega
  · intro j a hrel ha
    have hx:lower R W j≤(d.val j).val:=by
      have hz:(lower R W j:ℤ)≤((d.val j).val:ℤ):=(d.prop.2 j).1
      exact_mod_cast hz
    have hb:lowerRaw R W j≤(d.val j).val:=(lowerRaw_le_lower R W j).trans hx
    have hh: countLE Wᶜ a≤(d.val j).val:=(lowerRaw_le_iff R W j _).1 hb a hrel ha
    change countLE Wᶜ a≤j.val+(d.val j).val-j.val
    omega

theorem from_to_bounds {N} (R:Constraints N) (W:Finset (Label N)) (d:PosData R W) :
    fromBounds R W (toBounds R W d)=d := by
  apply Subtype.ext
  funext j
  apply Fin.ext
  change j.val+((d.val j).val-j.val)=(d.val j).val
  have hj:=index_le_position d.prop.1 j
  omega

theorem to_from_bounds {N} (R:Constraints N) (W:Finset (Label N)) (d:BoundData R W) :
    toBounds R W (fromBounds R W d)=d := by
  apply Subtype.ext
  funext j
  apply Fin.ext
  change j.val+(d.val j).val-j.val=(d.val j).val
  omega

def boundedEquiv {N} (R:Constraints N) (W:Finset (Label N)) : PosData R W ≃ BoundData R W where
  toFun := toBounds R W
  invFun := fromBounds R W
  left_inv := from_to_bounds R W
  right_inv := to_from_bounds R W

theorem infeasible_empty {N} (R:Constraints N) (W:Finset (Label N))
    (h:¬∀j,(lower R W j:ℤ)≤upper W j) : IsEmpty (BoundData R W) := by
  refine ⟨fun d=>h (fun j=>((d.prop.2 j).1).trans (d.prop.2 j).2)⟩

end
end DY
