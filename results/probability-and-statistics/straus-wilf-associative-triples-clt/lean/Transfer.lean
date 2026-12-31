import Motif
import Mathlib.Data.Finset.Max

open Finset
namespace StrausWilf
noncomputable section
variable {A B I : Type*} [DecidableEq A] [DecidableEq B] [DecidableEq I]

def sl1 (i:Fin 4):Fin 6 := if i=0 then 0 else if i=1 then 1 else if i=2 then 3 else 0
def sl2 (i:Fin 4):Fin 6 := if i=0 then 1 else if i=1 then 2 else if i=2 then 2 else 4
def sl3 (i:Fin 4):Fin 6 := if i=0 then 3 else if i=1 then 4 else 5
def slots (i:Fin 4):Finset (Fin 6) := {sl1 i,sl2 i,sl3 i}
def inSlots (i:Fin 4):Finset (Fin 6) := {sl1 i,sl2 i}

lemma req_slots (m:Fin 6→A) (i:Fin 4) :
    req m i=(m (sl1 i),m (sl2 i),m (sl3 i)) := by
  fin_cases i <;> rfl
lemma cover_slots (m:Fin 6→A) (S:Finset (Fin 4)) :
    cover m S=(S.biUnion slots).image m := by
  ext x
  simp only [cover,mem_biUnion,Function.comp_apply,req_slots,reqLabels,mem_insert,mem_singleton,
    mem_image,slots]
  constructor
  · rintro ⟨i,hi,hx|hx|hx⟩
    · exact ⟨sl1 i,⟨i,hi,Or.inl rfl⟩,hx.symm⟩
    · exact ⟨sl2 i,⟨i,hi,Or.inr (Or.inl rfl)⟩,hx.symm⟩
    · exact ⟨sl3 i,⟨i,hi,Or.inr (Or.inr rfl)⟩,hx.symm⟩
  · rintro ⟨j,⟨i,hi,hj|hj|hj⟩,hx⟩ <;> subst j <;> subst x
    · exact ⟨i,hi,Or.inl rfl⟩
    · exact ⟨i,hi,Or.inr (Or.inl rfl)⟩
    · exact ⟨i,hi,Or.inr (Or.inr rfl)⟩

lemma input_slots (m:Fin 6→A) (i:Fin 4) :
    inputLabels (input (req m i))=(inSlots i).image m := by
  rw [req_slots]
  simp [inputLabels,input,inSlots]

/-- Images of two maps with the same equality kernel have equal cardinality,
on each finite domain subset, with no injectivity assumption. -/
lemma card_image_kernel (S:Finset I) (f:I→A) (g:I→B)
    (heq:∀ i j,f i=f j↔g i=g j) :
    (S.image f).card=(S.image g).card := by
  classical
  let choose (a:A) (ha:a∈S.image f) : I := Classical.choose (mem_image.mp ha)
  have hc (a:A) (ha:a∈S.image f) : choose a ha∈S ∧ f (choose a ha)=a :=
    Classical.choose_spec (mem_image.mp ha)
  apply card_bij (fun a ha=>g (choose a ha))
  · intro a ha
    exact mem_image.mpr ⟨choose a ha,(hc a ha).1,rfl⟩
  · intro a ha b hb hab
    exact (hc a ha).2.symm.trans (((heq _ _).mpr hab).trans (hc b hb).2)
  · intro b hb
    obtain ⟨i,hi,rfl⟩:=mem_image.mp hb
    have hh:f i∈S.image f:=mem_image.mpr ⟨i,hi,rfl⟩
    exact ⟨f i,hh,(heq _ _).mp (hc _ hh).2⟩

lemma cell_kernel (m:Fin 6→A) (z:Fin 6→B)
    (heq:∀ i j,m i=m j↔z i=z j) (i j:Fin 4) :
    (input ∘ req m) i=(input ∘ req m) j ↔
    (input ∘ req z) i=(input ∘ req z) j := by
  simp only [Function.comp_apply,req_slots,input,Prod.mk.injEq,heq]

lemma compatible_kernel (m:Fin 6→A) (z:Fin 6→B)
    (heq:∀ i j,m i=m j↔z i=z j) : Compatible m ↔ Compatible z := by
  unfold Compatible
  constructor <;> intro H i j hc
  · have hh:=H i j ((cell_kernel m z heq i j).mpr hc)
    simpa only [req_slots,output,heq] using hh
  · have hh:=H i j ((cell_kernel m z heq i j).mp hc)
    simpa only [req_slots,output,←heq] using hh

lemma bounds_kernel (m:Fin 6→A) (z:Fin 6→B) (heq:∀ i j,m i=m j↔z i=z j) :
    MotifBounds m ↔ MotifBounds z := by
  have hl : (labels m).card=(labels z).card := card_image_kernel univ m z heq
  have hc : (cells m).card=(cells z).card := card_image_kernel univ _ _ (cell_kernel m z heq)
  have hch (S:Finset (Fin 4)) : (chosenCells m S).card=(chosenCells z S).card :=
    card_image_kernel S _ _ (cell_kernel m z heq)
  have hco (S:Finset (Fin 4)) : (cover m S).card=(cover z S).card := by
    rw [cover_slots,cover_slots]
    exact card_image_kernel _ m z heq
  have hin (i:Fin 4) : (inputLabels (input (req m i))).card=(inputLabels (input (req z i))).card := by
    rw [input_slots,input_slots]
    exact card_image_kernel _ m z heq
  unfold MotifBounds
  simp only [hl,hc,hch,hco,hin]

def fibers (m:Fin 6→A) (i:Fin 6):Finset (Fin 6) := univ.filter (fun j=>m j=m i)
lemma fiber_nonempty (m:Fin 6→A) (i:Fin 6):(fibers m i).Nonempty :=
  ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
def code (m:Fin 6→A) (i:Fin 6):Fin 6 := (fibers m i).min' (fiber_nonempty m i)
lemma code_same (m:Fin 6→A) (i:Fin 6):m (code m i)=m i :=
  by
    have h : code m i ∈ fibers m i := min'_mem _ _
    exact (mem_filter.mp h).2
lemma code_le (m:Fin 6→A) (i:Fin 6):code m i≤i :=
  by
    have h : i∈fibers m i := mem_filter.mpr ⟨mem_univ _,rfl⟩
    exact min'_le (fibers m i) i h
lemma code_kernel (m:Fin 6→A) (i j:Fin 6):m i=m j↔code m i=code m j := by
  constructor
  · intro h
    unfold code
    have hh:fibers m i=fibers m j:=by ext k; simp [fibers,h]
    simp [hh]
  · intro h
    rw [←code_same m i,←code_same m j,h]
end
end StrausWilf
