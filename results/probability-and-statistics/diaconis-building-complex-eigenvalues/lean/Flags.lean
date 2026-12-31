import MaskEnumeration

namespace DB
open Finset Function Set
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def lines : List Mask := maskList.filter (fun m=>decide (bitCount m=2))
def planes : List Mask := maskList.filter (fun m=>decide (bitCount m=4))
def hypers : List Mask := maskList.filter (fun m=>decide (bitCount m=8))

def buildFlags : List FlagMask :=
  lines.flatMap fun l=> (planes.filter (fun p=>decide (subMask l p))).flatMap fun p=>
    (hypers.filter (fun h=>decide (subMask p h))).map (fun h=>⟨l,p,h⟩)

structure FlagLegal (f:FlagMask) : Prop where
  lmem : f.l∈maskList
  pmem : f.p∈maskList
  hmem : f.h∈maskList
  lcount : bitCount f.l=2
  pcount : bitCount f.p=4
  hcount : bitCount f.h=8
  lp : subMask f.l f.p
  ph : subMask f.p f.h

theorem mem_build_flags (f:FlagMask) : f∈buildFlags ↔ FlagLegal f := by
  constructor
  · intro hm
    unfold buildFlags at hm
    obtain ⟨l,hl,hm⟩:=List.mem_flatMap.mp hm
    obtain ⟨p,hp,hm⟩:=List.mem_flatMap.mp hm
    obtain ⟨h,hh,he⟩:=List.mem_map.mp hm
    rw [←he]
    rw [List.mem_filter] at hp hh
    have hl':l∈maskList ∧ bitCount l=2:=by simpa [lines] using hl
    have hp':p∈maskList ∧ bitCount p=4:=by simpa [planes] using hp.1
    have hh':h∈maskList ∧ bitCount h=8:=by simpa [hypers] using hh.1
    exact ⟨hl'.1,hp'.1,hh'.1,hl'.2,hp'.2,hh'.2,of_decide_eq_true hp.2,of_decide_eq_true hh.2⟩
  · intro hf
    rcases f with ⟨l,p,h⟩
    unfold buildFlags
    refine List.mem_flatMap.mpr ⟨l,?_,?_⟩
    · simp [lines,hf.lmem,hf.lcount]
    · refine List.mem_flatMap.mpr ⟨p,?_,?_⟩
      · simp [planes,hf.pmem,hf.pcount,hf.lp]
      · refine List.mem_map.mpr ⟨h,?_,rfl⟩
        simp [hypers,hf.hmem,hf.hcount,hf.ph]

/-- Independently generate all full flags from all the verified masks,
in the exact lexicographic order of the note. -/
theorem flag_table_eq : flagTable.toList=buildFlags := by decide

theorem flag_size : flagTable.size=315 := by decide

def flagKey (f:FlagMask) : Nat := f.l*65536*65536+f.p*65536+f.h
theorem flag_key_chain : List.IsChain (·<·) (flagTable.toList.map flagKey) := by decide

theorem flag_nodup : flagTable.toList.Nodup := by
  have hh:List.Pairwise (·<·) (flagTable.toList.map flagKey) :=
    List.isChain_iff_pairwise.mp flag_key_chain
  have hn:(flagTable.toList.map flagKey).Nodup:=hh.imp (fun h=>ne_of_lt h)
  exact List.Nodup.of_map _ hn

theorem flag_get (i:State) :
    flag i=flagTable[i.val]'(by rw [flag_size]; exact i.isLt) := by
  unfold flag
  rw [getElem!_pos]

theorem flag_mem (i:State) : flag i∈flagTable.toList := by
  rw [flag_get]
  exact Array.getElem_mem_toList _

theorem flag_legal (i:State) : FlagLegal (flag i) :=
  (mem_build_flags _).1 (flag_table_eq ▸ flag_mem i)

theorem flag_inj : Injective flag := by
  intro i j h
  have hh:=flag_nodup
  have he:flagTable.toList[i.val]'(by simpa [flag_size] using i.isLt)=
    flagTable.toList[j.val]'(by simpa [flag_size] using j.isLt):=by
    simp only [Array.getElem_toList]
    rwa [←flag_get,←flag_get]
  exact Fin.ext ((List.Nodup.getElem_inj_iff hh).1 he)

theorem flag_complete {f:FlagMask} (hf:FlagLegal f) : ∃i:State,flag i=f := by
  have hm:f∈flagTable.toList:=flag_table_eq.symm ▸ (mem_build_flags f).2 hf
  have ha:f∈flagTable:=by simpa using hm
  obtain ⟨i,hi,he⟩:=Array.getElem_of_mem ha
  have hi':i<315:=by rwa [flag_size] at hi
  refine ⟨⟨i,hi'⟩,?_⟩
  rw [flag_get]
  exact he

/-- Literal full flag of F₂⁴, with actual submodule dimensions. -/
structure ActualFlag where
  L : Submodule (ZMod 2) V
  P : Submodule (ZMod 2) V
  H : Submodule (ZMod 2) V
  Ldim : Module.finrank (ZMod 2) L=1
  Pdim : Module.finrank (ZMod 2) P=2
  Hdim : Module.finrank (ZMod 2) H=3
  LP : L≤P
  PH : P≤H

theorem ActualFlag.ext' {a b:ActualFlag} (hl:a.L=b.L) (hp:a.P=b.P) (hh:a.H=b.H) : a=b := by
  cases a; cases b; cases hl; cases hp; cases hh; rfl

def actualFlag (i:State) : ActualFlag := by
  let f:=flag i
  have hf:=flag_legal i
  have hl:=mask_valid_of_mem hf.lmem
  have hp:=mask_valid_of_mem hf.pmem
  have hh:=mask_valid_of_mem hf.hmem
  exact ⟨maskModule f.l hl.1,maskModule f.p hp.1,maskModule f.h hh.1,
    dim_maskModule f.l hl.1 hf.lcount,dim_maskModule f.p hp.1 hf.pcount,
    dim_maskModule f.h hh.1 hf.hcount,
    (module_subset_iff hl.1 hp.1).2 hf.lp,(module_subset_iff hp.1 hh.1).2 hf.ph⟩

theorem actual_L_mask (i:State) : moduleMask (actualFlag i).L=(flag i).l := by
  exact moduleMask_maskModule (mask_valid_of_mem (flag_legal i).lmem).2 (mask_valid_of_mem (flag_legal i).lmem).1

theorem actual_P_mask (i:State) : moduleMask (actualFlag i).P=(flag i).p := by
  exact moduleMask_maskModule (mask_valid_of_mem (flag_legal i).pmem).2 (mask_valid_of_mem (flag_legal i).pmem).1

theorem actual_H_mask (i:State) : moduleMask (actualFlag i).H=(flag i).h := by
  exact moduleMask_maskModule (mask_valid_of_mem (flag_legal i).hmem).2 (mask_valid_of_mem (flag_legal i).hmem).1

theorem actualFlag_inj : Injective actualFlag := by
  intro i j he
  apply flag_inj
  have hL:=congrArg (fun f:ActualFlag=>moduleMask f.L) he
  have hP:=congrArg (fun f:ActualFlag=>moduleMask f.P) he
  have hH:=congrArg (fun f:ActualFlag=>moduleMask f.H) he
  rw [actual_L_mask,actual_L_mask] at hL
  rw [actual_P_mask,actual_P_mask] at hP
  rw [actual_H_mask,actual_H_mask] at hH
  generalize hi:flag i=f at hL hP hH ⊢
  generalize hj:flag j=g at hL hP hH ⊢
  cases f; cases g; dsimp at hL hP hH; subst_vars; rfl

theorem actualFlag_surj : Surjective actualFlag := by
  intro f
  let g:FlagMask:=⟨moduleMask f.L,moduleMask f.P,moduleMask f.H⟩
  have hf:FlagLegal g:=by
    refine ⟨moduleMask_complete _,moduleMask_complete _,moduleMask_complete _,?_,?_,?_,?_,?_⟩
    · simp [g,moduleMask_count,f.Ldim]
    · simp [g,moduleMask_count,f.Pdim]
    · simp [g,moduleMask_count,f.Hdim]
    · intro a ha; exact (moduleMask_mem _ a).2 (f.LP ((moduleMask_mem _ a).1 ha))
    · intro a ha; exact (moduleMask_mem _ a).2 (f.PH ((moduleMask_mem _ a).1 ha))
  obtain ⟨i,hi⟩:=flag_complete hf
  refine ⟨i,ActualFlag.ext' ?_ ?_ ?_⟩
  · have hh:=congrArg FlagMask.l hi
    have he:moduleMask (actualFlag i).L=moduleMask f.L:=by rw [actual_L_mask,hh]
    ext x
    obtain ⟨a,rfl⟩:=decode_surj x
    rw [←moduleMask_mem,he,moduleMask_mem]
  · have hh:=congrArg FlagMask.p hi
    have he:moduleMask (actualFlag i).P=moduleMask f.P:=by rw [actual_P_mask,hh]
    ext x
    obtain ⟨a,rfl⟩:=decode_surj x
    rw [←moduleMask_mem,he,moduleMask_mem]
  · have hh:=congrArg FlagMask.h hi
    have he:moduleMask (actualFlag i).H=moduleMask f.H:=by rw [actual_H_mask,hh]
    ext x
    obtain ⟨a,rfl⟩:=decode_surj x
    rw [←moduleMask_mem,he,moduleMask_mem]

def flagEquiv : State ≃ ActualFlag := Equiv.ofBijective actualFlag ⟨actualFlag_inj,actualFlag_surj⟩

end
end DB
