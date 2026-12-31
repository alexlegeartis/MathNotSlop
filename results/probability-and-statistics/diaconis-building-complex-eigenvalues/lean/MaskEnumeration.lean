import Tables

namespace DB
open Finset Function Set
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def bits (xs:List Code) : Mask := xs.foldr (fun a m=>2^a.val ||| m) 0

theorem bits_mem (xs:List Code) (a:Code) : inMask (bits xs) a ↔ a∈xs := by
  induction xs with
  | nil => simp [bits,inMask]
  | cons b xs ih =>
    change (2^b.val ||| bits xs).testBit a.val=true ↔ _
    rw [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true]
    change (decide (b.val=a.val)=true ∨ inMask (bits xs) a) ↔ _
    rw [decide_eq_true_eq,ih,List.mem_cons]
    simp only [Fin.val_eq_val]
    exact or_congr_left eq_comm

theorem bits_lt (xs:List Code) : bits xs<65536 := by
  induction xs with
  | nil => decide
  | cons a xs ih =>
    change (2^a.val ||| bits xs)<2^16
    apply Nat.or_lt_two_pow
    · exact Nat.pow_lt_pow_right (by decide) a.isLt
    · exact ih

def extend (m:Mask) (a:Code) : Mask :=
  m ||| bits (((List.finRange 16).filter (fun b=>decide (inMask m b))).map (xorCode a))

theorem extend_mem (m:Mask) (a x:Code) :
    inMask (extend m a) x ↔ inMask m x ∨ ∃ b:Code,inMask m b∧xorCode a b=x := by
  unfold extend inMask
  rw [Nat.testBit_or,Bool.or_eq_true]
  change inMask m x ∨ inMask (bits _) x ↔ _
  rw [bits_mem,List.mem_map]
  apply or_congr_right
  constructor
  · rintro ⟨b,hb,hbx⟩
    rw [List.mem_filter] at hb
    exact ⟨b,of_decide_eq_true hb.2,hbx⟩
  · rintro ⟨b,hb,hbx⟩
    exact ⟨b,List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true hb⟩,hbx⟩

theorem extend_lt {m:Mask} (hm:m<65536) (a:Code) : extend m a<65536 := by
  unfold extend
  exact Nat.or_lt_two_pow (n:=16) hm (bits_lt _)

theorem extend_contains (m:Mask) (a:Code) : subMask m (extend m a) :=
  fun x hx=>(extend_mem m a x).2 (Or.inl hx)

theorem extend_gen {m:Mask} (hm:inMask m 0) (a:Code) : inMask (extend m a) a :=
  (extend_mem m a a).2 (Or.inr ⟨0,hm,by
    apply Fin.ext
    change a.val ^^^ 0=a.val
    simp⟩)

theorem extend_sub {m k:Mask} (hk:validMask k) (hm:subMask m k) {a:Code} (ha:inMask k a) :
    subMask (extend m a) k := by
  intro x hx
  rcases (extend_mem m a x).1 hx with hh|⟨b,hb,rfl⟩
  · exact hm x hh
  · exact hk.2 a b ha (hm b hb)

/-- Standard span enumeration by adjoining each possible vector.
Duplicates are removed, making the computation only 67 small masks. -/
def generate : List Code → List Mask
  | [] => [1]
  | a::xs => let L:=generate xs; (L++L.map (fun m=>extend m a)).eraseDups

theorem generate_rep (xs:List Code) (k:Mask) (hk:validMask k) :
    ∃ m∈generate xs, m<65536 ∧ inMask m 0 ∧ subMask m k ∧
      ∀ a∈xs,inMask k a→inMask m a := by
  induction xs with
  | nil =>
    refine ⟨1,by simp [generate],by decide,by decide,?_,by simp⟩
    intro a ha
    have hh:∀a:Code,inMask 1 a→a=0:=by decide
    rw [hh a ha]; exact hk.1
  | cons a xs ih =>
    obtain ⟨m,hm,hlt,h0,hsub,hall⟩:=ih
    by_cases ha:inMask k a
    · refine ⟨extend m a,?_,extend_lt hlt a,extend_contains m a 0 h0,extend_sub hk hsub ha,?_⟩
      · change extend m a∈(generate xs++(generate xs).map (fun m=>extend m a)).eraseDups
        rw [List.mem_eraseDups,List.mem_append]
        exact Or.inr (List.mem_map.mpr ⟨m,hm,rfl⟩)
      · intro b hb hkb
        rcases List.mem_cons.mp hb with rfl|hb
        · exact extend_gen h0 _
        · exact extend_contains m a _ (hall b hb hkb)
    · refine ⟨m,?_,hlt,h0,hsub,?_⟩
      · change m∈(generate xs++(generate xs).map (fun m=>extend m a)).eraseDups
        rw [List.mem_eraseDups,List.mem_append]; exact Or.inl hm
      · intro b hb hkb
        rcases List.mem_cons.mp hb with rfl|hb
        · exact False.elim (ha hkb)
        · exact hall b hb hkb

theorem mask_eq_of_bits {m k:Mask} (hm:m<65536) (hk:k<65536)
    (h:∀a:Code,inMask m a↔inMask k a) : m=k := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi:i<16
  · let a:Code:=⟨i,hi⟩
    have hh:=h a
    change m.testBit i=true ↔ k.testBit i=true at hh
    cases hm':m.testBit i <;> cases hk':k.testBit i <;> simp_all
  · have hpow:2^16≤2^i:=Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (hm.trans_le hpow),Nat.testBit_lt_two_pow (hk.trans_le hpow)]

theorem generate_complete {k:Mask} (hbound:k<65536) (hk:validMask k) :
    k∈generate (List.finRange 16) := by
  obtain ⟨m,hm,hlt,h0,hsub,hall⟩:=generate_rep (List.finRange 16) k hk
  have he:m=k:=mask_eq_of_bits hlt hbound (fun a=>⟨hsub a,hall a (List.mem_finRange _)⟩)
  simpa [he] using hm

/-- The mask table contains {0} and is closed under adjoining
any vector. This small, executable boolean certificate checks exactly
67×16 extensions; the generic completeness argument above then
excludes omitted subspaces. -/
theorem mask_table_closed :
    maskList.all (fun m=>(List.finRange 16).all (fun a=>maskList.contains (extend m a)))=true := by decide

theorem mask_table_extend {m:Mask} (hm:m∈maskList) (a:Code) :
    extend m a∈maskList := by
  have hh:=(List.all_eq_true.mp mask_table_closed) m hm
  have he:=(List.all_eq_true.mp hh) a (List.mem_finRange _)
  simpa using he

theorem generate_subset (xs:List Code) : ∀m∈generate xs,m∈maskList := by
  induction xs with
  | nil => intro m hm; simp [generate] at hm; subst m; simp [maskList]
  | cons a xs ih =>
    intro m hm
    change m∈(generate xs++(generate xs).map (fun m=>extend m a)).eraseDups at hm
    rw [List.mem_eraseDups,List.mem_append] at hm
    rcases hm with hm|hm
    · exact ih m hm
    · obtain ⟨k,hk,rfl⟩:=List.mem_map.mp hm
      exact mask_table_extend (ih k hk) a

theorem mask_complete {k:Mask} (hbound:k<65536) (hk:validMask k) : k∈maskList :=
  generate_subset _ k (generate_complete hbound hk)

theorem mask_table_valid : maskList.all (fun m=>decide (validMask m ∧ m<65536))=true := by decide

theorem mask_valid_of_mem {m:Mask} (hm:m∈maskList) : validMask m ∧ m<65536 :=
  of_decide_eq_true ((List.all_eq_true.mp mask_table_valid) m hm)

def moduleMask (U:Submodule (ZMod 2) V) : Mask := by
  classical
  exact bits ((List.finRange 16).filter (fun a=>decide (decode a∈U)))

theorem moduleMask_mem (U:Submodule (ZMod 2) V) (a:Code) :
    inMask (moduleMask U) a ↔ decode a∈U := by
  classical
  unfold moduleMask
  rw [bits_mem,List.mem_filter]
  simp

theorem moduleMask_lt (U:Submodule (ZMod 2) V) : moduleMask U<65536 := by
  classical
  exact bits_lt _

theorem moduleMask_valid (U:Submodule (ZMod 2) V) : validMask (moduleMask U) := by
  refine ⟨(moduleMask_mem U 0).2 (by rw [decode_zero]; exact U.zero_mem),?_⟩
  intro a b ha hb
  apply (moduleMask_mem U _).2
  rw [decode_xor]
  exact U.add_mem ((moduleMask_mem U _).1 ha) ((moduleMask_mem U _).1 hb)

theorem moduleMask_complete (U:Submodule (ZMod 2) V) : moduleMask U∈maskList :=
  mask_complete (moduleMask_lt U) (moduleMask_valid U)

theorem maskModule_moduleMask (U:Submodule (ZMod 2) V) :
    maskModule (moduleMask U) (moduleMask_valid U)=U := by
  ext x
  obtain ⟨a,rfl⟩:=decode_surj x
  rw [mask_decode,moduleMask_mem]

theorem moduleMask_maskModule {m:Mask} (hm:m<65536) (hv:validMask m) :
    moduleMask (maskModule m hv)=m :=
  mask_eq_of_bits (moduleMask_lt _) hm (fun a=>(moduleMask_mem _ a).trans (mask_decode hv a))

theorem moduleMask_count (U:Submodule (ZMod 2) V) :
    bitCount (moduleMask U)=2^(Module.finrank (ZMod 2) U) := by
  classical
  letI : Fintype U := Fintype.ofFinite _
  have he:=Module.natCard_eq_pow_finrank (K:=ZMod 2) (V:=U)
  simp only [Nat.card_eq_fintype_card,ZMod.card] at he
  have hc:=card_maskModule (moduleMask U) (moduleMask_valid U)
  -- Convert finite cardinal to Nat.card so proof-dependent Fintype instances disappear.
  have hc':Nat.card (maskModule (moduleMask U) (moduleMask_valid U))=bitCount (moduleMask U):=by
    rw [Nat.card_eq_fintype_card]; exact hc
  rw [maskModule_moduleMask,Nat.card_eq_fintype_card] at hc'
  rw [←hc',he]

end
end DB
