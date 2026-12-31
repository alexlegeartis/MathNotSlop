import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic
namespace Burton
open Finset
open scoped BigOperators
abbrev Bit := ZMod 2

/-- Finite disjoint parity blocks, with dependencies strictly descending
in an integer rank. A source may be a free port (rank zero). -/
structure System (P B:Type*) [DecidableEq P] where
  ports : B → Finset P
  owner : P → Option B
  owns : ∀p b, owner p=some b ↔ p∈ports b
  rank : B → ℕ
  rank_pos : ∀b,0<rank b
  source : B → Finset P
  constant : B → Bit
  coeff : B → P → Bit
  lower : ∀b,∀q∈source b, (Option.elim (owner q) 0 rank)<rank b

variable {P B:Type*} [DecidableEq P] (S:System P B)

def portRank (p:P) : ℕ := (S.owner p).elim 0 S.rank
def Pivot := ∀b:B,{p:P // p∈S.ports b}

variable (v:Pivot S)

theorem owner_pivot (b:B) : S.owner (v b).1=some b :=
  (S.owns _ _).2 (v b).2

theorem rank_of_owner {p:P} {b:B} (h:S.owner p=some b) : portRank S p=S.rank b := by
  simp [portRank,h]

noncomputable def mask (u:P→Bit) (p:P) : Bit :=
  (measure (portRank S)).wf.fix
    (fun p rec=>
      match h:S.owner p with
      | none=>u p
      | some b=>if p=(v b).val then
        S.constant b +
        (∑ q ∈ (S.source b).attach,
          S.coeff b q.val * rec q.val
            (by
              change portRank S q.val<portRank S p
              rw [rank_of_owner S h]
              exact S.lower b q.val q.property)) -
        ∑ q ∈ (S.ports b).erase p,u q
      else u p) p

theorem mask_free (u:P→Bit) {p:P} (h:S.owner p=none) : mask S v u p=u p := by
  unfold mask
  rw [WellFounded.fix_eq]
  split <;> simp_all

theorem mask_nonpivot (u:P→Bit) {p:P} {b:B} (h:S.owner p=some b)
    (hp:p≠(v b).val) : mask S v u p=u p := by
  unfold mask
  rw [WellFounded.fix_eq]
  split
  · simp_all
  · rename_i b' hb
    have he:b'=b:=Option.some.inj (hb.symm.trans h)
    subst b'
    simp [hp]

theorem mask_pivot (u:P→Bit) (b:B) :
    mask S v u (v b).val =
      S.constant b + (∑q∈S.source b,S.coeff b q*mask S v u q) -
      ∑q∈(S.ports b).erase (v b).val,u q := by
  conv_lhs => unfold mask; rw [WellFounded.fix_eq]
  have ho:=owner_pivot S v b
  split
  · simp_all
  · rename_i b' hb
    have he:b'=b:=Option.some.inj (hb.symm.trans ho)
    subst b'
    rw [←Finset.sum_attach (S.source b) (fun q=>S.coeff b q*mask S v u q)]
    rw [if_pos rfl]
    rfl

theorem mask_on_other (u:P→Bit) {p:P} {b:B} (hp:p∈(S.ports b).erase (v b).val) :
    mask S v u p=u p := mask_nonpivot S v u ((S.owns p b).2 (mem_of_mem_erase hp)) (ne_of_mem_erase hp)

/-- Every check is satisfied exactly by the well-founded assignment. -/
theorem mask_equation (u:P→Bit) (b:B) :
    ∑p∈S.ports b,mask S v u p =
      S.constant b + ∑q∈S.source b,S.coeff b q*mask S v u q := by
  rw [←sum_erase_add _ _ (v b).property,mask_pivot]
  have he : ∑p∈(S.ports b).erase (v b).val,mask S v u p =
      ∑p∈(S.ports b).erase (v b).val,u p := sum_congr rfl fun p hp=>mask_on_other S v u hp
  rw [he]
  ring

def Solves (u m:P→Bit) : Prop :=
  (∀p,S.owner p=none→m p=u p) ∧
  (∀p b,S.owner p=some b→p≠(v b).val→m p=u p) ∧
  ∀b,∑p∈S.ports b,m p=S.constant b+∑q∈S.source b,S.coeff b q*m q

theorem mask_solves (u:P→Bit) : Solves S v u (mask S v u) :=
  ⟨fun _ h=>mask_free S v u h,fun _ _ h hp=>mask_nonpivot S v u h hp,mask_equation S v u⟩

theorem solves_unique (u m:P→Bit) (hm:Solves S v u m) : m=mask S v u := by
  funext p
  apply (measure (portRank S)).wf.induction p
  intro p ih
  cases h:S.owner p with
  | none=>rw [hm.1 p h,mask_free S v u h]
  | some b=>
    by_cases hp:p=(v b).val
    · have hEq:=hm.2.2 b
      rw [←sum_erase_add _ _ (v b).property] at hEq
      have hsum : ∑q∈S.source b,S.coeff b q*m q =
           ∑q∈S.source b,S.coeff b q*mask S v u q := by
        apply sum_congr rfl
        intro q hq
        rw [ih q (by change portRank S q<portRank S p; rw [rank_of_owner S h]; exact S.lower b q hq)]
      have hother : ∑q∈(S.ports b).erase (v b).val,m q =
          ∑q∈(S.ports b).erase (v b).val,u q := by
        apply sum_congr rfl
        intro q hq
        exact hm.2.1 q b ((S.owns q b).2 (mem_of_mem_erase hq)) (ne_of_mem_erase hq)
      rw [hsum,hother] at hEq
      rw [hp,mask_pivot]
      linear_combination hEq
    · rw [hm.2.1 p b h hp,mask_nonpivot S v u h hp]

/-- Retarget a parity block's suppressed primitive bit. Old output
coordinates are the new non-pivot primitive coordinates; the otherwise
unused old pivot primitive is carried into the new pivot slot. -/
noncomputable def retarget (w:Pivot S) (u:P→Bit) (p:P) : Bit :=
  match S.owner p with
  | none=>u p
  | some b=>if p=(w b).val then u (v b).val else mask S v u p

theorem retarget_pivot (w:Pivot S) (u:P→Bit) (b:B) :
    retarget S v w u (w b).val=u (v b).val := by
  simp [retarget,owner_pivot]

theorem retarget_nonpivot (w:Pivot S) (u:P→Bit) {p:P} {b:B}
    (h:S.owner p=some b) (hp:p≠(w b).val) :
    retarget S v w u p=mask S v u p := by simp [retarget,h,hp]

theorem retarget_free (w:Pivot S) (u:P→Bit) {p:P} (h:S.owner p=none) :
    retarget S v w u p=u p := by simp [retarget,h]

/-- Retargeting gives exactly the same output field. -/
theorem mask_retarget (w:Pivot S) (u:P→Bit) :
    mask S w (retarget S v w u)=mask S v u := by
  symm
  apply solves_unique S w (retarget S v w u)
  refine ⟨?_,?_,mask_equation S v u⟩
  · intro p h
    rw [mask_free S v u h,retarget_free S v w u h]
  · intro p b h hp
    exact (retarget_nonpivot S v w u h hp).symm

theorem retarget_inverse (w:Pivot S) (u:P→Bit) :
    retarget S w v (retarget S v w u)=u := by
  funext p
  cases h:S.owner p with
  | none=>rw [retarget_free S w v _ h,retarget_free S v w u h]
  | some b=>
    by_cases hp:p=(v b).val
    · rw [hp,retarget_pivot,retarget_pivot]
    · rw [retarget_nonpivot S w v _ h hp,mask_retarget,mask_nonpivot S v u h hp]

def Closed (K:Finset P) : Prop :=
  ∀p∈K,∀b,S.owner p=some b→S.ports b⊆K ∧ S.source b⊆K

theorem mask_local (u u':P→Bit) (K:Finset P) (hK:Closed S K)
    (hu:∀p∈K,u p=u' p) {p:P} (hp:p∈K) :
    mask S v u p=mask S v u' p := by
  induction p using (measure (portRank S)).wf.induction with
  | h p ih=>
    cases h:S.owner p with
    | none=>rw [mask_free S v u h,mask_free S v u' h,hu p hp]
    | some b=>
      by_cases hpiv:p=(v b).val
      · have hk:=hK p hp b h
        rw [hpiv,mask_pivot,mask_pivot]
        congr 1
        · apply congrArg (S.constant b + ·)
          apply sum_congr rfl
          intro q hq
          rw [ih q (by change portRank S q<portRank S p; rw [rank_of_owner S h]; exact S.lower b q hq) (hk.2 hq)]
        · exact sum_congr rfl fun q hq=>hu q (hk.1 (mem_of_mem_erase hq))
      · rw [mask_nonpivot S v u h hpiv,mask_nonpivot S v u' h hpiv,hu p hp]

theorem retarget_local (w:Pivot S) (u u':P→Bit) (K:Finset P) (hK:Closed S K)
    (hu:∀p∈K,u p=u' p) {p:P} (hp:p∈K) :
    retarget S v w u p=retarget S v w u' p := by
  cases h:S.owner p with
  | none=>rw [retarget_free S v w u h,retarget_free S v w u' h,hu p hp]
  | some b=>
    by_cases hpiv:p=(w b).val
    · rw [hpiv,retarget_pivot,retarget_pivot]
      exact hu _ ((hK p hp b h).1 (v b).2)
    · rw [retarget_nonpivot S v w u h hpiv,retarget_nonpivot S v w u' h hpiv]
      exact mask_local S v u u' K hK hu hp

noncomputable def dep (p:P) : Finset P :=
  (measure (portRank S)).wf.fix
    (fun p rec=>match h:S.owner p with
      | none=>{p}
      | some b=>S.ports b ∪ (S.source b).attach.biUnion (fun q=>rec q.val (by
          change portRank S q.val<portRank S p
          rw [rank_of_owner S h]
          exact S.lower b q.val q.property))) p

theorem dep_free {p:P} (h:S.owner p=none) : dep S p={p} := by
  unfold dep
  rw [WellFounded.fix_eq]
  split <;> simp_all

theorem dep_owned {p:P} {b:B} (h:S.owner p=some b) :
    dep S p=S.ports b ∪ (S.source b).biUnion (dep S) := by
  conv_lhs => unfold dep; rw [WellFounded.fix_eq]
  split
  · simp_all
  · rename_i b' hb
    have he:b'=b:=Option.some.inj (hb.symm.trans h)
    subst b'
    ext z
    simp [Finset.mem_biUnion,dep]

theorem mem_dep (p:P) : p∈dep S p := by
  cases h:S.owner p with
  | none=>simp [dep_free S h]
  | some b=>rw [dep_owned S h]; exact mem_union_left _ ((S.owns p b).1 h)

theorem dep_closed (p:P) : Closed S (dep S p) := by
  apply (measure (portRank S)).wf.induction p
  intro p ih
  cases h:S.owner p with
  | none=>
    rw [dep_free S h]
    intro q hq b hb
    have he:q=p:=by simpa using hq
    subst q
    rw [h] at hb
    contradiction
  | some b=>
    rw [dep_owned S h]
    intro q hq c hc
    rcases mem_union.mp hq with hq|hq
    · have he:b=c:=Option.some.inj (((S.owns q b).2 hq).symm.trans hc)
      subst c
      refine ⟨subset_union_left,?_⟩
      intro r hr
      exact mem_union_right _ (mem_biUnion.mpr ⟨r,hr,mem_dep S r⟩)
    · obtain ⟨z,hz,hqz⟩:=mem_biUnion.mp hq
      have hzlt:portRank S z<portRank S p := by
        rw [rank_of_owner S h]; exact S.lower b z hz
      have hh:=ih z hzlt q hqz c hc
      have hsub : dep S z⊆S.ports b∪(S.source b).biUnion (dep S) :=
        fun r hr=>mem_union_right _ (mem_biUnion.mpr ⟨z,hz,hr⟩)
      exact ⟨hh.1.trans hsub,hh.2.trans hsub⟩

noncomputable def close (F:Finset P) : Finset P := F.biUnion (dep S)
theorem subset_close (F:Finset P) : F⊆close S F := fun p hp=>mem_biUnion.mpr ⟨p,hp,mem_dep S p⟩
theorem close_closed (F:Finset P) : Closed S (close S F) := by
  intro p hp b hb
  obtain ⟨q,hq,hpq⟩:=mem_biUnion.mp hp
  have hh:=dep_closed S q p hpq b hb
  have hsub:dep S q⊆close S F:=fun z hz=>mem_biUnion.mpr ⟨q,hq,hz⟩
  exact ⟨hh.1.trans hsub,hh.2.trans hsub⟩

/-- Restrict to a finite closed set: retargeting is literally a
permutation of the finite Boolean cube. This is the finite uniformity
mechanism, without Fourier analysis. -/
def extend (K:Finset P) (u:K→Bit) (p:P) : Bit := if h:p∈K then u ⟨p,h⟩ else 0
noncomputable def retargetFinite (w:Pivot S) (K:Finset P) (u:K→Bit) : K→Bit :=
  fun p=>retarget S v w (extend K u) p.val

theorem retargetFinite_val (w:Pivot S) (K:Finset P) (hK:Closed S K) (u:P→Bit) (p:K) :
    retargetFinite S v w K (fun q=>u q.val) p=retarget S v w u p.val := by
  apply retarget_local S v w _ _ K hK _ p.property
  intro q hq
  simp [extend,hq]

noncomputable def retargetEquiv (w:Pivot S) (K:Finset P) (hK:Closed S K) : (K→Bit)≃(K→Bit) where
  toFun := retargetFinite S v w K
  invFun := retargetFinite S w v K
  left_inv := by
    intro u
    funext p
    have hh:=retargetFinite_val S w v K hK (retarget S v w (extend K u)) p
    change retargetFinite S w v K (fun q=>retarget S v w (extend K u) q.val) p=u p
    rw [hh,retarget_inverse]
    simp [extend,p.property]
  right_inv := by
    intro u
    funext p
    have hh:=retargetFinite_val S v w K hK (retarget S w v (extend K u)) p
    change retargetFinite S v w K (fun q=>retarget S w v (extend K u) q.val) p=u p
    rw [hh,retarget_inverse]
    simp [extend,p.property]

end Burton
