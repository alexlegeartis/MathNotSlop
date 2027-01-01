import Operator
open Set Filter Topology Complex
open scoped ComplexConjugate
noncomputable section
namespace Stroethoff
def ConstantPart (m:M) (F:M→ℂ) : Prop := ∃ c:ℂ,∀ n∈part m,F n=c
lemma constantPart_iff (P:HoffmanInput) (m:M) (F:M→ℂ) :
    ConstantPart m F ↔ IsConstant (pull P.L m F) := by
  constructor
  · rintro ⟨c,h⟩
    refine ⟨c,fun z hz=>?_⟩
    change pull P.L m F (⟨z,hz⟩:Disk).val=c
    rw [pull_in]
    apply h
    rw [←P.range_eq m]
    exact ⟨_,rfl⟩
  · rintro ⟨c,h⟩
    refine ⟨c,fun n hn=>?_⟩
    rw [←P.range_eq m] at hn
    obtain ⟨z,rfl⟩:=hn
    simpa only [pull_in] using h z.val z.property
lemma mode3Part_iff (P:HoffmanInput) (m:M) (s t:Symbol) :
    Mode3 (pairPull P m s) (pairPull P m t) ↔
      ∃ a b:ℂ,(a≠0∨b≠0) ∧ ConstantPart m (fun n=>a*symM s n+b*symM t n) := by
  constructor
  · rintro ⟨a,b,c,h,hc⟩
    refine ⟨a,b,h,c,fun n hn=>?_⟩
    rw [←P.range_eq m] at hn
    obtain ⟨z,rfl⟩:=hn
    simpa only [pairPull,pull_in] using hc z.val z.property
  · rintro ⟨a,b,h,c,hc⟩
    refine ⟨a,b,c,h,fun z hz=>?_⟩
    change a*pairPull P m s (⟨z,hz⟩:Disk).val+b*pairPull P m t (⟨z,hz⟩:Disk).val=c
    simp [pairPull,pull,extendF,hz]
    apply hc
    rw [←P.range_eq m]
    exact ⟨_,rfl⟩
lemma const_sym_ext (C:CoronaInput) (s:Symbol) (h:IsConstant (symD s)) : ∃ c:ℂ,∀ m:M,symM s m=c := by
  obtain ⟨c,hc⟩:=h
  have hc' : IsClosed {m:M|symM s m=c} := isClosed_eq (sym_cont s) continuous_const
  have hr : range ev ⊆ {m:M|symM s m=c} := by
    rintro _ ⟨z,rfl⟩
    change symM s (ev z)=c
    rw [←sym_ev]
    exact hc z.val z.property
  exact ⟨c,fun m=>closure_minimal hr hc' (C m)⟩
lemma nonconst_disk (C:CoronaInput) (P:HoffmanInput) (m:M) (s:Symbol)
    (h:¬IsConstant (pairPull P m s)) : ¬IsConstant (symD s) := by
  intro H
  obtain ⟨c,hc⟩:=const_sym_ext C s H
  apply h
  refine ⟨c,fun z hz=>?_⟩
  change pairPull P m s (⟨z,hz⟩:Disk).val=c
  rw [pairPull,pull_in]
  exact hc _
lemma nonconst_FG (C:CoronaInput) (P:HoffmanInput) (s:Sites) :
    ¬IsConstant (symD s.F) ∧ ¬IsConstant (symD s.G) := by
  obtain ⟨m1,m2,m3,_,_,_,_,_,_,_,_,_,_,_,_,h1,_,_⟩ := special_parts C P s
  exact ⟨nonconst_disk C P m1 s.F h1.2.2.2.1,nonconst_disk C P m1 s.G h1.2.2.2.2⟩
def standardSites : Sites where
  a := 1
  b := -1
  c := I
  ua := by simp
  ub := by simp
  uc := by simp
  ab := by norm_num
  ac := by intro h; have e:=congrArg Complex.re h; simp at e
  bc := by intro h; have e:=congrArg Complex.re h; simp at e
end Stroethoff
