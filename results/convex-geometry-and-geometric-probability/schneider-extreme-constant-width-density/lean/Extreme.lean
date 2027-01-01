import PathFace
import WidthSemantics
open Set
open scoped InnerProductSpace
namespace CW
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
theorem extreme_body (e : U E) (p : E) {f : U E→E} (hf : f∈(Anchored e p).extremePoints ℝ) :
    ExtremeWidth (Body f) := by
  have Hf : Selector f := hf.1.1
  refine ⟨body_width e Hf,?_⟩
  intro a ha hb A B hA hB hmix
  let g := select hA
  let h := select hB
  have Hg : Selector g := select_selector hA
  have Hh : Selector h := select_selector hB
  have h0 : f=(fun u => a•g u+(1-a)•h u) := by
    apply selector_unique e Hf (mix_selector Hg Hh ha.le hb.le)
    rw [body_mix e Hg Hh ha.le hb.le]
    simpa [g,h,body_select hA,body_select hB] using hmix
  let G : U E→E := fun u => g u+(p-g e)
  let H : U E→E := fun u => h u+(p-h e)
  have HG : G∈Anchored e p := ⟨shift_selector Hg _,by change g e+(p-g e)=p; abel⟩
  have HH : H∈Anchored e p := ⟨shift_selector Hh _,by change h e+(p-h e)=p; abel⟩
  have hp := congrFun h0 e
  rw [hf.1.2] at hp
  have hs : a•(p-g e)+(1-a)•(p-h e)=0 := by
    simp only [smul_sub]
    rw [show a•p-a•g e+((1-a)•p-(1-a)•h e) =
      (a•p+(1-a)•p)-(a•g e+(1-a)•h e) by abel,
      ←add_smul,show a+(1-a)=1 by ring,one_smul,←hp,sub_self]
  have fe : f=a•G+(1-a)•H := by
    funext u
    have hu := congrFun h0 u
    change f u=a•(g u+(p-g e))+(1-a)•(h u+(p-h e))
    simp only [smul_add]
    rw [show a•g u+a•(p-g e)+((1-a)•h u+(1-a)•(p-h e)) =
      (a•g u+(1-a)•h u)+(a•(p-g e)+(1-a)•(p-h e)) by abel,hs,add_zero]
    exact hu
  have hop : f∈openSegment ℝ G H := ⟨a,1-a,ha,by linarith,by ring,fe.symm⟩
  have hG : G=f := hf.2 HG HH hop
  have hH : H=f := hf.2 HH HG (by rwa [openSegment_symm])
  refine ⟨g e-p,h e-p,?_ ,?_⟩
  · have E1 : g=(fun u => f u+(g e-p)) := by
      rw [← hG]; funext u; change g u=g u+(p-g e)+(g e-p); abel
    calc
      A = Body g := (body_select hA).symm
      _ = Body (fun u => f u+(g e-p)) := congrArg Body E1
      _ = _ := body_shift f _
  · have E1 : h=(fun u => f u+(h e-p)) := by
      rw [← hH]; funext u; change h u=h u+(p-h e)+(h e-p); abel
    calc
      B = Body h := (body_select hB).symm
      _ = Body (fun u => f u+(h e-p)) := congrArg Body E1
      _ = _ := body_shift f _
theorem approximate_completion (P : Chain E) {f g : U E→E} (hf : Selector f)
    (hg : g∈Completion P) {ε : ℝ} (he : 0≤ε)
    (net : ∀ u : U E, ∃ i≤P.N, ‖P.p i-f u‖≤ε) :
    Close ε (Body f) (Body g) := by
  have lower (u : U E) : ⟪u.val,f u⟫_ℝ-⟪u.val,g u⟫_ℝ≤ε := by
    obtain ⟨i,hi,H⟩ := net u
    have J := real_inner_le_norm u.val (f u-P.p i)
    rw [norm_sub_rev (f u) (P.p i),u.property,one_mul,inner_sub_right] at J
    have K := hg.2 i hi u
    linarith
  apply support_close P.anchor hf hg.1.1 he
  intro u
  have H := lower u
  have J := lower (opp u)
  have K := congrArg (fun x : E => ⟪u.val,x⟫_ℝ) (hf.1 u)
  have M := congrArg (fun x : E => ⟪u.val,x⟫_ℝ) (hg.1.1.1 u)
  simp only [opp_val,inner_neg_left,inner_sub_right,real_inner_self_eq_norm_sq,u.property,one_pow] at J K M
  exact abs_le.mpr ⟨by linarith, H⟩
/-- Classical Lebesgue–Pál completion, using the exact attained support slab model. -/
def CompletionInput (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : Prop :=
  ∀ P : Set E, (∀ x∈P,∀ y∈P, ‖x-y‖≤1) → (∃ x∈P,∃ y∈P,‖x-y‖=1) →
    ∃ W, SlabWidth W ∧ P⊆W
theorem finish_from_chain (C : CompletionInput E) {f : U E→E} (hf : Selector f)
    (P : Chain E) {ε : ℝ} (he : 0≤ε)
    (net : ∀ u, ∃ i≤P.N, ‖P.p i-f u‖≤ε) :
    ∃ W, ExtremeWidth W ∧ Close ε (Body f) W := by
  let S : Set E := {x | ∃ i≤P.N,x=P.p i}
  have diam : ∀ x∈S,∀ y∈S,‖x-y‖≤1 := by
    rintro x ⟨i,hi,rfl⟩ y ⟨j,hj,rfl⟩
    exact P.diam i hi j hj
  have edge : ∃ x∈S,∃ y∈S,‖x-y‖=1 := ⟨_,⟨0,Nat.zero_le _,rfl⟩,_,⟨1,P.hn,rfl⟩,P.step 0 P.hn⟩
  obtain ⟨V,hV,hS⟩ := C S diam edge
  have hw := (width_iff_slab V).mpr hV
  obtain ⟨g,hg,hge⟩ := extremal_completion P hw (fun i hi => hS ⟨i,hi,rfl⟩)
  exact ⟨Body g,extreme_body P.anchor (P.p 0) hge,approximate_completion P hf hg he net⟩
end CW
