import Representation
import Selectors
open Set
open scoped InnerProductSpace
namespace CW
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
structure Chain (E : Type*) [NormedAddCommGroup E] where
  N : ℕ
  p : ℕ→E
  hn : 0<N
  step : ∀ i<N, ‖p i-p (i+1)‖=1
  diam : ∀ i≤N,∀ j≤N, ‖p i-p j‖≤1
def Chain.anchor (P : Chain E) : U E :=
  ⟨P.p 0-P.p 1,P.step 0 P.hn⟩
def Anchored (e : U E) (p : E) : Set (U E→E) := {f | Selector f ∧ f e=p}
def Completion (P : Chain E) : Set (U E→E) :=
  {f | f∈Anchored P.anchor (P.p 0) ∧ ∀ i≤P.N, P.p i ∈ Body f}
theorem geom_edge {a : ℝ} (ha : 0<a) (hb : a<1) {u : U E} {r s : E}
    (hr : ‖r‖≤1) (hs : ‖s‖≤1) (h : a•r+(1-a)•s=u.val) : r=u.val ∧ s=u.val := by
  have H := inner_le_unit u r hr
  have J := inner_le_unit u s hs
  have K := congrArg (fun x : E => ⟪u.val,x⟫_ℝ) h
  simp only [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,u.property,one_pow] at K
  have R : ⟪u.val,r⟫_ℝ=1 := by
    by_contra! hne
    have hlt : ⟪u.val,r⟫_ℝ<1 := lt_of_le_of_ne H hne
    have h1 := mul_lt_mul_of_pos_left hlt ha
    have h2 := mul_le_mul_of_nonneg_left J (show 0≤1-a by linarith)
    linarith
  have S : ⟪u.val,s⟫_ℝ=1 := by rw [R,mul_one] at K; nlinarith
  exact ⟨inner_eq_unit u r hr R,inner_eq_unit u s hs S⟩
theorem completion_face (P : Chain E) {f g : U E→E} (hf : f∈Anchored P.anchor (P.p 0))
    (hg : g∈Anchored P.anchor (P.p 0)) {a : ℝ} (ha : 0<a) (hb : a<1)
    (hc : (fun u => a•f u+(1-a)•g u) ∈ Completion P) : f∈Completion P ∧ g∈Completion P := by
  have H (i : ℕ) (hi : i≤P.N) :
      ∃ x∈Body f, ∃ y∈Body g, P.p i = a•x+(1-a)•y := by
    have hm := hc.2 i hi
    rw [body_mix P.anchor hf.1 hg.1 ha.le hb.le] at hm
    exact hm
  let X (i : ℕ) : E := if hi : i≤P.N then Classical.choose (H i hi) else 0
  let Y (i : ℕ) : E := if hi : i≤P.N then
    Classical.choose (Classical.choose_spec (H i hi)).2 else 0
  have HX (i : ℕ) (hi : i≤P.N) : X i∈Body f := by
    simp only [X,dif_pos hi]
    exact (Classical.choose_spec (H i hi)).1
  have HY (i : ℕ) (hi : i≤P.N) : Y i∈Body g := by
    simp only [Y,dif_pos hi]
    exact (Classical.choose_spec (Classical.choose_spec (H i hi)).2).1
  have HP (i : ℕ) (hi : i≤P.N) : P.p i=a•X i+(1-a)•Y i := by
    simp only [X,Y,dif_pos hi]
    exact (Classical.choose_spec (Classical.choose_spec (H i hi)).2).2
  have steps (i : ℕ) (hi : i<P.N) : X i-X (i+1)=P.p i-P.p (i+1) ∧ Y i-Y (i+1)=P.p i-P.p (i+1) := by
    let u : U E := ⟨_,P.step i hi⟩
    have hi0 : i≤P.N := hi.le
    have hi1 : i+1≤P.N := hi
    apply geom_edge ha hb (u:=u)
    · exact body_diam hf.1 (HX i hi0) (HX (i+1) hi1)
    · exact body_diam hg.1 (HY i hi0) (HY (i+1) hi1)
    · change _=P.p i-P.p (i+1)
      rw [HP i hi0,HP (i+1) hi1]
      simp only [smul_sub]
      abel
  have H0X : X 0=P.p 0 := by
    have hw := body_width P.anchor hf.1
    have he := (diam_pair_unique hw P.anchor
      (HX 0 (Nat.zero_le _)) (HX 1 P.hn) (selector_mem hf.1 _) (selector_mem hf.1 _)
      (steps 0 P.hn).1 (hf.1.1 P.anchor)).1
    exact he.trans hf.2
  have H0Y : Y 0=P.p 0 := by
    have hw := body_width P.anchor hg.1
    have he := (diam_pair_unique hw P.anchor
      (HY 0 (Nat.zero_le _)) (HY 1 P.hn) (selector_mem hg.1 _) (selector_mem hg.1 _)
      (steps 0 P.hn).2 (hg.1.1 P.anchor)).1
    exact he.trans hg.2
  have eqX (i : ℕ) (hi : i≤P.N) : X i=P.p i := by
    induction i with
    | zero => exact H0X
    | succ i ih =>
      have h := (steps i hi).1
      rw [ih (Nat.le_of_succ_le hi)] at h
      exact sub_right_inj.mp h
  have eqY (i : ℕ) (hi : i≤P.N) : Y i=P.p i := by
    induction i with
    | zero => exact H0Y
    | succ i ih =>
      have h := (steps i hi).2
      rw [ih (Nat.le_of_succ_le hi)] at h
      exact sub_right_inj.mp h
  refine ⟨⟨hf,fun i hi => ?_⟩,⟨hg,fun i hi => ?_⟩⟩
  · rw [←eqX i hi]; exact HX i hi
  · rw [←eqY i hi]; exact HY i hi
theorem completion_isExtreme (P : Chain E) : IsExtreme ℝ (Anchored P.anchor (P.p 0)) (Completion P) := by
  refine ⟨fun _ h => h.1,?_⟩
  intro f hf g hg h hh hm
  obtain ⟨a,b,ha,hb,hab,he⟩ := hm
  have hb' : a<1 := by linarith
  have E : b=1-a := by linarith
  subst b
  have H : (fun u => a•f u+(1-a)•g u)∈Completion P := by
    change a•f+(1-a)•g ∈ Completion P
    rw [he]
    exact hh
  exact (completion_face P hf hg ha hb' H).1
def constraints (P : Chain E) : Set (U E→E) :=
  {f | ∀ i≤P.N, ∀ u, ⟪u.val,P.p i⟫_ℝ≤⟪u.val,f u⟫_ℝ}
theorem constraints_closed (P : Chain E) : IsClosed (constraints P) := by
  unfold constraints
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_iInter fun u =>
    isClosed_le continuous_const (continuous_const.inner (continuous_apply u))
theorem completion_compact (P : Chain E) : IsCompact (Completion P) := by
  have h := SelectorAux.compact (opp : U E→U E) (fun u => u.val) P.anchor (P.p 0) (constraints_closed P)
  convert h using 1
  ext f
  change ((Selector f ∧ f P.anchor=P.p 0) ∧ _) ↔ _
  unfold SelectorAux.family constraints Selector Body
  simp only [Set.mem_setOf_eq]
  tauto
theorem completion_nonempty (P : Chain E) {W : Set E} (hw : Width W) (hP : ∀ i≤P.N,P.p i∈W) :
    (Completion P).Nonempty := by
  have H := (diam_pair_unique hw P.anchor (hP 0 (Nat.zero_le _)) (hP 1 P.hn)
    (select_mem hw _) (select_mem hw _) rfl ((select_selector hw).1 P.anchor)).1
  refine ⟨select hw,⟨select_selector hw,H.symm⟩,fun i hi => width_subset hw (hP i hi)⟩
theorem extremal_completion (P : Chain E) {W : Set E} (hw : Width W) (hP : ∀ i≤P.N,P.p i∈W) :
    ∃ f∈Completion P, f∈(Anchored P.anchor (P.p 0)).extremePoints ℝ := by
  obtain ⟨f,hf⟩ := (completion_compact P).extremePoints_nonempty (completion_nonempty P hw hP)
  exact ⟨f,hf.1,(completion_isExtreme P).extremePoints_subset_extremePoints hf⟩
end CW
