import Correspondence
noncomputable section
open Finset Set Function
namespace BCZ

-- Finite strict gap between distinct realized distance values. This
-- stronger choice makes both label uniqueness and label comparison direct:
-- no appeal to a simultaneous canonical permutation is necessary.
def Gap {α:Type*} (A:PD α) (ε:ℝ) : Prop :=
  ∀ a b c d, A.d a b≠A.d c d→ 5*ε < |A.d a b-A.d c d|

theorem positive_threshold {α:Type*} [Fintype α] (f:α→ℝ) :
    ∃ η:ℝ,0<η∧∀ x,0<f x→η≤f x := by
  classical
  have H (s:Finset α) : ∃ η:ℝ,0<η∧∀ x∈s,0<f x→η≤f x := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,by norm_num,by simp⟩
    | @insert x s hx ih =>
      obtain ⟨η,hη,h⟩ := ih
      by_cases hp : 0<f x
      · refine ⟨min η (f x),lt_min hη hp,?_⟩
        intro a ha hfa
        rcases Finset.mem_insert.mp ha with rfl|ha
        · exact min_le_right _ _
        · exact (min_le_left _ _).trans (h a ha hfa)
      · refine ⟨η,hη,?_⟩
        intro a ha hfa
        rcases Finset.mem_insert.mp ha with rfl|ha
        · contradiction
        · exact h a ha hfa
  obtain ⟨η,hη,h⟩ := H univ
  exact ⟨η,hη,fun a=>h a (mem_univ _)⟩

theorem exists_gap {α:Type*} [Fintype α] (A:PD α) :
    ∃ ε:ℝ,0<ε∧Gap A ε := by
  obtain ⟨η,hη,h⟩ := positive_threshold (fun p:(α×α)×(α×α)=>|A.d p.1.1 p.1.2-A.d p.2.1 p.2.2|)
  refine ⟨η/6,by positivity,?_⟩
  intro a b c d hne
  have hp : 0 < |A.d a b-A.d c d| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have H := h ((a,b),(c,d)) hp
  change η≤|A.d a b-A.d c d| at H
  linarith

theorem gap_eq {α:Type*} {A:PD α} {ε:ℝ} (h:Gap A ε) {a b c d:α}
    (hsmall:|A.d a b-A.d c d|≤5*ε) : A.d a b=A.d c d := by
  by_contra hn
  exact (not_lt_of_ge hsmall) (h a b c d hn)

def Label {α β:Type*} (A:PD α) (B:PD β) (ε:ℝ) (f:β→α) : Prop :=
  Surjective f ∧ ∀ x y, |B.d x y-A.d (f x) (f y)|≤2*ε

theorem label_of_corr {α β:Type*} [Nonempty β] {A:PD α} {B:PD β}
    (hA:A.Separating) {ε:ℝ} (hε:0<ε) (hg:Gap A ε)
    (R:Corr β α) (hr:R.distortion B A≤2*ε) :
    ∃ f:β→α,Label A B ε f := by
  let f : β→α := fun b=>Classical.choose (R.left b)
  have hf : ∀ b,(b,f b)∈R.rel := fun b=>Classical.choose_spec (R.left b)
  have H := Corr.dis_le_iff.mp hr
  have hu : ∀ b a,(b,a)∈R.rel→f b=a := by
    intro b a ha
    have H' := H b (f b) b a (hf b) ha
    rw [B.self,zero_sub,abs_neg,abs_of_nonneg (A.nonneg _ _)] at H'
    apply hA
    have He : |A.d (f b) a-A.d a a|≤5*ε := by
      rw [A.self,sub_zero,abs_of_nonneg (A.nonneg _ _)]
      linarith
    rw [gap_eq hg He,A.self]
  refine ⟨f,⟨?_,?_⟩⟩
  · intro a; obtain ⟨b,hb⟩ := R.right a; exact ⟨b,hu b a hb⟩
  · intro b b'; exact H _ _ _ _ (hf b) (hf b')

-- Compared along any sufficiently good correspondence, the two label
-- metrics agree exactly. This also proves independence of labels on
-- one space, by taking the identity correspondence.
theorem labels_match {α β γ:Type*} [Nonempty β]
    {A:PD α} {B:PD β} {C:PD γ} {ε:ℝ} (hg:Gap A ε)
    {f:β→α} {g:γ→α} (hf:Label A B ε f) (hg':Label A C ε g)
    (R:Corr β γ) (hr:R.distortion B C≤ε) :
    ∀ x y x' y', (x,y)∈R.rel→(x',y')∈R.rel→
      A.d (f x) (f x')=A.d (g y) (g y') := by
  intro x y x' y' hx hx'
  apply gap_eq hg
  have H1 := hf.2 x x'
  have H2 := Corr.dis_le_iff.mp hr _ _ _ _ hx hx'
  have H3 := hg'.2 y y'
  have he : A.d (f x) (f x')-A.d (g y) (g y') =
    -(B.d x x'-A.d (f x) (f x'))+(B.d x x'-C.d y y')+(C.d y y'-A.d (g y) (g y')) := by ring
  rw [he]
  have H := (abs_add_le (-(B.d x x'-A.d (f x) (f x'))+(B.d x x'-C.d y y')) (C.d y y'-A.d (g y) (g y'))).trans
    (add_le_add (abs_add_le (-(B.d x x'-A.d (f x) (f x'))) (B.d x x'-C.d y y')) (le_refl _))
  rw [abs_neg] at H
  linarith

theorem mix_labels_dis_le {α β γ:Type*} [Nonempty β]
    {A:PD α} {B:PD β} {C:PD γ} {ε:ℝ} (hg:Gap A ε)
    {f:β→α} {g:γ→α} (hf:Label A B ε f) (hg':Label A C ε g)
    (R:Corr β γ) (hr:R.distortion B C≤ε) (t:ℝ) (ht:0≤t) (ht1:t≤1) :
    R.distortion (B.mix (A.pull f) t ht ht1) (C.mix (A.pull g) t ht ht1)≤
      (1-t)*R.distortion B C := by
  apply Corr.dis_le_iff.mpr
  intro x y x' y' hx hx'
  have H := labels_match hg hf hg' R hr x y x' y' hx hx'
  have H' := Corr.dis_le_iff.mp (show R.distortion B C≤R.distortion B C from le_rfl) _ _ _ _ hx hx'
  have he : (B.mix (A.pull f) t ht ht1).d x x'-(C.mix (A.pull g) t ht ht1).d y y' =
    (1-t)*(B.d x x'-C.d y y') := by
    simp only [PD.mix_dist,PD.pull,H]; ring
  rw [he,abs_mul,abs_of_nonneg (sub_nonneg.mpr ht1)]
  exact mul_le_mul_of_nonneg_left H' (sub_nonneg.mpr ht1)

theorem mix_time_dis_le {α β:Type*} [Fintype β] [Nonempty β]
    {A:PD α} {B:PD β} {ε:ℝ} {f:β→α}
    (hf:Label A B ε f) (s t:ℝ) (hs:0≤s) (hst:s≤1) (ht:0≤t) (htt:t≤1) :
    (Corr.graph id surjective_id).distortion (B.mix (A.pull f) s hs hst) (B.mix (A.pull f) t ht htt)≤
      |s-t| * (2*ε) := by
  apply Corr.dis_graph_le
  intro x x'
  have he : (B.mix (A.pull f) s hs hst).d x x'-(B.mix (A.pull f) t ht htt).d (id x) (id x') =
    (t-s)*(B.d x x'-A.d (f x) (f x')) := by simp only [PD.mix_dist,PD.pull,id_eq]; ring
  rw [he,abs_mul,abs_sub_comm t s]
  exact mul_le_mul_of_nonneg_left (hf.2 _ _) (abs_nonneg _)

-- The contraction remains inside the same radius: the selected label
-- is a surjection, and the distance error shrinks by the factor 1-t.
theorem mix_to_center {α β:Type*} [Fintype β] [Nonempty β]
    {A:PD α} {B:PD β} {ε:ℝ} {f:β→α}
    (hf:Label A B ε f) (t:ℝ) (ht:0≤t) (ht1:t≤1) :
    (Corr.graph f hf.1).distortion (B.mix (A.pull f) t ht ht1) A≤(1-t)*(2*ε) := by
  apply Corr.dis_graph_le
  intro x x'
  have he : (B.mix (A.pull f) t ht ht1).d x x'-A.d (f x) (f x')=
    (1-t)*(B.d x x'-A.d (f x) (f x')) := by simp only [PD.mix_dist,PD.pull]; ring
  rw [he,abs_mul,abs_of_nonneg (sub_nonneg.mpr ht1)]
  exact mul_le_mul_of_nonneg_left (hf.2 _ _) (sub_nonneg.mpr ht1)

end BCZ
