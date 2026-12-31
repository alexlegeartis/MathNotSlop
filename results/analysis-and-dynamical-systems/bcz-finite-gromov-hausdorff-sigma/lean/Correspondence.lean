import FiniteMetric
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.Ring.Abs
noncomputable section
open Finset Set Function
namespace BCZ

@[ext] structure Corr (α β:Type*) where
  rel : Finset (α×β)
  left : ∀ a:α,∃ b:β,(a,b)∈rel
  right : ∀ b:β,∃ a:α,(a,b)∈rel

instance {α β:Type*} [Fintype α] [Fintype β] : Finite (Corr α β) :=
  Finite.of_injective Corr.rel (fun R S h=>Corr.ext h)
instance {α β:Type*} [Fintype α] [Fintype β] : Fintype (Corr α β) :=
  Fintype.ofFinite _
instance {α β:Type*} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β] : Nonempty (Corr α β) :=
  ⟨⟨univ,fun a=>⟨Classical.choice ‹Nonempty β›,mem_univ _⟩,
    fun b=>⟨Classical.choice ‹Nonempty α›,mem_univ _⟩⟩⟩

theorem Corr.nonempty_rel {α β:Type*} [Nonempty α] (R:Corr α β) : R.rel.Nonempty := by
  obtain ⟨b,hb⟩ := R.left (Classical.choice ‹Nonempty α›)
  exact ⟨(_,b),hb⟩

def Corr.distortion {α β:Type*} [Nonempty α] (D:PD α) (E:PD β) (R:Corr α β) : ℝ :=
  (R.rel×ˢR.rel).sup' (Finset.Nonempty.product R.nonempty_rel R.nonempty_rel)
    (fun p=>|D.d p.1.1 p.2.1-E.d p.1.2 p.2.2|)

theorem Corr.dis_le_iff {α β:Type*} [Nonempty α] {D:PD α} {E:PD β} {R:Corr α β} {δ:ℝ} :
    R.distortion D E≤δ ↔
      ∀ a b a' b', (a,b)∈R.rel→(a',b')∈R.rel→|D.d a a'-E.d b b'|≤δ := by
  constructor
  · intro h a b a' b' hp hq
    exact (Finset.le_sup' (fun p:(α×β)×(α×β)=>|D.d p.1.1 p.2.1-E.d p.1.2 p.2.2|) (show ((a,b),(a',b'))∈R.rel×ˢR.rel from Finset.mem_product.mpr ⟨hp,hq⟩)).trans h
  · intro h
    apply Finset.sup'_le
    intro p hp
    obtain ⟨h1,h2⟩ := Finset.mem_product.mp hp
    exact h _ _ _ _ h1 h2

theorem Corr.dis_nonneg {α β:Type*} [Nonempty α] (D:PD α) (E:PD β) (R:Corr α β) : 0≤R.distortion D E := by
  obtain ⟨b,hb⟩ := R.left (Classical.choice ‹Nonempty α›)
  have he := Corr.dis_le_iff.mp (show R.distortion D E≤R.distortion D E from le_rfl) _ _ _ _ hb hb
  exact (abs_nonneg _).trans he

def Corr.flip {α β:Type*} (R:Corr α β) : Corr β α where
  rel := R.rel.map ⟨Prod.swap,Prod.swap_injective⟩
  left b := by obtain ⟨a,ha⟩ := R.right b; exact ⟨a,Finset.mem_map.mpr ⟨(a,b),ha,rfl⟩⟩
  right a := by obtain ⟨b,hb⟩ := R.left a; exact ⟨b,Finset.mem_map.mpr ⟨(a,b),hb,rfl⟩⟩

@[simp] theorem Corr.mem_flip {α β:Type*} (R:Corr α β) (a:α) (b:β) :
    (b,a)∈R.flip.rel ↔ (a,b)∈R.rel := by
  unfold Corr.flip
  constructor
  · intro h; obtain ⟨p,hp,he⟩ := Finset.mem_map.mp h
    have H : p=(a,b) := Prod.swap_injective he
    simpa [H] using hp
  · intro h; exact Finset.mem_map.mpr ⟨(a,b),h,rfl⟩

theorem Corr.flip_flip {α β:Type*} (R:Corr α β) : R.flip.flip=R := by
  apply Corr.ext; ext p; rcases p with ⟨a,b⟩; rw [mem_flip,mem_flip]

theorem Corr.dis_flip {α β:Type*} [Nonempty α] [Nonempty β] (D:PD α) (E:PD β) (R:Corr α β) :
    R.flip.distortion E D=R.distortion D E := by
  apply le_antisymm
  · apply Corr.dis_le_iff.mpr
    intro b a b' a' h h'
    rw [abs_sub_comm]
    exact Corr.dis_le_iff.mp le_rfl _ _ _ _ ((Corr.mem_flip _ _ _).mp h) ((Corr.mem_flip _ _ _).mp h')
  · apply Corr.dis_le_iff.mpr
    intro a b a' b' h h'
    rw [abs_sub_comm]
    exact Corr.dis_le_iff.mp le_rfl _ _ _ _ ((Corr.mem_flip _ _ _).mpr h) ((Corr.mem_flip _ _ _).mpr h')

def Corr.comp {α β γ:Type*} [Fintype α] [Fintype γ] (R:Corr α β) (S:Corr β γ) : Corr α γ := by
  classical
  refine ⟨Finset.univ.filter (fun p:α×γ=>∃ b:β,(p.1,b)∈R.rel∧(b,p.2)∈S.rel),?_,?_⟩
  · intro a
    obtain ⟨b,hb⟩ := R.left a
    obtain ⟨c,hc⟩ := S.left b
    exact ⟨c,Finset.mem_filter.mpr ⟨mem_univ _,b,hb,hc⟩⟩
  · intro c
    obtain ⟨b,hb⟩ := S.right c
    obtain ⟨a,ha⟩ := R.right b
    exact ⟨a,Finset.mem_filter.mpr ⟨mem_univ _,b,ha,hb⟩⟩

theorem Corr.mem_comp {α β γ:Type*} [Fintype α] [Fintype γ] (R:Corr α β) (S:Corr β γ) (a:α) (c:γ) :
    (a,c)∈(R.comp S).rel ↔ ∃ b:β,(a,b)∈R.rel∧(b,c)∈S.rel := by
  classical
  unfold Corr.comp
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]

theorem Corr.dis_comp {α β γ:Type*} [Fintype α] [Fintype γ] [Nonempty α] [Nonempty β]
    (D:PD α) (E:PD β) (F:PD γ) (R:Corr α β) (S:Corr β γ) :
    (R.comp S).distortion D F≤R.distortion D E+S.distortion E F := by
  apply Corr.dis_le_iff.mpr
  intro a c a' c' hp hq
  obtain ⟨b,hb,hc⟩ := (Corr.mem_comp R S a c).mp hp
  obtain ⟨b',hb',hc'⟩ := (Corr.mem_comp R S a' c').mp hq
  calc
    _ = |(D.d a a'-E.d b b')+(E.d b b'-F.d c c')| := by congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add (Corr.dis_le_iff.mp le_rfl _ _ _ _ hb hb') (Corr.dis_le_iff.mp le_rfl _ _ _ _ hc hc'))

def Corr.graph {α β:Type*} [Fintype α] (f:α→β) (hf:Surjective f) : Corr α β where
  rel := univ.map ⟨fun a=>(a,f a),fun a b h=>congrArg Prod.fst h⟩
  left a := ⟨f a,Finset.mem_map.mpr ⟨a,mem_univ _,rfl⟩⟩
  right b := by obtain ⟨a,rfl⟩ := hf b; exact ⟨a,Finset.mem_map.mpr ⟨a,mem_univ _,rfl⟩⟩

@[simp] theorem Corr.mem_graph {α β:Type*} [Fintype α] (f:α→β) (hf:Surjective f) (a:α) (b:β) :
    (a,b)∈(Corr.graph f hf).rel↔f a=b := by
  unfold Corr.graph
  constructor
  · intro h; rcases Finset.mem_map.mp h with ⟨c,hc,he⟩
    have H:c=a:=congrArg Prod.fst he
    subst c; exact congrArg Prod.snd he
  · intro h; exact Finset.mem_map.mpr ⟨a,mem_univ _,Prod.ext rfl h⟩

theorem Corr.dis_graph_le {α β:Type*} [Fintype α] [Nonempty α] (D:PD α) (E:PD β)
    (f:α→β) (hf:Surjective f) (δ:ℝ) (h:∀ a a',|D.d a a'-E.d (f a) (f a')|≤δ) :
    (Corr.graph f hf).distortion D E≤δ := by
  apply Corr.dis_le_iff.mpr
  intro a b a' b' hp hq
  rw [← (Corr.mem_graph _ _ _ _).mp hp,← (Corr.mem_graph _ _ _ _).mp hq]
  exact h _ _

-- A zero-distortion correspondence on separated spaces is the graph of
-- an actual distance-preserving bijection, not merely an injection.
theorem Corr.zero_isometry {α β:Type*} [Nonempty α] {D:PD α} {E:PD β}
    (hD:D.Separating) (hE:E.Separating) (R:Corr α β) (h:R.distortion D E=0) :
    ∃ f:α≃β,∀ a a',E.d (f a) (f a')=D.d a a' := by
  have H := Corr.dis_le_iff.mp (le_of_eq h)
  let f : α→β := fun a=>Classical.choose (R.left a)
  have hf : ∀ a,(a,f a)∈R.rel := fun a=>Classical.choose_spec (R.left a)
  have hu : ∀ a b,(a,b)∈R.rel→f a=b := by
    intro a b hb
    have H' := H a (f a) a b (hf a) hb
    rw [D.self,zero_sub,abs_neg,abs_of_nonneg (E.nonneg _ _)] at H'
    exact hE _ _ (le_antisymm H' (E.nonneg _ _))
  have hs : Surjective f := by intro b; obtain ⟨a,ha⟩ := R.right b; exact ⟨a,hu a b ha⟩
  have he : ∀ a a',E.d (f a) (f a')=D.d a a' := by
    intro a a'; have H' := H a (f a) a' (f a') (hf a) (hf a')
    have H'' := abs_eq_zero.mp (le_antisymm H' (abs_nonneg _)); linarith
  have hi : Injective f := by
    intro a a' h'; apply hD; rw [← he,h',E.self]
  exact ⟨Equiv.ofBijective f ⟨hi,hs⟩,he⟩

end BCZ
