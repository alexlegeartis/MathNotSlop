import Words
open Set Function Cardinal
open scoped BigOperators
namespace BinaryTwoBlock

def residual (P : Law) (v : Word) : Word→ℝ := fun u=>P.p (u++v)
def space (P : Law) : Submodule ℝ (Word→ℝ) := Submodule.span ℝ (range (residual P))

abbrev V (P : Law) := ↥(space P)

noncomputable def gen (P : Law) (v : Word) : V P :=
  ⟨residual P v,Submodule.subset_span (mem_range_self v)⟩
noncomputable def initial (P : Law) : V P := gen P []

def shift (b : Bool) : (Word→ℝ)→ₗ[ℝ](Word→ℝ) where
  toFun f u := f (u++[b])
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem shift_residual (P : Law) (b : Bool) (v : Word) :
    shift b (residual P v)=residual P (b::v) := by
  funext u
  simp [shift,residual,List.append_assoc]

theorem shift_mem (P : Law) (b : Bool) (f : Word→ℝ) (hf : f∈space P) :
    shift b f∈space P := by
  unfold space at hf ⊢
  induction hf using Submodule.span_induction with
  | mem f hf=>obtain ⟨v,rfl⟩ := hf; rw [shift_residual]; exact Submodule.subset_span (mem_range_self _)
  | zero=>simp
  | add x y hx hy hx' hy'=>rw [map_add]; exact Submodule.add_mem _ hx' hy'
  | smul a x hx hx'=>rw [map_smul]; exact Submodule.smul_mem _ _ hx'

def letter (P : Law) (b : Bool) : V P→ₗ[ℝ] V P := (shift b).restrict (shift_mem P b)
def eval (P : Law) (u : Word) : V P→ₗ[ℝ] ℝ where
  toFun f := f.val u
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def phi (P : Law) := eval P []

@[simp] theorem eval_gen (P : Law) (u v : Word) : eval P u (gen P v)=P.p (u++v) := rfl

@[simp] theorem letter_gen (P : Law) (b : Bool) (v : Word) :
    letter P b (gen P v)=gen P (b::v) := by
  apply Subtype.ext
  exact shift_residual P b v

@[simp] theorem eval_letter (P : Law) (b : Bool) (u : Word) (f : V P) :
    eval P u (letter P b f)=eval P (u++[b]) f := rfl

theorem eval_initial (P : Law) (u : Word) : eval P u (initial P)=P.p u := by simp [initial]
theorem phi_initial (P : Law) : phi P (initial P)=1 := by rw [phi,eval_initial,P.empty]

theorem residual_gap (P : Law) (f : V P) (u v : Word) :
    eval P (u++[false]++v) f+eval P (u++[true]++v) f=P.p u*eval P v f := by
  rcases f with ⟨f,hf⟩
  change f (u++[false]++v)+f (u++[true]++v)=P.p u*f v
  unfold space at hf
  induction hf using Submodule.span_induction with
  | mem f hf=>
    obtain ⟨w,rfl⟩ := hf
    simpa [residual,List.append_assoc] using P.gap u (v++w)
  | zero=>simp
  | add f g hf hg h1 h2=>
    simp only [Pi.add_apply]
    linarith
  | smul a f hf h=>
    simp only [Pi.smul_apply,smul_eq_mul]
    linear_combination a*h

theorem letter_sum (P : Law) (f : V P) :
    letter P false f+letter P true f=(phi P f) • initial P := by
  apply Subtype.ext
  funext u
  change eval P (u++[false]) f+eval P (u++[true]) f=phi P f*eval P u (initial P)
  rw [eval_initial,phi,mul_comm]
  simpa using residual_gap P f u []

def product {E : Type*} [AddCommGroup E] [Module ℝ E]
    (A : Bool→E→ₗ[ℝ] E) : Word→E→ₗ[ℝ] E
| []=>LinearMap.id
| b::w=>(A b).comp (product A w)

@[simp] theorem product_nil {E : Type*} [AddCommGroup E] [Module ℝ E] (A : Bool→E→ₗ[ℝ] E) :
    product A []=LinearMap.id := rfl
@[simp] theorem product_cons {E : Type*} [AddCommGroup E] [Module ℝ E] (A : Bool→E→ₗ[ℝ] E)
    (b : Bool) (w : Word) : product A (b::w)=(A b).comp (product A w) := rfl
theorem product_append {E : Type*} [AddCommGroup E] [Module ℝ E] (A : Bool→E→ₗ[ℝ] E)
    (u v : Word) : product A (u++v)=(product A u).comp (product A v) := by
  induction u with
  | nil=>simp
  | cons b u ih=>simp [ih,LinearMap.comp_assoc]

def op (P : Law) := product (letter P)

theorem eval_op (P : Law) (u w : Word) (f : V P) :
    eval P u (op P w f)=eval P (u++w) f := by
  induction w generalizing u with
  | nil=>simp [op,rank_bot]
  | cons b w ih=>
    change eval P u (letter P b (op P w f))=_
    rw [eval_letter,ih]
    simp [List.append_assoc]

theorem op_initial (P : Law) (w : Word) : op P w (initial P)=gen P w := by
  apply Subtype.ext
  funext u
  change eval P u (op P w (initial P))=eval P u (gen P w)
  rw [eval_op,eval_initial,eval_gen]

theorem phi_op_initial (P : Law) (w : Word) :
    phi P (op P w (initial P))=P.p w := by rw [phi,op_initial,eval_gen]; rfl

theorem spans_generators (P : Law) (p : Submodule ℝ (V P))
    (h : ∀ w,gen P w∈p) : p=⊤ := by
  apply top_unique
  intro f _
  rcases f with ⟨f,hf⟩
  refine Submodule.span_induction (p:=fun f hf=>(⟨f,hf⟩ : V P)∈p) ?_ ?_ ?_ ?_ hf
  · intro f hf; obtain ⟨w,rfl⟩ := hf; exact h w
  · exact p.zero_mem
  · intro x y hx hy hx' hy'; exact p.add_mem hx' hy'
  · intro a x hx hx'; exact p.smul_mem a hx' 

theorem op_zero_of_forbidden (P : Law) {w : Word} (hw : P.p w=0) :
    op P w=0 := by
  have hh (v : Word) : op P w (gen P v)=0 := by
    apply Subtype.ext
    funext u
    change eval P u (op P w (gen P v))=0
    rw [eval_op,eval_gen]
    exact p_zero_extension P hw u v
  have hker : (op P w).ker=⊤ := spans_generators P _ hh
  exact LinearMap.ker_eq_top.mp hker

theorem letter_kernel_fiber (P : Law) (b : Bool) (f : V P)
    (hf : letter P b f=0) (hφ : phi P f=0) : f=0 := by
  have h := letter_sum P f
  rw [hφ,zero_smul] at h
  have h0 : letter P false f=0 := by cases b <;> simp [hf] at h ⊢ <;> assumption
  have h1 : letter P true f=0 := by cases b <;> simp [hf] at h ⊢ <;> assumption
  apply Subtype.ext
  funext w
  induction w using List.reverseRecOn with
  | nil=>exact hφ
  | append_singleton w b ih=>
    change eval P (w++[b]) f=0
    rw [←eval_letter]
    cases b <;> simp [h0,h1]

def kernelEval (P : Law) (b : Bool) : (letter P b).ker→ₗ[ℝ] ℝ := (phi P).comp (letter P b).ker.subtype

theorem kernelEval_injective (P : Law) (b : Bool) : Injective (kernelEval P b) := by
  intro f g h
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply letter_kernel_fiber P b
  · rw [map_sub]
    change letter P b f.val-letter P b g.val=0
    rw [show letter P b f.val=0 from f.property,show letter P b g.val=0 from g.property,sub_self]
  · change phi P (f.val-g.val)=0
    rw [map_sub]
    exact sub_eq_zero.mpr h

theorem letter_rank_ker_le (P : Law) (b : Bool) :
    Module.rank ℝ (letter P b).ker≤1 := by
  have h := (kernelEval P b).rank_le_of_injective (kernelEval_injective P b)
  simpa using h

theorem ker_rank_comp_le {E : Type} [AddCommGroup E] [Module ℝ E]
    (A B : E→ₗ[ℝ] E) :
    Module.rank ℝ (A.comp B).ker≤Module.rank ℝ A.ker+Module.rank ℝ B.ker := by
  rw [LinearMap.ker_comp]
  simpa using (LinearMap.lift_rank_comap_le (f:=B) A.ker)

theorem op_rank_ker_le_length (P : Law) (w : Word) :
    Module.rank ℝ (op P w).ker≤(w.length:Cardinal) := by
  induction w with
  | nil=>simp [op]; exact rank_bot ℝ (V P)
  | cons b w ih=>
    change Module.rank ℝ ((letter P b).comp (op P w)).ker≤_
    calc
      _ ≤ Module.rank ℝ (letter P b).ker+Module.rank ℝ (op P w).ker := ker_rank_comp_le _ _
      _ ≤ 1+(w.length:Cardinal) := add_le_add (letter_rank_ker_le P b) ih
      _ = _ := by simp [add_comm]

theorem finite_of_forbidden (P : Law) {w : Word} (hw : P.p w=0) :
    Module.Finite ℝ (V P) := by
  have h := op_rank_ker_le_length P w
  rw [op_zero_of_forbidden P hw,LinearMap.ker_zero] at h
  have h' : Module.rank ℝ (V P)≤(w.length:Cardinal) := by simpa using h
  exact Module.rank_lt_aleph0_iff.mp (h'.trans_lt Cardinal.natCast_lt_aleph0)

theorem letter_range_closed_if_initial (P : Law) (h : initial P∈(letter P true).range) (w : Word) :
    gen P w∈(letter P true).range := by
  induction w with
  | nil=>exact h
  | cons b w ih=>
    rw [←letter_gen]
    cases b
    · have he := letter_sum P (gen P w)
      have he' : letter P false (gen P w)=phi P (gen P w) • initial P-letter P true (gen P w) :=
        eq_sub_of_add_eq he
      rw [he']
      exact Submodule.sub_mem _ (Submodule.smul_mem _ _ h) (LinearMap.mem_range_self _ _)
    · exact LinearMap.mem_range_self _ _

theorem initial_not_in_range_of_shortest_one (P : Law) {v : Word}
    (hw : ShortestMissing (occurs P) (true::v)) :
    initial P∉(letter P true).range := by
  letI : Module.Finite ℝ (V P) := finite_of_forbidden P (shortest_zero P hw)
  intro h
  have htop : (letter P true).range=⊤ := spans_generators P _ (letter_range_closed_if_initial P h)
  have hsurj := LinearMap.range_eq_top.mp htop
  have hinj := (LinearMap.injective_iff_surjective (f:=letter P true)).mpr hsurj
  have hzero : letter P true (gen P v)=0 := by
    rw [letter_gen]
    rw [←op_initial P (true::v),op_zero_of_forbidden P (shortest_zero P hw),LinearMap.zero_apply]
  have hgen : gen P v=0 := hinj (by simpa using hzero)
  have hp := hw.2 v (by simp)
  have he : P.p v=0 := by
    change P.p ([]++v)=0
    rw [←eval_gen P [] v,hgen,map_zero]
  change 0<P.p v at hp
  linarith

theorem zero_letter_injective (P : Law) {v : Word}
    (hw : ShortestMissing (occurs P) (true::v)) :
    Injective (letter P false) := by
  apply LinearMap.ker_eq_bot.mp
  apply le_antisymm _ bot_le
  intro f hf
  have hf' : letter P false f=0 := hf
  have h := letter_sum P f
  rw [hf',zero_add] at h
  have hφ : phi P f=0 := by
    by_contra hn
    have hh : initial P=(phi P f)⁻¹ • letter P true f := by
      rw [h,smul_smul,inv_mul_cancel₀ hn,one_smul]
    exact (initial_not_in_range_of_shortest_one P hw) (hh.symm ▸ Submodule.smul_mem _ _ (LinearMap.mem_range_self _ _))
  change f=0
  exact letter_kernel_fiber P false f hf' hφ

theorem op_rank_ker_le_ones (P : Law) (w : Word) (h0 : Injective (letter P false)) :
    Module.rank ℝ (op P w).ker≤(w.count true:Cardinal) := by
  induction w with
  | nil=>simp [op]; exact rank_bot ℝ (V P)
  | cons b w ih=>
    change Module.rank ℝ ((letter P b).comp (op P w)).ker≤_
    apply (ker_rank_comp_le _ _).trans
    cases b
    · rw [LinearMap.ker_eq_bot.mpr h0]
      simpa using ih
    · exact (add_le_add (letter_rank_ker_le P true) ih).trans (by simp [add_comm])

theorem shortest_one_dimension_bound (P : Law) {v : Word}
    (hw : ShortestMissing (occurs P) (true::v)) :
    Module.finrank ℝ (V P)≤(true::v).count true := by
  have h := op_rank_ker_le_ones P (true::v) (zero_letter_injective P hw)
  rw [op_zero_of_forbidden P (shortest_zero P hw),LinearMap.ker_zero] at h
  apply Module.finrank_le_of_rank_le
  simpa using h

#print axioms shortest_one_dimension_bound
end BinaryTwoBlock
