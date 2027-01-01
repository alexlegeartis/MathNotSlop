import Tree
open MeasureTheory Set Finset
open scoped BigOperators
noncomputable section
namespace HJ
def Fibers {Ω A : Type*} [MeasurableSpace Ω] (f : Ω → A) : Prop :=
  ∀ x, MeasurableSet {a | f a=x}
lemma Fibers.const {Ω A : Type*} [MeasurableSpace Ω] (x : A) : Fibers (fun _ : Ω => x) := by
  intro y
  by_cases h : x=y <;> simp [h]
lemma Fibers.map {Ω A B : Type*} [MeasurableSpace Ω] [Countable A] {f : Ω → A}
    (hf : Fibers f) (g : A → B) : Fibers (fun a => g (f a)) := by
  intro x
  have H : {a | g (f a)=x}= ⋃ v : A, {a | f a=v} ∩ {a | g v=x} := by
    ext a; simp only [mem_setOf_eq,mem_iUnion,mem_inter_iff]
    exact ⟨fun h => ⟨f a,rfl,h⟩, fun ⟨v,hv,hg⟩ => hv.symm ▸ hg⟩
  rw [H]
  apply MeasurableSet.iUnion
  intro v
  apply (hf v).inter
  by_cases hv : g v=x <;> simp [hv]
lemma Fibers.bind {Ω A B : Type*} [MeasurableSpace Ω] [Countable A] {f : Ω → A}
    (hf : Fibers f) {g : A → Ω → B} (hg : ∀ x, Fibers (g x)) :
    Fibers (fun a => g (f a) a) := by
  intro x
  have H : {a | g (f a) a=x}= ⋃ v : A, {a | f a=v} ∩ {a | g v a=x} := by
    ext a; simp only [mem_setOf_eq,mem_iUnion,mem_inter_iff]
    exact ⟨fun h => ⟨f a,rfl,h⟩, fun ⟨v,hv,hg⟩ => hv.symm ▸ hg⟩
  rw [H]
  exact MeasurableSet.iUnion fun v => (hf v).inter (hg v x)
lemma Fibers.bind_meas {Ω A B : Type*} [MeasurableSpace Ω] [MeasurableSpace B] [Countable A]
    {f : Ω → A} (hf : Fibers f) {g : A → Ω → B} (hg : ∀ x, Measurable (g x)) :
    Measurable (fun a => g (f a) a) := by
  intro s hs
  have H : (fun a => g (f a) a) ⁻¹' s = ⋃ v : A, {a | f a=v} ∩ (g v ⁻¹' s) := by
    ext a; simp only [Set.mem_preimage,mem_setOf_eq,mem_iUnion,mem_inter_iff]
    exact ⟨fun h => ⟨f a,rfl,h⟩,fun ⟨v,hv,hg⟩ => hv.symm ▸ hg⟩
  rw [H]
  exact MeasurableSet.iUnion fun v => (hf v).inter (hg v hs)
lemma Fibers.comp {Ω Ω' A : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {f : Ω → A} (hf : Fibers f) {g : Ω' → Ω} (hg : Measurable g) :
    Fibers (fun a => f (g a)) := fun x => hg (hf x)

def pick {A : Type*} (F : A → ℝ) (x : A) (xs : List A) : A :=
  match xs with
  | [] => x
  | y::ys => if F x<F y then pick F y ys else pick F x ys

lemma pick_best {A : Type*} (F : A → ℝ) (x : A) (xs : List A) :
    pick F x xs∈x::xs ∧ ∀ z∈x::xs, F z≤F (pick F x xs) := by
  induction xs generalizing x with
  | nil => simp [pick]
  | cons y ys ih =>
    rw [pick]
    by_cases h : F x<F y
    · rw [if_pos h]
      have H := ih y
      refine ⟨List.mem_cons_of_mem _ H.1,fun z hz => ?_⟩
      rcases List.mem_cons.mp hz with rfl|hz
      · exact h.le.trans (H.2 y (List.mem_cons_self ..))
      · exact H.2 z hz
    · rw [if_neg h]
      have H := ih x
      refine ⟨?_,fun z hz => ?_⟩
      · rcases List.mem_cons.mp H.1 with h'|h'
        · exact List.mem_cons.mpr (Or.inl h')
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h')
      · rcases List.mem_cons.mp hz with rfl|hz
        · exact H.2 z (List.mem_cons_self ..)
        · rcases List.mem_cons.mp hz with rfl|hz
          · exact (le_of_not_gt h).trans (H.2 x (List.mem_cons_self ..))
          · exact H.2 z (List.mem_cons_of_mem _ hz)
lemma pick_congr {A : Type*} {F G : A → ℝ} (x : A) (xs : List A)
    (H : ∀ z∈x::xs, F z=G z) : pick F x xs=pick G x xs := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih =>
    rw [pick,pick,H x (by simp),H y (by simp)]
    by_cases h : G x<G y
    · rw [if_pos h,if_pos h]; exact ih y (fun z hz => H z (List.mem_cons_of_mem _ hz))
    · rw [if_neg h,if_neg h]; apply ih x; intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · exact H z (by simp)
      · exact H z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz))
lemma pick_fibers {Ω A : Type*} [MeasurableSpace Ω] {F : Ω → A → ℝ}
    (HF : ∀ x, Measurable (fun a => F a x)) (x : A) (xs : List A) :
    Fibers (fun a => pick (F a) x xs) := by
  induction xs generalizing x with
  | nil => exact Fibers.const x
  | cons y ys ih =>
    intro z
    let s := {a | F a x<F a y}
    have hs : MeasurableSet s := measurableSet_lt (HF x) (HF y)
    have H : {a | pick (F a) x (y::ys)=z} =
      (s ∩ {a | pick (F a) y ys=z}) ∪ (sᶜ ∩ {a | pick (F a) x ys=z}) := by
      ext a; by_cases h : F a x<F a y <;> simp [s,pick,h]
    rw [H]
    exact (hs.inter (ih y z)).union (hs.compl.inter (ih x z))

def words (m r : ℕ) : Finset (Word m) := (univ : Finset (Fin r → Fin m)).image List.ofFn
@[simp] lemma mem_words {m r} {w : Word m} : w∈words m r ↔ w.length=r := by
  constructor
  · intro H
    obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp H
    simp
  · intro H
    subst r
    exact Finset.mem_image.mpr ⟨w.get,Finset.mem_univ _,List.ofFn_get _⟩

def defaultWord {m} (hm : 0<m) (r : ℕ) : Word m := List.replicate r ⟨0,hm⟩
@[simp] lemma defaultWord_len {m} (hm : 0<m) (r : ℕ) : (defaultWord hm r).length=r := by simp [defaultWord]

def latest {m} (hm : 0<m) (r : ℕ) (a : Sample m) : Word m :=
  pick (birth a) (defaultWord hm r) (words m r).toList
lemma latest_len {m} (hm : 0<m) (r : ℕ) (a : Sample m) : (latest hm r a).length=r := by
  have H := (pick_best (birth a) (defaultWord hm r) (words m r).toList).1
  unfold latest
  rcases List.mem_cons.mp H with h|h
  · rw [h,defaultWord_len]
  · exact mem_words.mp (Finset.mem_toList.mp h)
lemma latest_ge {m} (hm : 0<m) (r : ℕ) (a : Sample m) {w : Word m} (hw : w.length=r) :
    birth a w≤birth a (latest hm r a) :=
  (pick_best (birth a) (defaultWord hm r) (words m r).toList).2 w
    (List.mem_cons_of_mem _ (Finset.mem_toList.mpr (mem_words.mpr hw)))
lemma latest_congr {m} (hm : 0<m) {r} {a b : Sample m} (H : Agree r a b) :
    latest hm r a=latest hm r b := by
  unfold latest
  apply pick_congr
  intro z hz
  apply birth_congr H
  rcases List.mem_cons.mp hz with rfl|h
  · simp
  · exact (mem_words.mp (Finset.mem_toList.mp h)).le
lemma latest_fibers {m} (hm : 0<m) (r : ℕ) :
    Fibers (latest hm r) := pick_fibers birth_meas _ _

def M {m} (hm : 0<m) (r : ℕ) (a : Sample m) : ℝ := birth a (latest hm r a)
lemma M_nonneg {m} (hm : 0<m) (r : ℕ) (a : Sample m) : 0≤M hm r a := birth_nonneg ..
lemma M_meas {m} (hm : 0<m) (r : ℕ) : Measurable (M hm r) :=
  (latest_fibers hm r).bind_meas (g:=fun w a => birth a w) birth_meas
lemma M_congr {m} (hm : 0<m) {r} {a b : Sample m} (H : Agree r a b) :
    M hm r a=M hm r b := by
  unfold M
  rw [latest_congr hm H]
  exact birth_congr H (latest_len hm r b).le
lemma M_ge {m} (hm : 0<m) (r : ℕ) (a : Sample m) {w : Word m} (hw : w.length=r) :
    birth a w≤M hm r a := latest_ge hm r a hw
lemma mark_le_M {m} (hm : 0<m) {r : ℕ} (hr : 0<r) (a : Sample m) :
    mark a≤M hm r a := by
  unfold M
  have H := latest_len hm r a
  generalize he : latest hm r a = w at H ⊢
  cases w with
  | nil => simp at H; omega
  | cons i v =>
    rw [birth_cons]
    linarith [mark_le_delay a i,birth_nonneg (shift a [i]) v]

def selected {m} (hm : 0<m) (r : ℕ) (a : Sample m) : ℕ → Word m
| 0 => []
| j+1 => let w:=selected hm r a j; w++latest hm r (shift a w)
@[simp] lemma selected_zero {m} (hm : 0<m) (r : ℕ) (a : Sample m) : selected hm r a 0=[] := rfl
lemma selected_succ {m} (hm : 0<m) (r : ℕ) (a : Sample m) (j : ℕ) :
    selected hm r a (j+1)=selected hm r a j++latest hm r (shift a (selected hm r a j)) := rfl
lemma selected_len {m} (hm : 0<m) (r : ℕ) (a : Sample m) (j : ℕ) :
    (selected hm r a j).length=j*r := by
  induction j with
  | zero => simp
  | succ j ih => rw [selected_succ,List.length_append,latest_len,ih,Nat.succ_mul]
lemma selected_congr {m} (hm : 0<m) {r j : ℕ} {a b : Sample m} (H : Agree (j*r) a b) :
    selected hm r a j=selected hm r b j := by
  induction j generalizing a b with
  | zero => simp
  | succ j ih =>
    have H0 : Agree (j*r) a b := H.mono (Nat.mul_le_mul_right _ (by omega))
    have h := ih H0
    rw [selected_succ,selected_succ,h]
    congr 1
    apply latest_congr hm
    apply H.shift
    rw [selected_len,Nat.succ_mul]
lemma selected_fibers {m} (hm : 0<m) (r j : ℕ) :
    Fibers (fun a => selected hm r a j) := by
  induction j with
  | zero => exact Fibers.const []
  | succ j ih =>
    apply ih.bind (g:=fun w a => w++latest hm r (shift a w))
    intro w
    exact ((latest_fibers hm r).comp (shift_meas w)).map (fun v => w++v)
lemma selected_shift_meas {m} (hm : 0<m) (r j : ℕ) :
    Measurable (fun a => shift a (selected hm r a j)) :=
  (selected_fibers hm r j).bind_meas (g:=fun w a => shift a w) shift_meas

def block {m} (hm : 0<m) (r j : ℕ) (a : Sample m) : ℝ×ℝ :=
  (M hm r (shift a (selected hm r a j)),mark (shift a (selected hm r a j)))
def time {m} (hm : 0<m) (r j : ℕ) (a : Sample m) : ℝ := birth a (selected hm r a j)
@[simp] lemma time_zero {m} (hm : 0<m) (r : ℕ) (a : Sample m) : time hm r 0 a=0 := by simp [time]
lemma time_succ {m} (hm : 0<m) (r j : ℕ) (a : Sample m) :
    time hm r (j+1) a=time hm r j a+(block hm r j a).1 := by rw [time,selected_succ,birth_append]; rfl
lemma time_meas {m} (hm : 0<m) (r j : ℕ) : Measurable (time hm r j) :=
  (selected_fibers hm r j).bind_meas (g:=fun w a => birth a w) birth_meas
lemma pair_meas {m} (hm : 0<m) (r : ℕ) : Measurable (fun a => (M hm r a,mark a)) :=
  (M_meas hm r).prodMk mark_meas
lemma block_meas {m} (hm : 0<m) (r j : ℕ) : Measurable (block hm r j) :=
  (pair_meas hm r).comp (selected_shift_meas hm r j)
lemma block_congr {m} (hm : 0<m) {r j : ℕ} (hr : 0<r) {a b : Sample m}
    (H : Agree ((j+1)*r) a b) : block hm r j a=block hm r j b := by
  have H0 : Agree (j*r) a b := H.mono (Nat.mul_le_mul_right _ (by omega))
  have h := selected_congr hm H0
  have Hs : Agree r (shift a (selected hm r b j)) (shift b (selected hm r b j)) := by
    apply H.shift
    rw [selected_len,Nat.succ_mul]
  unfold block
  rw [h,M_congr hm Hs, mark_congr Hs hr]
lemma block_order {m} (hm : 0<m) {r j : ℕ} (hr : 0<r) (a : Sample m) :
    0<(block hm r j a).2 ∧ (block hm r j a).2≤(block hm r j a).1 :=
  ⟨mark_pos _,mark_le_M hm hr _⟩
lemma time_mono {m} (hm : 0<m) {r : ℕ} (hr : 0<r) (a : Sample m) :
    Monotone (fun j => time hm r j a) := by
  apply monotone_nat_of_le_succ
  intro j
  rw [time_succ]
  linarith [(block_order hm (j:=j) hr a).1,(block_order hm (j:=j) hr a).2]
lemma time_sum {m} (hm : 0<m) (r j : ℕ) (a : Sample m) :
    time hm r j a=∑ i∈range j,(block hm r i a).1 := by
  induction j with
  | zero => simp
  | succ n ih => rw [time_succ,Finset.sum_range_succ,ih]
end HJ
