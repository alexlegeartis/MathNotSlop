import ABT.Uniform

/-! Disjoint two-step cells. All endpoints of fractional intervals are taken half-open. -/
noncomputable section
open MeasureTheory Set Filter Finset
open scoped Topology
namespace ABT

open scoped Classical

def Good (m : ℕ) (e : ℝ) := 10000 ≤ m ∧ e ∈ Set.Icc 0.99 1.01
def mark (m : ℕ) (e : ℝ) : ℝ := if Good m e then 1 else 0
def k₀ (m : ℕ) (p : Box) := step m p.1
def last (m : ℕ) (p : Box) := step (k₀ m p) p.2
def finish (m : ℕ) (e : ℝ) (p : Box) := err (k₀ m p) (err m e p.1) p.2

@[fun_prop] lemma meas_k₀ {α : Type*} [MeasurableSpace α] {m : α → ℕ} {p : α → Box}
    (hm : Measurable m) (hp : Measurable p) : Measurable (fun x ↦ k₀ (m x) (p x)) := by
  unfold k₀; fun_prop
@[fun_prop] lemma meas_last {α : Type*} [MeasurableSpace α] {m : α → ℕ} {p : α → Box}
    (hm : Measurable m) (hp : Measurable p) : Measurable (fun x ↦ last (m x) (p x)) := by
  unfold last; fun_prop
@[fun_prop] lemma meas_finish {α : Type*} [MeasurableSpace α]
    {m : α → ℕ} {e : α → ℝ} {p : α → Box}
    (hm : Measurable m) (he : Measurable e) (hp : Measurable p) :
    Measurable (fun x ↦ finish (m x) (e x) (p x)) := by
  unfold finish; fun_prop

lemma meas_good {α : Type*} [MeasurableSpace α] {m : α → ℕ} {e : α → ℝ}
    (hm : Measurable m) (he : Measurable e) : MeasurableSet {x | Good (m x) (e x)} :=
  (hm (measurableSet_Ici (a := 10000))).inter (he measurableSet_Icc)

@[fun_prop] lemma meas_mark {α : Type*} [MeasurableSpace α] {m : α → ℕ} {e : α → ℝ}
    (hm : Measurable m) (he : Measurable e) : Measurable (fun x ↦ mark (m x) (e x)) :=
  Measurable.ite (meas_good hm he) measurable_const measurable_const

lemma mark_range (m : ℕ) (e : ℝ) : 0 ≤ mark m e ∧ mark m e ≤ 1 := by
  unfold mark; split <;> norm_num

lemma last_le (m : ℕ) (p : Box) : last m p ≤ k₀ m p := step_le _ _
lemma last_lt {m : ℕ} (hm : 0 < m) (p : Box) : last m p < m :=
  lt_of_le_of_lt (last_le _ _) (step_lt hm _)
lemma finish_nn (m : ℕ) {e : ℝ} (he : 0 ≤ e) (p : Box) : 0 ≤ finish m e p :=
  elo (elo he _) _
lemma finish_le (m : ℕ) {e : ℝ} (he : 0 ≤ e) (p : Box) : finish m e p ≤ e + 2 := by
  unfold finish
  linarith [ehi (k₀ m p) (elo (m := m) he p.1) p.2, ehi m he p.1]

abbrev Ix := Σ _ : ℕ, ℕ
def K (m : ℕ) := Finset.Icc ((49*m + 199)/200) (m/4)
def L (k : ℕ) := Finset.Icc ((49*k + 99)/100) (k/2)
def cells (m : ℕ) : Finset Ix := (K m).sigma (fun j ↦ L (2*j))

lemma card_K {m : ℕ} (hm : 10000 ≤ m) : 0.004 * (m : ℝ) ≤ (K m).card := by
  have h : m ≤ 250 * (K m).card := by rw [K, Nat.card_Icc]; omega
  have h' : (m:ℝ) ≤ 250 * ((K m).card : ℝ) := by exact_mod_cast h
  linarith
lemma card_L {k : ℕ} (hk : 4900 ≤ k) : 0.008 * (k : ℝ) ≤ (L k).card := by
  have h : k ≤ 125 * (L k).card := by rw [L, Nat.card_Icc]; omega
  have h' : (k:ℝ) ≤ 125 * ((L k).card : ℝ) := by exact_mod_cast h
  linarith

lemma indexK {m j : ℕ} (hm : 10000 ≤ m) (hj : j ∈ K m) :
    4900 ≤ 2*j ∧ 2*j+1 < m ∧ 49*m ≤ 100*(2*j) ∧ 2*(2*j) ≤ m := by
  rw [K, Finset.mem_Icc] at hj
  omega
lemma indexL {k l : ℕ} (hk : 4900 ≤ k) (hl : l ∈ L k) :
    l < k ∧ 49*k ≤ 100*l ∧ 2*l ≤ k := by
  rw [L, Finset.mem_Icc] at hl
  omega

def edge (k : ℕ) : ℝ := 0.01*k/(k+1)
def A (m : ℕ) (i : Ix) : Set Box :=
  band m (2*i.1) 0.98 0.99 ×ˢ band (2*i.1) i.2 0 (edge (2*i.1))
def B (m : ℕ) (i : Ix) : Set Box :=
  band m (2*i.1+1) 0 0.01 ×ˢ band (2*i.1+1) i.2 0.98 0.99
def weight (m j : ℕ) : ℝ := 0.0001 / (m * ((2*j:ℕ) + (1:ℝ)))

lemma edge_bounds (k : ℕ) : 0 ≤ edge k ∧ edge k ≤ 0.01 := by
  unfold edge
  constructor
  · positivity
  · rw [div_le_iff₀ (by positivity)]; linarith

lemma meas_A (m : ℕ) (i : Ix) : MeasurableSet (A m i) := (meas_band ..).prod (meas_band ..)
lemma meas_B (m : ℕ) (i : Ix) : MeasurableSet (B m i) := (meas_band ..).prod (meas_band ..)

lemma weights {m : ℕ} (hm : 10000 ≤ m) {i : Ix} (hi : i ∈ cells m) :
    volume.real (A m i) = weight m i.1 ∧ volume.real (B m i) = weight m i.1 := by
  obtain ⟨hj,hl⟩ := mem_sigma.mp hi
  obtain ⟨hk,hkm,-⟩ := indexK hm hj
  have hlk := (indexL hk hl).1
  have kp : (0:ℝ) < (↑(2*i.1:ℕ) : ℝ) := by exact_mod_cast (show 0 < 2*i.1 by omega)
  have mp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  constructor
  · unfold A weight
    rw [show (volume : Measure Box) = volume.prod volume from rfl, measureReal_prod_prod,
      mass_band (show 2*i.1 < m by omega) (by norm_num) (by norm_num) (by norm_num),
      mass_band hlk le_rfl (edge_bounds _).1 ((edge_bounds _).2.trans (by norm_num))]
    unfold edge
    field_simp
    ring
  · unfold B weight
    rw [show (volume : Measure Box) = volume.prod volume from rfl, measureReal_prod_prod,
      mass_band hkm le_rfl (by norm_num) (by norm_num),
      mass_band (show i.2 < 2*i.1+1 by omega) (by norm_num) (by norm_num) (by norm_num),
      Nat.cast_succ]
    field_simp
    ring

lemma labelA {m : ℕ} {i : Ix} {p : Box} (h : p ∈ A m i) :
    k₀ m p = 2*i.1 ∧ last m p = i.2 := by
  have a : k₀ m p = 2*i.1 := h.1.1
  exact ⟨a, by rw [last, a]; exact h.2.1⟩
lemma labelB {m : ℕ} {i : Ix} {p : Box} (h : p ∈ B m i) :
    k₀ m p = 2*i.1+1 ∧ last m p = i.2 := by
  have a : k₀ m p = 2*i.1+1 := h.1.1
  exact ⟨a, by rw [last, a]; exact h.2.1⟩

def hit (S : ℕ → Ix → Set Box) (m : ℕ) : Set Box := ⋃ i ∈ cells m, S m i

lemma hit_iff {S : ℕ → Ix → Set Box} {m : ℕ} {p : Box} :
    p ∈ hit S m ↔ ∃ i ∈ cells m, p ∈ S m i := by simp [hit]

lemma meas_hit {S : ℕ → Ix → Set Box} (hs : ∀ m i, MeasurableSet (S m i))
    {α : Type*} [MeasurableSpace α] {m : α → ℕ} {p : α → Box}
    (hm : Measurable m) (hp : Measurable p) : MeasurableSet {x | p x ∈ hit S (m x)} := by
  have eq : {x | p x ∈ hit S (m x)} =
      ⋃ n : ℕ, {x | m x = n} ∩ p ⁻¹' hit S n := by ext x; simp
  rw [eq]
  exact MeasurableSet.iUnion fun n ↦ (hm (measurableSet_singleton n)).inter
    (hp (Finset.measurableSet_biUnion _ fun i _ ↦ hs n i))

lemma excl {m : ℕ} {p : Box} (a : p ∈ hit A m) (b : p ∈ hit B m) : False := by
  obtain ⟨i, -, ha⟩ := hit_iff.mp a
  obtain ⟨j, -, hb⟩ := hit_iff.mp b
  have := (labelA ha).1
  have := (labelB hb).1
  omega

def mid (b : Bool) (m : ℕ) (e : ℝ) (p : Box) : ℕ :=
  if b = true ∧ Good m e then
    if p ∈ hit A m then k₀ m p + 1 else
    if p ∈ hit B m then k₀ m p - 1 else k₀ m p
  else k₀ m p

@[fun_prop] lemma meas_mid (b : Bool) {α : Type*} [MeasurableSpace α]
    {m : α → ℕ} {e : α → ℝ} {p : α → Box}
    (hm : Measurable m) (he : Measurable e) (hp : Measurable p) :
    Measurable (fun x ↦ mid b (m x) (e x) (p x)) := by
  unfold mid
  apply Measurable.ite ((MeasurableSet.const _).inter (meas_good hm he))
  · apply Measurable.ite (meas_hit meas_A hm hp)
    · fun_prop
    · apply Measurable.ite (meas_hit meas_B hm hp) <;> fun_prop
  · fun_prop

@[simp] lemma mid_false (m : ℕ) (e : ℝ) (p : Box) : mid false m e p = k₀ m p := by simp [mid]

lemma mid_bounds (b : Bool) (m : ℕ) (e : ℝ) (p : Box) :
    last m p ≤ mid b m e p ∧ mid b m e p ≤ m := by
  have h := last_le m p
  have h' : k₀ m p ≤ m := step_le _ _
  unfold mid
  split
  · rename_i hg
    have h0 := hg.2.1
    split
    · have : k₀ m p < m := step_lt (by omega) _
      omega
    · split
      · rename_i hb
        obtain ⟨i,hi,hb⟩ := hit_iff.mp hb
        obtain ⟨h1,h2⟩ := labelB hb
        have := (indexL (indexK h0 (mem_sigma.mp hi).1).1 (mem_sigma.mp hi).2).1
        omega
      · exact ⟨h,h'⟩
  · exact ⟨h,h'⟩

end ABT
