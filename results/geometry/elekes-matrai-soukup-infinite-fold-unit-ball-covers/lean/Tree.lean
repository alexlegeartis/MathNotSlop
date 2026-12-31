import Cantor
import Coordinates
import Mathlib.Logic.Encodable.Basic
import Mathlib.Data.Set.Finite.Lattice

namespace EMS
open Set Filter Topology

noncomputable def t (n : ℕ) : ℝ := (1/100)*(1/((n:ℝ)+1))
lemma t_pos (n : ℕ) : 0<t n := by unfold t; positivity
lemma t_bound (n : ℕ) : |t n|≤1/8 := by
  rw [abs_of_pos (t_pos n)]
  unfold t
  have hn : (0:ℝ)≤n := by positivity
  have h : (1:ℝ)/((n:ℝ)+1)≤1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  linarith
lemma t_injective : Function.Injective t := by
  intro m n h
  unfold t at h
  have h' : (1:ℝ)/((m:ℝ)+1)=1/((n:ℝ)+1) := mul_left_cancel₀ (by norm_num) h
  simp only [one_div] at h'
  have he := inv_injective h'
  have he' : (m:ℝ)=(n:ℝ) := by linarith
  exact_mod_cast he'
lemma t_tendsto : Tendsto t atTop (𝓝 0) := by
  change Tendsto (fun n : ℕ=>(1/100:ℝ)*(1/((n:ℝ)+1))) atTop (𝓝 0)
  simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul (1/100:ℝ)

noncomputable def nodeT (s : Node) : ℝ := t (Encodable.encode s.val)
lemma nodeT_injective : Function.Injective nodeT := fun s u h=>Subtype.ext (Encodable.encode_injective (t_injective h))
lemma nodeT_bound (s : Node) : |nodeT s|≤1/8 := t_bound _
noncomputable def lowerCompact : Set ℝ := insert 0 (range t)
lemma lowerCompact_compact : IsCompact lowerCompact := t_tendsto.isCompact_insert_range
lemma lowerCompact_countable : lowerCompact.Countable := (countable_range t).insert 0
lemma nodeT_mem (s : Node) : nodeT s∈lowerCompact := mem_insert_of_mem _ (mem_range_self _)

noncomputable def mid (w : Word) : ℝ := lo w+len w/2
noncomputable def radius (w : Word) : ℝ := len w/2
lemma radius_pos (w : Word) : 0<radius w := by unfold radius; have := len_pos w; linarith
lemma mid_mem (w : Word) : mid w∈box w := by
  change lo w≤lo w+len w/2 ∧ lo w+len w/2≤lo w+len w
  have := len_pos w
  constructor <;> linarith
lemma mid_bound (w : Word) : |mid w|≤1/8 := by
  have h := box_root w (mid_mem w)
  change -1/16≤mid w ∧ mid w≤ -1/16+1/8 at h
  exact abs_le.mpr ⟨by linarith [h.1],by linarith [h.2]⟩
lemma radius_bound (w : Word) : |radius w|≤1/8 := by
  rw [abs_of_pos (radius_pos w),radius,len_formula]
  have hp : (1/3:ℝ)^w.length≤1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith
lemma box_iff_abs (w : Word) (x : ℝ) : x∈box w ↔ |x-mid w|≤radius w := by
  rw [abs_le]
  change (lo w≤x ∧ x≤lo w+len w) ↔ (-(len w/2)≤x-(lo w+len w/2) ∧ x-(lo w+len w/2)≤len w/2)
  constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]

abbrev Edge := Node×ℕ
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace Axes
variable (A : Axes ι)

noncomputable def tc (e : Edge) : E ι := A.center (nodeT e.1) (mid (child e.1 e.2).val) (radius (child e.1 e.2).val)
noncomputable def treeCenters : Set (E ι) := range A.tc
noncomputable def lowerWitness : Set (E ι) := range (fun s : Node=>A.p (nodeT s))
noncomputable def upperWitness : Set (E ι) := A.q '' Branch
noncomputable def witness : Set (E ι) := A.lowerWitness∪A.upperWitness
noncomputable def wholeCompact : Set (E ι) := A.p '' lowerCompact ∪ A.q '' K

lemma tree_lower (s : Node) (e : Edge) : A.p (nodeT s)∈Metric.closedBall (A.tc e) 1 ↔ s=e.1 := by
  rw [tc,A.lower_trace (nodeT_bound _) (mid_bound _) (radius_bound _)]
  exact ⟨fun h=>nodeT_injective h,fun h=>congrArg nodeT h⟩
lemma tree_upper (x : ℝ) (e : Edge) : A.q x∈Metric.closedBall (A.tc e) 1 ↔ x∈box (child e.1 e.2).val := by
  rw [tc,A.upper_trace (nodeT_bound _) (mid_bound _) (radius_bound _) (radius_pos _).le,box_iff_abs]

lemma tc_injective : Function.Injective A.tc := by
  intro e f he
  have hp : e.1=f.1 := (A.tree_lower e.1 f).mp (by rw [←he]; exact (A.tree_lower e.1 e).mpr rfl)
  let x := mid (child e.1 e.2).val
  have hx : x∈box (child e.1 e.2).val := mid_mem _
  have hx' : x∈box (child f.1 f.2).val := (A.tree_upper x f).mp (by rw [←he]; exact (A.tree_upper x e).mpr hx)
  have hc : ones (child e.1 e.2).val=ones (child f.1 f.2).val := by rw [child_ones,child_ones,hp]
  have hw := valid_compare_eq hx hx' (child e.1 e.2).property (child f.1 f.2).property hc
  have hh := childWord_injective e.1 f.1 e.2 f.2 hw
  exact Prod.ext hh.1 hh.2

lemma tree_countable : A.treeCenters.Countable := countable_range _
lemma lower_mem_witness (s : Node) : A.p (nodeT s)∈A.witness := Or.inl (mem_range_self _)
lemma upper_mem_witness {x : ℝ} (hx : x∈Branch) : A.q x∈A.witness := Or.inr ⟨x,hx,rfl⟩
lemma witness_coord3_zero {x : E ι} (hx : x∈A.witness) : x A.i3=0 := by
  rcases hx with ⟨s,rfl⟩|⟨t,ht,rfl⟩ <;> simp
lemma witness_subset_compact : A.witness⊆A.wholeCompact := by
  intro x hx
  rcases hx with ⟨s,rfl⟩|⟨t,ht,rfl⟩
  · exact Or.inl ⟨nodeT s,nodeT_mem s,rfl⟩
  · exact Or.inr ⟨t,branch_subset_K ht,rfl⟩
lemma wholeCompact_compact : IsCompact A.wholeCompact :=
  (lowerCompact_compact.image A.p_cont).union (K_compact.image A.q_cont)
lemma wholeCompact_closed : IsClosed A.wholeCompact := A.wholeCompact_compact.isClosed

/-- The extra points in this closed compact superset are carried by a
countable list of lower reciprocal points and upper endpoints. -/
lemma extra_subset : A.wholeCompact\A.witness⊆(A.p '' lowerCompact)∪(A.q '' range lo) := by
  intro x hx
  obtain ⟨hK,hW⟩ := hx
  rcases hK with h|⟨t,ht,rfl⟩
  · exact Or.inl h
  · have hn : t∉Branch := fun h=>hW (A.upper_mem_witness h)
    exact Or.inr ⟨t,K_diff_branch_endpoints ⟨ht,hn⟩,rfl⟩
lemma extras_countable : (A.wholeCompact\A.witness).Countable :=
  ((lowerCompact_countable.image A.p).union ((countable_range lo).image A.q)).mono A.extra_subset

/-- A set of centres describing all members of a cover containing x. -/
def At (C : Set (E ι)) (x : E ι) : Set (E ι) := {c | c∈C ∧ x∈Metric.closedBall c 1}
lemma at_mono {C D : Set (E ι)} (h : C⊆D) (x : E ι) : At C x⊆At D x := fun _ hc=>⟨h hc.1,hc.2⟩

lemma tree_infinite_lower (s : Node) : (At A.treeCenters (A.p (nodeT s))).Infinite := by
  have hi : Function.Injective (fun i : ℕ=>A.tc (s,i)) := by
    intro i j h
    exact congrArg Prod.snd (A.tc_injective h)
  exact (infinite_range_of_injective hi).mono (by
    rintro c ⟨i,rfl⟩
    exact ⟨mem_range_self _,(A.tree_lower s (s,i)).mpr rfl⟩)
lemma tree_infinite_upper {x : ℝ} (hx : x∈Branch) : (At A.treeCenters (A.q x)).Infinite := by
  let S : Set Edge := {e | x∈box (child e.1 e.2).val}
  have hs : S.Infinite := by
    intro hfin
    have hb := (hfin.image fun e=>ones (child e.1 e.2).val).bddAbove
    obtain ⟨n,hn⟩ := hb
    obtain ⟨s,i,hi,hxI⟩ := branch_child_high hx n
    have hc : ones (child s i).val≤n := hn ⟨(s,i),hxI,rfl⟩
    omega
  exact (hs.image A.tc_injective.injOn).mono (by
    rintro c ⟨e,he,rfl⟩
    exact ⟨mem_range_self _,(A.tree_upper x e).mpr he⟩)
lemma tree_infinite_witness {x : E ι} (hx : x∈A.witness) : (At A.treeCenters x).Infinite := by
  rcases hx with ⟨s,rfl⟩|⟨t,ht,rfl⟩
  · exact A.tree_infinite_lower s
  · exact A.tree_infinite_upper ht

/-- No two-colouring of the tree centres can cover even the witness
set in both colours. -/
theorem tree_obstruction (color : E ι→Bool) : ¬(∀ x∈A.witness,∀ b : Bool,∃ c∈A.treeCenters,
    x∈Metric.closedBall c 1 ∧ color c=b) := by
  intro hh
  have hp (s : Node) : ∃ i : ℕ,color (A.tc (s,i))=true := by
    obtain ⟨c,⟨e,rfl⟩,hcov,hcol⟩ := hh _ (A.lower_mem_witness s) true
    have he := (A.tree_lower s e).mp hcov
    refine ⟨e.2,?_⟩
    have he' : (s,e.2)=e := Prod.ext he rfl
    rwa [he']
  classical
  let pick : Node→ℕ := fun s=>Classical.choose (hp s)
  let s : ℕ→Node := Nat.rec root (fun _ z=>child z (pick z))
  have hstep (k : ℕ) : s (k+1)=child (s k) (pick (s k)) := rfl
  have hc (k : ℕ) : ones (s k).val=k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [hstep,child_ones,ih]
  obtain ⟨x,hx,hbox⟩ := child_chain_point s rfl (fun k=>⟨pick (s k),hstep k⟩)
  obtain ⟨c,⟨e,rfl⟩,hcov,hcol⟩ := hh _ (A.upper_mem_witness hx) false
  have hxE := (A.tree_upper x e).mp hcov
  let k := ones e.1.val
  have hone : ones (child e.1 e.2).val=ones (s (k+1)).val := by rw [child_ones,hc (k+1)]
  have heq := valid_compare_eq hxE (hbox (k+1)) (child e.1 e.2).property (s (k+1)).property hone
  rw [hstep] at heq
  obtain ⟨he1,he2⟩ := childWord_injective e.1 (s k) e.2 (pick (s k)) heq
  have hei : e=(s k,pick (s k)) := Prod.ext he1 he2
  have hpick : color (A.tc (s k,pick (s k)))=true := Classical.choose_spec (hp (s k))
  rw [hei,hpick] at hcol
  contradiction

end Axes
end EMS
