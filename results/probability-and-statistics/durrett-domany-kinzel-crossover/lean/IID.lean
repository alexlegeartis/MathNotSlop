import Graph
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.MeasureTheory.Measure.Real
namespace DK
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
instance : MeasurableSpace Env := ⊤
instance : MeasurableSingletonClass Env := ⟨fun _ => trivial⟩
abbrev Cell := Env × Bool
abbrev Rows := ℤ → Cell
abbrev Omega := ℕ → Rows
def env (ω : Omega) : Medium := fun n x => (ω n x).1
def keep (ω : Omega) : Keep := fun n x => (ω n x).2
structure Params where
 d : ℝ
 ε : ℝ
 hd : 0 < d
 hd1 : d ≤ 1/2
 he : 0 < ε
 he1 : ε < 1

noncomputable def ew (p : Params) : Env → ℝ
 | .left => (1-p.d)/2
 | .right => (1-p.d)/2
 | .both => p.d
lemma ew_nn (p : Params) (e : Env) : 0 ≤ ew p e := by
 cases e <;> simp [ew] <;> linarith [p.hd,p.hd1]
noncomputable def epmf (p : Params) : PMF Env :=
 PMF.ofFintype (ENNReal.ofReal ∘ ew p) (by
  change ∑ x ∈ ({.left,.right,.both}:Finset Env), ENNReal.ofReal (ew p x) = 1
  rw [Finset.sum_insert (by decide : Env.left ∉ ({.right,.both}:Finset Env)),
      Finset.sum_insert (by decide : Env.right ∉ ({.both}:Finset Env)), Finset.sum_singleton]
  simp only [ew]
  rw [← ENNReal.ofReal_add (by linarith [p.hd1]) p.hd.le,
      ← ENNReal.ofReal_add (by linarith [p.hd1]) (by linarith [p.hd,p.hd1])]
  convert ENNReal.ofReal_one using 2; ring)
noncomputable def kpmf (p : Params) : PMF Bool :=
 PMF.ofFintype (fun b => ENNReal.ofReal (if b then 1-p.ε else p.ε)) (by
  rw [Fintype.sum_bool]
  simp only [Bool.false_eq_true,if_false,if_true]
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr p.he1.le) p.he.le]
  convert ENNReal.ofReal_one using 2; ring)
noncomputable def cell (p : Params) : Measure Cell := (epmf p).toMeasure.prod (kpmf p).toMeasure
instance (p : Params) : IsProbabilityMeasure (cell p) := by unfold cell; infer_instance
noncomputable def rows (p : Params) : Measure Rows := Measure.infinitePi (fun _ : ℤ => cell p)
instance (p : Params) : IsProbabilityMeasure (rows p) := by unfold rows; infer_instance
noncomputable def law (p : Params) : Measure Omega := Measure.infinitePi (fun _ : ℕ => rows p)
instance (p : Params) : IsProbabilityMeasure (law p) := by unfold law; infer_instance
lemma env_atom (p : Params) (e : Env) : (epmf p).toMeasure.real {e} = ew p e := by
 rw [measureReal_def,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
 exact ENNReal.toReal_ofReal (ew_nn p e)
lemma keep_atom (p : Params) (b : Bool) : (kpmf p).toMeasure.real {b} = if b then 1-p.ε else p.ε := by
 rw [measureReal_def,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
 exact ENNReal.toReal_ofReal (by cases b <;> simp <;> linarith [p.he,p.he1])
lemma cell_env (p : Params) (e : Env) : (cell p).real {z | z.1=e} = ew p e := by
 rw [show ({z : Cell | z.1=e}) = ({e}:Set Env) ×ˢ (univ:Set Bool) by ext z; simp]
 rw [measureReal_def,cell,Measure.prod_prod,measure_univ,mul_one,← measureReal_def,env_atom]
lemma cell_keep (p : Params) (b : Bool) : (cell p).real {z | z.2=b} = if b then 1-p.ε else p.ε := by
 rw [show ({z : Cell | z.2=b}) = (univ:Set Env) ×ˢ ({b}:Set Bool) by ext z; simp]
 rw [measureReal_def,cell,Measure.prod_prod,measure_univ,one_mul,← measureReal_def,keep_atom]
lemma cell_joint (p : Params) (e : Env) (b : Bool) :
 (cell p).real {(e,b)} = ew p e * (if b then 1-p.ε else p.ε) := by
 rw [show ({(e,b)} : Set Cell) = ({e}:Set Env) ×ˢ ({b}:Set Bool) by ext z; simp]
 rw [measureReal_def,cell,Measure.prod_prod,ENNReal.toReal_mul,← measureReal_def,← measureReal_def,env_atom,keep_atom]

lemma iid_rows (p : Params) :
 iIndepFun (fun n (ω : Omega) => ω n) (law p) :=
 iIndepFun_infinitePi (X := fun _ r => r) (fun _ => measurable_id)
lemma row_map (p : Params) (n : ℕ) : (law p).map (fun ω => ω n) = rows p :=
 Measure.infinitePi_map_eval _ _
lemma cell_map (p : Params) (x : ℤ) : (rows p).map (fun r => r x) = cell p :=
 Measure.infinitePi_map_eval _ _
lemma cell_pair_map (p : Params) {x y : ℤ} (h : x ≠ y) :
 (rows p).map (fun r => (r x,r y)) = (cell p).prod (cell p) :=
 Measure.infinitePi_map_eval_prod h
def depends {α : Type*} (I : Finset ℕ) (f : Omega → α) : Prop :=
 ∀ ω ψ, (∀ i ∈ I, ω i = ψ i) → f ω = f ψ
def fill (I : Finset ℕ) (r : I → Rows) : Omega :=
 fun n => if h : n ∈ I then r ⟨n,h⟩ else fun _ => (.left,true)
lemma fill_meas (I : Finset ℕ) : Measurable (fill I) := by
 apply measurable_pi_lambda
 intro n
 by_cases h : n∈I
 · simpa [fill,h] using (measurable_pi_apply (⟨n,h⟩ : ↥I) : Measurable fun r : I → Rows => r ⟨n,h⟩)
 · simp [fill,h]
lemma factor_dep {α : Type*} (I : Finset ℕ) (f : Omega→α) (h : depends I f) :
 f = fun ω => f (fill I (fun i => ω i)) := by
 funext ω; apply h; intro i hi; simp [fill,hi]
lemma independent_dep {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
 (p : Params) (I J : Finset ℕ) (hIJ : Disjoint I J) (f : Omega → α) (g : Omega → β)
 (hf : Measurable f) (hg : Measurable g) (hdf : depends I f) (hdg : depends J g) :
 IndepFun f g (law p) := by
 rw [factor_dep I f hdf,factor_dep J g hdg]
 exact (iid_rows p |>.indepFun_finset I J hIJ (fun n => measurable_pi_apply n)).comp
             (hf.comp (fill_meas I)) (hg.comp (fill_meas J))
lemma shift_map (p : Params) (s : ℕ) (x : ℤ) :
 (law p).map (fun ω : Omega => fun n k => ω (s+n) (x+k)) = law p := by
 have hs : Function.Injective (fun n : ℕ => s+n) := by intro a b h; exact add_left_cancel h
 have hx : Function.Injective (fun k : ℤ => x+k) := by intro a b h; exact add_left_cancel h
 have A : (law p).map (fun ω : Omega => fun n => ω (s+n)) = law p :=
    Measure.map_infinitePi_infinitePi_of_inj hs
 have B : (rows p).map (fun r : Rows => fun k => r (x+k)) = rows p :=
    Measure.map_infinitePi_infinitePi_of_inj hx
 have C : Measurable (fun ω : Omega => fun n => ω (s+n)) := by fun_prop
 have E : Measurable (fun r : Rows => fun k => r (x+k)) := by fun_prop
 change (law p).map ((fun ω : Omega => fun n k => ω n (x+k)) ∘ (fun ω : Omega => fun n => ω (s+n))) = _
 rw [← Measure.map_map (by fun_prop) C,A]
 unfold law
 rw [Measure.infinitePi_map_pi _ (fun _ => E)]
 simp_rw [B]
end DK
