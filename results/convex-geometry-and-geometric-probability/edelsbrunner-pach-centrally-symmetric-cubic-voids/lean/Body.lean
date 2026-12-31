import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp
namespace Void
noncomputable section
abbrev P := ℝ × ℝ × ℝ
def r (n : ℕ) : ℝ := (1/2:ℝ)^n
lemma rp (n : ℕ) : 0 < r n := by unfold r; positivity
lemma ru (n : ℕ) : r n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
lemma sep {n m : ℕ} (h : n < m) : 2*r m ≤ r n := by
  have hh : r m ≤ r (n+1) := pow_le_pow_of_le_one (by norm_num) (by norm_num) h
  unfold r at *
  rw [pow_succ] at hh
  linarith
def gap (t : ℝ) (p : P) := t^2-p.2.1-2*t*p.1
def face (t : ℝ) (p : P) : Prop :=
  0 ≤ gap t p ∧ p.2.2 ≤ gap t p ∧
  -p.2.2 ≤ gap t p + t^4*(p.1-t)/8 ∧
  t*(p.1-t+p.2.2-2) ≤ 8*(gap t p+4-4*p.2.2) ∧
  -(t*(p.1-t+p.2.2-2)) ≤ 8*(gap t p+4-4*p.2.2)
def side : Set P := {p | ∀ n : ℕ, face (r n) p}
def flip (p : P) : P := (-p.1,-100-p.2.1,-p.2.2)
def box : Set P := Set.Icc ((-4,-110,-4) : P) (4,10,4)
def K : Set P := box ∩ (side ∩ (flip ⁻¹' side))
lemma cs : IsClosed side := by
  unfold side
  rw [Set.ofPred_forall]
  apply isClosed_iInter
  intro n
  unfold face gap
  simp only [Set.ofPred_and]
  repeat' first | apply IsClosed.inter | exact isClosed_le (by fun_prop) (by fun_prop)
lemma kc : IsCompact K := by
  exact isCompact_Icc.inter_right (cs.inter (cs.preimage (show Continuous flip by unfold flip; fun_prop)))
lemma sc : Convex ℝ side := by
  intro p hp q hq a b ha hb hab n
  obtain ⟨p1,p2,p3,p4,p5⟩ := hp n
  obtain ⟨q1,q2,q3,q4,q5⟩ := hq n
  simp only [face,gap,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at *
  generalize r n = t at *
  have co : ∀ c : ℝ, a*c+b*c=c := fun c => by rw [← add_mul, hab,one_mul]
  refine ⟨?_,?_,?_,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_left p1 ha,mul_le_mul_of_nonneg_left q1 hb,co (t^2)]
  · linarith only [mul_le_mul_of_nonneg_left p2 ha,mul_le_mul_of_nonneg_left q2 hb,co (t^2)]
  · linarith only [mul_le_mul_of_nonneg_left p3 ha,mul_le_mul_of_nonneg_left q3 hb,co (t^2),co (t^5)]
  · linarith only [mul_le_mul_of_nonneg_left p4 ha,mul_le_mul_of_nonneg_left q4 hb,co (t^2),co t,hab]
  · linarith only [mul_le_mul_of_nonneg_left p5 ha,mul_le_mul_of_nonneg_left q5 hb,co (t^2),co t,hab]
lemma kv : Convex ℝ K := by
  have hbox : Convex ℝ box := by
    rw [show box = Set.Icc (-4 : ℝ) 4 ×ˢ Set.Icc (-110 : ℝ) 10 ×ˢ Set.Icc (-4 : ℝ) 4 by ext ⟨x,y,z⟩; simp [box, Set.mem_Icc, Prod.le_def]]
    exact (convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _))
  apply hbox.inter
  apply sc.inter
  intro p hp q hq a b ha hb hab
  have e : flip (a • p + b • q) = a • flip p + b • flip q := by
    ext <;> simp [flip] <;> linarith
  exact show flip _ ∈ side from e.symm ▸ (sc (show flip p ∈ side from hp) (show flip q ∈ side from hq) ha hb hab)
lemma far {p : P} (x : -4 ≤ p.1 ∧ p.1 ≤ 4) (y : p.2.1 ≤ -42)
    (z : -4 ≤ p.2.2 ∧ p.2.2 ≤ 4) : p ∈ side := by
  intro n
  have t := rp n
  have u := ru n
  have f : (r n)^4 ≤ 1 := pow_le_one₀ t.le u
  have g : 32 ≤ gap (r n) p := by unfold gap; nlinarith
  have e : -11 ≤ r n*(p.1-r n+p.2.2-2) ∧ r n*(p.1-r n+p.2.2-2) ≤ 10 := by
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left (show p.1-r n+p.2.2-2 ≤ 10 by linarith) t.le,
      mul_le_mul_of_nonneg_left (show -11 ≤ p.1-r n+p.2.2-2 by linarith) t.le]
  refine ⟨by linarith, by linarith, ?_, by linarith, by linarith⟩
  nlinarith [mul_le_mul_of_nonneg_left (show -5 ≤ p.1-r n by linarith) (pow_nonneg t.le 4)]
lemma symm {p : P} (hp : p ∈ K) : flip p ∈ K := by
  have e : flip (flip p) = p := by simp [flip]
  refine ⟨?_,hp.2.2,show flip (flip p) ∈ side by rw [e]; exact hp.2.1⟩
  obtain ⟨⟨a,b,c⟩,d,e,f⟩ := hp.1
  change (-4 ≤ -p.1 ∧ -110 ≤ -100-p.2.1 ∧ -4 ≤ -p.2.2) ∧
    (-p.1 ≤ 4 ∧ -100-p.2.1 ≤ 10 ∧ -p.2.2 ≤ 4)
  change -4 ≤ p.1 at a; change -110 ≤ p.2.1 at b; change -4 ≤ p.2.2 at c; change p.1 ≤ 4 at d; change p.2.1 ≤ 10 at e; change p.2.2 ≤ 4 at f
  constructor <;> refine ⟨by linarith,by linarith,by linarith⟩
lemma enter {p : P} (x : -4 ≤ p.1 ∧ p.1 ≤ 4) (y : -58 ≤ p.2.1 ∧ p.2.1 ≤ 10)
    (z : -4 ≤ p.2.2 ∧ p.2.2 ≤ 4) (a : p ∈ side) : p ∈ K := by
  refine ⟨⟨⟨x.1,?_,z.1⟩,x.2,y.2,z.2⟩,a,?_⟩
  · change -110 ≤ p.2.1; linarith
  · change flip p ∈ side
    apply far <;> simp only [flip] <;> first | constructor <;> linarith | linarith
lemma ki : (interior K).Nonempty := by
  let U : Set P := {p | -1 < p.1 ∧ p.1 < 1 ∧ -51 < p.2.1 ∧ p.2.1 < -49 ∧ -1 < p.2.2 ∧ p.2.2 < 1}
  have o : IsOpen U := by
    unfold U
    simp only [Set.ofPred_and]
    repeat' first | apply IsOpen.inter | exact isOpen_lt (by fun_prop) (by fun_prop)
  have incl : U ⊆ K := by
    rintro p ⟨a,b,c,d,e,f⟩
    exact enter ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩
      (far ⟨by linarith,by linarith⟩ (by linarith) ⟨by linarith,by linarith⟩)
  exact ⟨(0,-50,0),interior_maximal incl o (by norm_num [U])⟩
