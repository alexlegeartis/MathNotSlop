import Config
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace Squares

def rootK (p R : ℝ) : ℝ := (1+Real.sqrt (1+4*R/p))/2

theorem rootK_spec {p R : ℝ} (hp : 0<p) (hR : 0<R) :
    1<rootK p R ∧ p*rootK p R*(rootK p R-1)=R := by
  have hpos : 0 < 4*R/p := by positivity
  have hn : 0 ≤ 1+4*R/p := by linarith
  have hs := Real.sq_sqrt hn
  have ht := Real.sqrt_nonneg (1+4*R/p)
  have hgt : 1 < Real.sqrt (1+4*R/p) := by
    by_contra! h
    have hu : Real.sqrt (1+4*R/p)^2 ≤ 1 := by nlinarith
    linarith
  constructor
  · unfold rootK; linarith
  · unfold rootK
    have hx : p*(4*R/p)=4*R := by field_simp
    nlinarith [congrArg (fun x : ℝ => p*x) hs]

theorem rootK_unique {p R k : ℝ} (hp : 0<p) (hR : 0<R) (hk : 1<k)
    (he : p*k*(k-1)=R) : rootK p R = k := by
  rcases rootK_spec hp hR with ⟨hl,el⟩
  have he' : p*(rootK p R-k)*(rootK p R+k-1)=0 := by
    nlinarith
  rcases mul_eq_zero.mp he' with h|h
  · rcases mul_eq_zero.mp h with h|h
    · linarith
    · linarith
  · linarith

theorem triple_growth {p q k l : ℝ} (hq : 0<q) (hp : q<p)
    (hk : 1<k) (hl : 1<l) (e : p*k*(k-1)=q*l*(l-1)) :
    k<l ∧ p*(k-1)^2 < q*(l-1)^2 := by
  have hkl : k<l := by
    by_contra! h
    have h1 : q*l*(l-1) ≤ q*k*(k-1) := by gcongr
    have h2 : q*k*(k-1) < p*k*(k-1) := by gcongr
    linarith
  refine ⟨hkl, ?_⟩
  apply lt_of_mul_lt_mul_right _ (by linarith : 0≤l)
  have hpos : 0<p*(k-1)*(l-k) := mul_pos (mul_pos (hq.trans hp) (sub_pos.mpr hk)) (sub_pos.mpr hkl)
  nlinarith [congrArg (fun t : ℝ => t*(l-1)) e]

def base (s : ℝ) : Config := ⟨s,s,s,s⟩
def target (s : ℝ) : ℝ := (1-s)*(1-2*s)
def pertB (s v : ℝ) : ℝ := 1-s+v
def pertD (s v : ℝ) : ℝ := (1-s)^2/pertB s v
def pb (s v : ℝ) : ℝ := 1-pertB s v
def pd (s v : ℝ) : ℝ := 1-pertD s v
def prodBD (s v : ℝ) : ℝ := pb s v * pd s v
def K (s v : ℝ) : ℝ := rootK (prodBD s v) (target s)
def perturb (s v : ℝ) : Config :=
  ⟨1-pb s v*K s v,pb s v,1-pd s v*K s v,pd s v⟩

theorem pb_zero (s : ℝ) : pb s 0 = s := by unfold pb pertB; ring
theorem pd_zero {s : ℝ} (hs : s<1) : pd s 0 = s := by
  unfold pd pertD pertB
  have hn : 1-s ≠ 0 := by linarith
  simp only [add_zero]
  field_simp [hn]
  ring

theorem prodBD_zero {s : ℝ} (hs : s<1) : prodBD s 0 = s^2 := by
  rw [prodBD,pb_zero,pd_zero hs]; ring

theorem target_pos {s : ℝ} (hs : 0<s) (ht : 2*s<1) : 0<target s := by
  unfold target; exact mul_pos (by linarith) (by linarith)

theorem K_zero {s : ℝ} (hs : 0<s) (ht : 2*s<1) :
    K s 0 = (1-s)/s := by
  rw [K,prodBD_zero (by linarith)]
  apply rootK_unique (by positivity) (target_pos hs ht)
  · apply (lt_div_iff₀ hs).2
    linarith
  · unfold target
    field_simp
    ring

theorem perturb_zero {s : ℝ} (hs : 0<s) (ht : 2*s<1) :
    perturb s 0 = base s := by
  unfold perturb base
  rw [pb_zero,pd_zero (by linarith),K_zero hs ht]
  have h : 1-s*((1-s)/s) = s := by field_simp; ring
  rw [h]

theorem product_fixed {s v : ℝ} (h : 0<pertB s v) :
    pertB s v * pertD s v = (1-s)^2 := by
  unfold pertD
  field_simp

theorem product_drop {s v : ℝ} (hs : 0<s) (ht : 2*s<1) (hv : 0<v) :
    prodBD s v < s^2 := by
  have hb : 0<pertB s v := by unfold pertB; linarith
  have he : pertB s v+pertD s v-2*(1-s) = v^2/pertB s v := by
    unfold pertD pertB
    have hb0 : 1-s+v ≠ 0 := by linarith
    field_simp [hb0]
    ring
  have hp := product_fixed hb
  have hz : 0<v^2/pertB s v := by positivity
  unfold prodBD pb pd
  nlinarith

theorem base_r (s : ℝ) :
    (base s).r1 = target s ∧ (base s).r2 = target s ∧
    (base s).r3 = (1-s)^2 ∧ (base s).t = (1-2*s)^2 := by
  unfold base target Config.r1 Config.r2 Config.r3 Config.t
  dsimp
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

theorem pert_r (s v : ℝ) :
    (perturb s v).r1 = prodBD s v*K s v*(K s v-1) ∧
    (perturb s v).r2 = prodBD s v*K s v*(K s v-1) ∧
    (perturb s v).r3 = pertB s v*pertD s v ∧
    (perturb s v).t = prodBD s v*(K s v-1)^2 := by
  simp only [perturb,Config.r1,Config.r2,Config.r3,Config.t,prodBD]
  constructor
  · ring
  constructor
  · ring
  constructor
  · rw [pb,pd]; ring
  · ring

theorem base_root_relation {s : ℝ} (hs : 0<s) :
    s^2*((1-s)/s)*((1-s)/s-1)=target s ∧
    s^2*((1-s)/s-1)^2=(1-2*s)^2 := by
  constructor
  · unfold target; field_simp; ring
  · field_simp; ring

end Squares
