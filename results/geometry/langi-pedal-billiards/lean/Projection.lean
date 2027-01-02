import Normal
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NthRewrite
namespace Langi
open Set Filter Topology
namespace Data
variable (D : Data)
lemma orth_smul {x y : V} (h : dot (D.g x) y = 0) (r : ℝ) : dot (D.g (r • x)) y = 0 := by
  rcases lt_trichotomy r 0 with hn|hz|hp
  · have H : r • x = -((-r) • x) := by simp
    rw [H,D.g_neg,D.g_smul (neg_pos.mpr hn),neg_dot,h,neg_zero]
  · simp [hz,g]
  · rw [D.g_smul hp,h]
lemma orth_ray {x n d : V} (hn : n≠0) (hd : d≠0)
    (hn₀ : dot (D.g n) d=0) (hx₀ : dot (D.g x) d=0) :
    ∃ r : ℝ, x=r•n := by
  by_cases hx : x=0
  · exact ⟨0,by simp [hx]⟩
  have H := perp_kernel (x := D.g x) (y := D.g n) hd (D.g_ne hn) (by rwa [dot_comm]) (by rwa [dot_comm])
  obtain ⟨r,hr⟩ : ∃ r : ℝ, D.g x = r • D.g n := H
  have ha := D.support_abs x n
  rw [hr,smul_dot,D.self,abs_mul,abs_of_pos (D.pos n hn)] at ha
  have hb := D.support_abs n x
  have hself := D.self x
  rw [hr,smul_dot] at hself
  have r1 : |r| ≤ 1 := by
    apply le_of_mul_le_mul_right _ (D.pos n hn)
    simpa using ha
  have r2 : 1 ≤ |r| := by
    have H' : D.F x = |r| * |dot (D.g n) x| := by rw [←abs_mul,hself,abs_of_pos (D.pos x hx)]
    have H'' := mul_le_mul_of_nonneg_left hb (abs_nonneg r)
    apply le_of_mul_le_mul_right _ (D.pos x hx)
    rw [one_mul]
    exact H'.trans_le H''
  have hrr : |r|=1 := le_antisymm r1 r2
  rcases (abs_eq (by norm_num : (0:ℝ)≤1)).mp hrr with h1|h1
  · have he : D.g n=D.g x := by rw [hr,h1,one_smul]
    obtain ⟨t,ht,heq⟩ := D.same_g_ray hn hx he
    exact ⟨t,heq⟩
  · have he : D.g (-n)=D.g x := by rw [D.g_neg,hr,h1,neg_one_smul]
    obtain ⟨t,ht,heq⟩ := D.same_g_ray (neg_ne_zero.mpr hn) hx he
    exact ⟨-t,by simpa using heq⟩
noncomputable def par (x d : V) : ℝ := det x (D.normal d) / det d (D.normal d)
lemma par_add (x y d : V) : D.par (x+y) d = D.par x d + D.par y d := by
  unfold par; simp only [←add_div]; congr 1; rw [det_swap (x+y),det_add,det_swap x,det_swap y]; ring
lemma par_smul (r : ℝ) (x d : V) : D.par (r • x) d = r * D.par x d := by
  unfold par
  have h : det (r • x) (D.normal d) = r * det x (D.normal d) := by rw [det_swap (r•x),det_smul,det_swap x]; ring
  rw [h]; ring
lemma par_neg (x d : V) : D.par (-x) d = -D.par x d := by simpa using D.par_smul (-1) x d
lemma par_self {d : V} (hd : d≠0) : D.par d d=1 := div_self (D.normal_trans hd).ne'
lemma par_res {d : V} (hd : d≠0) (x : V) : dot (D.g (x-D.par x d • d)) d=0 := by
  have h := decompose (D.normal_trans hd).ne' x
  have hr : x - D.par x d • d = (det d x/det d (D.normal d)) • D.normal d := by
    change x - (det x (D.normal d)/det d (D.normal d)) • d = _
    nth_rw 1 [h]
    abel
  rw [hr]
  exact D.orth_smul (D.normal_orth hd) _
lemma par_of_orth {x d : V} (hd : d≠0) (h : dot (D.g x) d=0) : D.par x d=0 := by
  obtain ⟨r,hr⟩ := D.orth_ray (D.unit_ne (D.normal_unit hd)) hd (D.normal_orth hd) h
  rw [hr,D.par_smul]
  simp [par]
lemma par_proj {d : V} (hd : d≠0) {x : V} {t : ℝ} (h : dot (D.g (x-t • d)) d=0) : D.par x d=t := by
  have h0 := D.par_of_orth hd h
  have he : x = (x-t•d)+t•d := by abel
  calc
    D.par x d = D.par ((x-t•d)+t•d) d := congrArg (fun y=>D.par y d) he
    _ = t := by rw [D.par_add,h0,D.par_smul,D.par_self hd]; ring
lemma par_cont_at {x d : V} (hd : d≠0) : ContinuousAt (fun p : V × V => D.par p.1 p.2) (x,d) := by
  have hn : ContinuousAt D.normal d := (D.normal_cont d (by simpa using hd)).continuousAt (by simpa using isOpen_compl_singleton.mem_nhds (show d∈({0}:Set V)ᶜ by simpa using hd))
  have nh : ContinuousAt (fun p : V × V => D.normal p.2) (x,d) := by simpa only [Function.comp_def] using hn.comp (continuous_snd.continuousAt (x:=(x,d)))
  have h1 : ContinuousAt (fun p : V × V => det p.1 (D.normal p.2)) (x,d) := by unfold det; fun_prop
  have h2 : ContinuousAt (fun p : V × V => det p.2 (D.normal p.2)) (x,d) := by unfold det; fun_prop
  exact h1.div h2 (D.normal_trans hd).ne'
end Data
end Langi
