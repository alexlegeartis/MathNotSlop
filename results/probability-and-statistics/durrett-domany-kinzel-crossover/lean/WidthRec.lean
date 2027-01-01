import Width
import ContactRec
namespace DK
open MeasureTheory Set
open scoped Classical
def seeds : Env → Finset ℤ
 | .left => {0}
 | .right => {1}
 | .both => {0,1}
lemma env_seed (ω : Omega) :
 reach (env ω) alive 0 {0} = (seeds (ω 0 0).1 : Set ℤ) := by
 ext z
 simp only [reach,mem_setOf_eq,mem_singleton_iff,exists_eq_left,alive,true_and,env]
 cases h : (ω 0 0).1 <;> simp [Bool.exists_bool,go,allow,seeds] <;> aesop
lemma W_one (p : Params) (t : ℕ) : W p t 1 = count p false 0 t {0} := by simp [W]
lemma W_step (p : Params) (t : ℕ) :
 W p (t+1) 1 = W p t 1+p.d*D p t 1 := by
 let B := Finset.Icc (0:ℤ) (1+t)
 have s0 (ω : Omega) : MR false ω 0 (t+1) (↑({0}:Finset ℤ)) ⊆ (B : Set ℤ) := by
   intro y hy
   obtain ⟨x,hx,hl,hr⟩ := run_loc _ _ _ _ _ _ hy
   simp at hx
   change y ∈ B
   rw [Finset.mem_Icc]; omega
 let E := fun (y : ℤ) (e : Env) => {ω | y ∈ MR false ω 1 t (↑(seeds e))}
 have ss (e : Env) (ω : Omega) : MR false ω 1 t (↑(seeds e)) ⊆ (B : Set ℤ) := by
   intro y hy
   obtain ⟨x,hx,hl,hr⟩ := run_loc _ _ _ _ _ _ hy
   change y ∈ B
   rw [Finset.mem_Icc]
   cases e <;> simp [seeds] at hx <;> omega
 let X : Omega → Env := fun ω => (ω 0 0).1
 have hp (e : Env) : P p {ω|X ω=e} = ew p e := by
   exact (P_one_cell p 0 0 {c:Cell | c.1=e} (cell_exists_meas _)).trans (cell_env p e)
 have hy (y : ℤ) : P p {ω | y ∈ MR false ω 0 (t+1) (↑({0}:Finset ℤ))} =
     ∑ e : Env, ew p e * P p (E y e) := by
   have hset : {ω | y ∈ MR false ω 0 (t+1) (↑({0}:Finset ℤ))} = {ω| ω ∈ E y (X ω)} := by
     ext ω
     simp only [Finset.coe_singleton,MR,modeKeep,Bool.false_eq_true,if_false,mem_setOf_eq]
     rw [run_first,env_seed] <;> rfl
   rw [hset,P_cases p 1 t X Finset.univ (by fun_prop)
      (by intro ω ψ h; unfold X; rw [h 0 (by simp)]) (by simp) (E y)
      (fun _ => MR_mem_meas _ _ _ _ _) (fun _ => MR_mem_dep _ _ _ _ _)]
   simp only [hp]
 have he (e : Env) : (∑ y ∈ B, ew p e * P p (E y e)) =
     ew p e * count p false 1 t (seeds e) := by
   rw [← Finset.mul_sum,count_on p false 1 t (seeds e) B (ss e)] <;> rfl
 have h2 : count p false 1 t (seeds .both) = W p t 2 := by
   have a : (Finset.Icc (0:ℤ) (↑(2:ℕ)-1)).map (translate 0) = seeds .both := by
     ext z; simp [translate,seeds]; omega
   rw [← a,count_shift] <;> rfl
 rw [W_one,count_on p false 0 (t+1) {0} B s0]
 simp_rw [hy]
 rw [Finset.sum_comm]
 simp only [he,sum_env,h2]
 have inc : W p t 2 = D p t 1 + W p t 1 := by linarith [W_inc p t 1 (by decide)]
 rw [inc]
 simp only [seeds,ew,single_count_shift p false 1 t,W_one]
 ring
end DK
