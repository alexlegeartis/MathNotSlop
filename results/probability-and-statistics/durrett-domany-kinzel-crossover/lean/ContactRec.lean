import Contact
namespace DK
open Set MeasureTheory
open scoped Classical
@[simp] lemma env_LR : (Env.left == Env.right)=false := by decide
@[simp] lemma env_BR : (Env.both == Env.right)=false := by decide
@[simp] lemma env_RL : (Env.right == Env.left)=false := by decide
@[simp] lemma env_BL : (Env.both == Env.left)=false := by decide
lemma sum_env {M : Type*} [AddCommMonoid M] (f : Env → M) :
 ∑ e, f e = f .left + (f .right + f .both) := by
 change ∑ e ∈ ({.left,.right,.both}:Finset Env), f e = _
 rw [Finset.sum_insert (by decide : Env.left ∉ ({.right,.both}:Finset Env)),
     Finset.sum_insert (by decide : Env.right ∉ ({.both}:Finset Env)),Finset.sum_singleton]
lemma cell_exists_meas (E : Set Cell) : MeasurableSet E := E.to_countable.measurableSet
lemma C_step_zero (p : Params) (t : ℕ) :
 C p (t+1) 0=(1-p.ε)*((1-p.d)*C p t 0+p.d*C p t 1) := by
 let X : Omega→Cell := fun ω=>ω 0 0
 let E : Cell→Set Omega := fun a=>
  if a.2 then {ω|contact ω 1 (go 0 (a.1 == Env.right)) (go 0 (!(a.1 == Env.left))) t} else ∅
 have hEq : C p (t+1) 0 = P p {ω|ω∈E (X ω)} := by
   unfold C; congr 1; ext ω
   by_cases h : (X ω).2=true <;> simp [E,X,h,contact,env,keep,loStep,hiStep] at *
 have he (a : Cell) : MeasurableSet (E a) := by unfold E; split <;> [apply contact_meas;exact MeasurableSet.empty]
 have hde (a : Cell) : depends (Finset.Ico 1 (1+t)) (fun ω=>decide (ω∈E a)) := by
   unfold E; split
   · exact contact_dep _ _ _ _
   · intro ω ψ h; rfl
 rw [hEq,P_cases p 1 t X Finset.univ (by fun_prop)
   (by intro ω ψ h; exact congrFun (h 0 (by simp)) 0) (by simp) E he hde]
 have hm (a : Cell) : P p {ω|X ω=a}=ew p a.1 * (if a.2 then 1-p.ε else p.ε) := by
   change P p ((fun ω : Omega=>ω 0 0) ⁻¹' {a}) = _
   rw [P_one_cell p 0 0 _ (measurableSet_singleton _)]
   rcases a with ⟨e,b⟩; exact cell_joint p e b
 simp only [hm,Fintype.sum_prod_type,sum_env,Fintype.sum_bool]
 have hL : P p (E (.left,true))=C p t 0 := by
   simpa [E,go] using C_shift p 1 t 0 0
 have hR : P p (E (.right,true))=C p t 0 := by
   simpa [E,go] using C_shift p 1 t 1 0
 have hB : P p (E (.both,true))=C p t 1 := by
   simpa [E,go] using C_shift p 1 t 0 1
 have hfalse (e : Env) : P p (E (e,false))=0 := by simp [E,P_empty]
 simp only [hL,hR,hB,hfalse,ew,Bool.false_eq_true,if_false,if_true,mul_zero,add_zero,zero_add]
 ring
noncomputable def a (p : Params) : ℝ := (1+p.d)/2
noncomputable def u (p : Params) : ℝ := (a p)^2
noncomputable def v (p : Params) : ℝ := (1-a p)^2
noncomputable def w (p : Params) : ℝ := 2*a p*(1-a p)
lemma a_range (p : Params) : 0≤a p ∧ a p ≤ 1 := by unfold a; constructor <;> linarith [p.hd,p.hd1]
lemma prob_nonneg (p : Params) : 0≤u p ∧ 0≤v p ∧ 0≤w p := by
 unfold u v w; have ha := a_range p
 exact ⟨sq_nonneg _,sq_nonneg _,mul_nonneg (mul_nonneg (by norm_num) ha.1) (sub_nonneg.mpr ha.2)⟩
lemma prob_sum (p : Params) : u p+v p+w p=1 := by unfold u v w; ring
lemma prob_diff (p : Params) : u p-v p=p.d := by unfold u v a; ring
lemma prob_jump (p : Params) : 1/2 ≤ u p+v p := by unfold u v; nlinarith [sq_nonneg (a p-1/2)]
lemma C_step_pos (p : Params) (t j : ℕ) (hj : 0<j) :
 C p (t+1) j=u p*C p t (j+1)+v p*C p t (j-1)+w p*C p t j := by
 let X : Omega→Env×Env := fun ω=>((ω 0 0).1,(ω 0 j).1)
 let E : Env×Env→Set Omega := fun ab=>
     {ω|contact ω 1 (go 0 (ab.1 == Env.right)) (go j (!(ab.2 == Env.left))) t}
 have hj' : (0:ℤ)≠(j:ℤ) := by omega
 have hEq : C p (t+1) j=P p {ω|ω∈E (X ω)} := by
   unfold C; congr 1; ext ω
   simp [E,X,contact,env,keep,loStep,hiStep,hj']
 have he (e : Env×Env) : MeasurableSet (E e) := contact_meas _ _ _ _
 have hde (e : Env×Env) : depends (Finset.Ico 1 (1+t)) (fun ω=>decide (ω∈E e)) := contact_dep _ _ _ _
 rw [hEq,P_cases p 1 t X Finset.univ (by fun_prop)
    (by intro ω ψ h; unfold X; rw [h 0 (by simp)]) (by simp) E he hde]
 have hm (ab : Env×Env) : P p {ω|X ω=ab}=ew p ab.1*ew p ab.2 := by
   rcases ab with ⟨e,f⟩
   simp only [X,Prod.mk.injEq]
   have h := P_two_cells p 0 hj' {c:Cell|c.1=e} {c:Cell|c.1=f} (cell_exists_meas _) (cell_exists_meas _)
   rw [cell_env,cell_env] at h
   exact h
 simp only [hm,Fintype.sum_prod_type,sum_env,ew]
 have h00 : P p {ω|contact ω 1 0 (j:ℤ) t}=C p t j := by simpa using C_shift p 1 t 0 j
 have h01 : P p {ω|contact ω 1 0 ((j:ℤ)+1) t}=C p t (j+1) := by simpa using C_shift p 1 t 0 (j+1)
 have h10 : P p {ω|contact ω 1 1 (j:ℤ) t}=C p t (j-1) := by
   have h := C_shift p 1 t 1 (j-1)
   rw [Nat.cast_sub (by omega : 1≤j)]
     at h
   simpa [show 1+((j:ℤ)-1)=j by ring] using h
 have h11 : P p {ω|contact ω 1 1 ((j:ℤ)+1) t}=C p t j := by
   simpa [add_comm] using C_shift p 1 t 1 j
 simp only [E,go,beq_self_eq_true,env_LR,env_BR,env_RL,env_BL,reduceCtorEq,if_true,if_false,Bool.not_true,Bool.not_false,
    zero_add,add_zero,h00,h01,h10,h11]
 unfold u v w a
 ring
end DK
