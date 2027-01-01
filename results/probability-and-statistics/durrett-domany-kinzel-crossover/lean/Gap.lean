import ContactRec
namespace DK
open Set MeasureTheory
open scoped Classical
lemma low_first (A : Medium) (s t : ℕ) (x : ℤ) :
 low A s x (t+1) = low A (s+1) (loStep (A s) x) t := by
 induction t with
 | zero => simp [low]
 | succ t ih =>
   change loStep (A (s+(t+1))) (low A s x (t+1)) = loStep (A (s+1+t)) (low A (s+1) (loStep (A s) x) t)
   rw [ih,show s+(t+1)=s+1+t by omega]
lemma high_first (A : Medium) (s t : ℕ) (x : ℤ) :
 high A s x (t+1) = high A (s+1) (hiStep (A s) x) t := by
 induction t with
 | zero => simp [high]
 | succ t ih =>
   change hiStep (A (s+(t+1))) (high A s x (t+1)) = hiStep (A (s+1+t)) (high A (s+1) (hiStep (A s) x) t)
   rw [ih,show s+(t+1)=s+1+t by omega]
lemma low_xshift (ω : Omega) (s t : ℕ) (x l : ℤ) :
 low (env ω) s (x+l) t = x+low (env (fun n k=>ω (s+n) (x+k))) 0 l t := by
 induction t with
 | zero => rfl
 | succ t ih =>
   simp only [low,ih,loStep,env,go_add,Nat.zero_add]
lemma high_xshift (ω : Omega) (s t : ℕ) (x l : ℤ) :
 high (env ω) s (x+l) t = x+high (env (fun n k=>ω (s+n) (x+k))) 0 l t := by
 induction t with
 | zero => rfl
 | succ t ih =>
   simp only [high,ih,hiStep,env,go_add,Nat.zero_add]
lemma low_range (A : Medium) (s t : ℕ) (x : ℤ) :
 x≤low A s x t ∧ low A s x t≤x+(t:ℤ) := by
 induction t with
 | zero => simp [low]
 | succ t ih => simp only [low,loStep,go]; split <;> omega
lemma high_range (A : Medium) (s t : ℕ) (x : ℤ) :
 x≤high A s x t ∧ high A s x t≤x+(t:ℤ) := by
 induction t with
 | zero => simp [high]
 | succ t ih => simp only [high,hiStep,go]; split <;> omega
lemma lo_le_hi (A : Row) (x : ℤ) : loStep A x≤hiStep A x := by
 cases h : A x <;> simp [loStep,hiStep,go,h]
lemma low_le_high (A : Medium) (s t : ℕ) (l r : ℤ) (h : l≤r) :
 low A s l t≤high A s r t := by
 induction t with
 | zero => exact h
 | succ t ih => exact ((lo_mono _ ih).trans (lo_le_hi _ _))
def gap (ω : Omega) (s t : ℕ) (l r : ℤ) : ℕ :=
 (high (env ω) s r t-low (env ω) s l t).toNat
lemma gap_meas (s t : ℕ) (l r : ℤ) : Measurable (fun ω=>gap ω s t l r) :=
 (measurable_of_countable Int.toNat).comp ((hi_meas s t r).sub (lo_meas s t l))
lemma gap_dep (s t : ℕ) (l r : ℤ) :
 depends (Finset.Ico s (s+t)) (fun ω=>gap ω s t l r) := by
 intro ω ψ h
 have A := lo_dep s t l ω ψ h
 have B := hi_dep s t r ω ψ h
 change low (env ω) s l t=low (env ψ) s l t at A
 change high (env ω) s r t=high (env ψ) s r t at B
 simp [gap,A,B]
lemma gap_range (ω : Omega) (s t j : ℕ) :
 gap ω s t 0 (j:ℤ) ≤ j+t := by
 have h1 := (low_range (env ω) s t 0).1
 have h2 := (high_range (env ω) s t j).2
 unfold gap; omega
def GE (s t : ℕ) (l r : ℤ) (n : ℕ) : Set Omega := {ω|gap ω s t l r=n}
noncomputable def GP (p : Params) (t j n : ℕ) := P p (GE 0 t 0 j n)
lemma GE_meas (s t : ℕ) (l r : ℤ) (n : ℕ) : MeasurableSet (GE s t l r n) :=
 (gap_meas s t l r) (measurableSet_singleton n)
lemma GE_dep (s t : ℕ) (l r : ℤ) (n : ℕ) :
 depends (Finset.Ico s (s+t)) (fun ω=>decide (ω∈GE s t l r n)) := by
 intro ω ψ h
 have e := gap_dep s t l r ω ψ h
 change gap ω s t l r=gap ψ s t l r at e
 apply decide_eq_decide.mpr
 change gap ω s t l r=n ↔ gap ψ s t l r=n
 rw [e]
lemma GP_shift (p : Params) (s t : ℕ) (x : ℤ) (j n : ℕ) :
 P p (GE s t x (x+(j:ℤ)) n) = GP p t j n := by
 unfold GP
 rw [← P_shift p s x _ (GE_meas 0 t 0 j n)]
 congr 1; ext ω
 change (high (env ω) s (x+(j:ℤ)) t-low (env ω) s x t).toNat=n ↔
    (high (env (fun n k=>ω (s+n) (x+k))) 0 j t-low (env (fun n k=>ω (s+n) (x+k))) 0 0 t).toNat=n
 have hL := low_xshift ω s t x 0
 simp only [add_zero] at hL
 rw [high_xshift ω s t x j,hL]
 rw [show ∀ a b:ℤ, x+a-(x+b)=a-b by intros; ring]
lemma GP_zero (p : Params) (j n : ℕ) : GP p 0 j n = if j=n then 1 else 0 := by
 by_cases h : j=n <;> simp [GP,GE,gap,low,high,h,P_empty,P_univ]
lemma GP_support (p : Params) (t j n : ℕ) (hn : j+t<n) : GP p t j n=0 := by
 have e : GE 0 t 0 j n=∅ := by
   ext ω; simp [GE]; intro h; exact (not_le_of_gt hn) (h ▸ gap_range ω 0 t j)
 simp [GP,e,P_empty]
lemma GP_step0 (p : Params) (t n : ℕ) :
 GP p (t+1) 0 n=(1-p.d)*GP p t 0 n+p.d*GP p t 1 n := by
 let X : Omega→Env := fun ω=>(ω 0 0).1
 let E : Env→Set Omega := fun a=>GE 1 t (go 0 (a == Env.right)) (go 0 (!(a == Env.left))) n
 have eq : GP p (t+1) 0 n=P p {ω|ω∈E (X ω)} := by
   unfold GP; congr 1; ext ω
   simp [GE,E,X,gap,high_first,low_first,hiStep,loStep,env]
 rw [eq,P_cases p 1 t X Finset.univ (by fun_prop)
    (by intro ω ψ h; unfold X; rw [h 0 (by simp)]) (by simp) E
    (fun _=>GE_meas _ _ _ _ _) (fun _=>GE_dep _ _ _ _ _)]
 have hm (e : Env) : P p {ω|X ω=e}=ew p e := by
   change P p ((fun ω : Omega=>ω 0 0) ⁻¹' {c:Cell|c.1=e})=_
   rw [P_one_cell p 0 0 _ (cell_exists_meas _),cell_env]
 simp only [hm,sum_env,ew]
 have hL : P p (E Env.left)=GP p t 0 n := by simpa [E,go] using GP_shift p 1 t 0 0 n
 have hR : P p (E Env.right)=GP p t 0 n := by simpa [E,go] using GP_shift p 1 t 1 0 n
 have hB : P p (E Env.both)=GP p t 1 n := by simpa [E,go] using GP_shift p 1 t 0 1 n
 rw [hL,hR,hB]; ring
lemma GP_steppos (p : Params) (t j n : ℕ) (hj : 0<j) :
 GP p (t+1) j n=u p*GP p t (j+1) n+v p*GP p t (j-1) n+w p*GP p t j n := by
 let X : Omega→Env×Env := fun ω=>((ω 0 0).1,(ω 0 j).1)
 let E : Env×Env→Set Omega := fun ab=>GE 1 t (go 0 (ab.1 == Env.right)) (go j (!(ab.2 == Env.left))) n
 have hj' : (0:ℤ)≠(j:ℤ) := by omega
 have eq : GP p (t+1) j n=P p {ω|ω∈E (X ω)} := by
   unfold GP; congr 1; ext ω
   simp [GE,E,X,gap,high_first,low_first,hiStep,loStep,env]
 rw [eq,P_cases p 1 t X Finset.univ (by fun_prop)
    (by intro ω ψ h; unfold X; rw [h 0 (by simp)]) (by simp) E
    (fun _=>GE_meas _ _ _ _ _) (fun _=>GE_dep _ _ _ _ _)]
 have hm (ab : Env×Env) : P p {ω|X ω=ab}=ew p ab.1*ew p ab.2 := by
   rcases ab with ⟨e,f⟩
   simp only [X,Prod.mk.injEq]
   have h := P_two_cells p 0 hj' {c:Cell|c.1=e} {c:Cell|c.1=f} (cell_exists_meas _) (cell_exists_meas _)
   rw [cell_env,cell_env] at h
   exact h
 simp only [hm,Fintype.sum_prod_type,sum_env,ew]
 have h00 : P p (GE 1 t 0 (j:ℤ) n)=GP p t j n := by simpa using GP_shift p 1 t 0 j n
 have h01 : P p (GE 1 t 0 ((j:ℤ)+1) n)=GP p t (j+1) n := by simpa using GP_shift p 1 t 0 (j+1) n
 have h10 : P p (GE 1 t 1 (j:ℤ) n)=GP p t (j-1) n := by
   have h := GP_shift p 1 t 1 (j-1) n
   rw [Nat.cast_sub (by omega : 1≤j)] at h
   simpa [show 1+((j:ℤ)-1)=j by ring] using h
 have h11 : P p (GE 1 t 1 ((j:ℤ)+1) n)=GP p t j n := by
   simpa [add_comm] using GP_shift p 1 t 1 j n
 simp only [E,go,beq_self_eq_true,env_LR,env_BR,env_RL,env_BL,reduceCtorEq,if_true,if_false,Bool.not_true,Bool.not_false,
    zero_add,add_zero,h00,h01,h10,h11]
 unfold u v w a; ring
end DK
