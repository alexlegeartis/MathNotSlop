import Supersol
import Moments
import WidthRec
import Joint
namespace DK
open Set MeasureTheory Finset
open scoped Classical
lemma W_telescope (p : Params) (t : ℕ) :
 W p t 1 = 1+p.d*F (D p) t 1 := by
 induction t with
 | zero => simp [W_one,count_init,F]
 | succ t ih => rw [W_step,ih]; simp only [F,sum_range_succ]; ring
lemma W_linear (p : Params) (t j : ℕ) :
 W p t (j+1) = W p t 1+(j:ℝ)*D p t 1 := by
 induction j with
 | zero => simp
 | succ j ih =>
   have h := W_inc p t (j+1) (by omega)
   rw [ih] at h
   push_cast; linarith
abbrev MidState := ℤ×ℤ×Bool
noncomputable def mid (T : ℕ) (ω : Omega) : MidState :=
 (low (env ω) 0 0 T,high (env ω) 0 0 T,decide ((run (env ω) (keep ω) 0 {0} T).Nonempty))
noncomputable def mids (T : ℕ) : Finset MidState :=
 ((Finset.Icc 0 (T:ℤ)).product ((Finset.Icc 0 (T:ℤ)).product Finset.univ)).filter (fun a=>a.1≤a.2.1)
lemma mid_range (T : ℕ) (ω : Omega) : mid T ω∈mids T := by
 have l := low_range (env ω) 0 T 0
 have r := high_range (env ω) 0 T 0
 have h := low_le_high (env ω) 0 T 0 0 le_rfl
 have l2 : low (env ω) 0 0 T≤(T:ℤ) := by simpa using l.2
 have r2 : high (env ω) 0 0 T≤(T:ℤ) := by simpa using r.2
 simp [mids,mid,l.1,l2,r.1,r2,h] <;> tauto
lemma mid_meas (T : ℕ) : Measurable (mid T) := by
 unfold mid
 exact (lo_meas 0 T 0).prodMk ((hi_meas 0 T 0).prodMk (measurable_event _ (survives_meas 0 T {0})))
lemma mid_dep (T : ℕ) : depends (range T) (mid T) := by
 intro ω ψ h
 have h' : ∀ i∈Finset.Ico 0 (0+T),ω i=ψ i := by simpa using h
 have h1 := lo_dep 0 T 0 ω ψ h'
 have h2 := hi_dep 0 T 0 ω ψ h'
 have h3 := survives_dep 0 T {0} ω ψ h'
 change low (env ω) 0 0 T=low (env ψ) 0 0 T at h1
 change high (env ω) 0 0 T=high (env ψ) 0 0 T at h2
 change decide ((run (env ω) (keep ω) 0 {0} T).Nonempty)=decide ((run (env ψ) (keep ψ) 0 {0} T).Nonempty) at h3
 simp [mid,h1,h2,h3]
noncomputable def mass (p : Params) (T : ℕ) (a : MidState) := P p {ω|mid T ω=a}
def ind (a : MidState) : ℝ := if a.2.2 then 1 else 0
def gsize (a : MidState) : ℕ := (a.2.1-a.1).toNat
lemma massI (p : Params) (T : ℕ) :
 ∑ a∈mids T,mass p T a*ind a = P p {ω|(run (env ω) (keep ω) 0 {0} T).Nonempty} := by
 unfold mass ind
 rw [joint_push p (mid T) (mids T) (mid_meas T) (mid_range T) (fun a=>a.2.2)
       (Finset.univ:Finset Bool) (by simp) (fun b : Bool=>if b then (1:ℝ) else 0)]
 rw [Fintype.sum_bool]
 simp [mid]
lemma massGap (p : Params) (T : ℕ) :
 ∑ a∈mids T,mass p T a*(gsize a:ℝ)^2=M2 p T 0 := by
 unfold mass
 have hB (a : MidState) (ha : a∈mids T) : gsize a∈range (T+1) := by
    have h := Finset.mem_filter.mp ha
    have l := Finset.mem_Icc.mp (Finset.mem_product.mp h.1).1
    have r := Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_product.mp h.1).2).1
    rw [Finset.mem_range]; unfold gsize; omega
 rw [joint_push p (mid T) (mids T) (mid_meas T) (mid_range T) gsize (range (T+1)) hB (fun n : ℕ=>(n:ℝ)^2)]
 unfold M2
 simp only [Nat.zero_add]
 apply sum_congr rfl; intro i hi
 change GP p T 0 i * (i:ℝ)^2=(i:ℝ)^2*GP p T 0 i
 ring
noncomputable def afterEvent (T : ℕ) (y : ℤ) (a : MidState) : Set Omega :=
 if a.2.2 then {ω|y∈MR false ω T T (Set.Icc a.1 a.2.1)} else ∅
lemma after_meas (T : ℕ) (y : ℤ) (a : MidState) : MeasurableSet (afterEvent T y a) := by
 unfold afterEvent; split <;> [apply MR_mem_meas;exact MeasurableSet.empty]
lemma after_dep (T : ℕ) (y : ℤ) (a : MidState) :
 depends (Finset.Ico T (T+T)) (fun ω=>decide (ω∈afterEvent T y a)) := by
 unfold afterEvent; split
 · exact MR_mem_dep _ _ _ _ _
 · intro ω ψ h; rfl
lemma mid_cover (T : ℕ) (y : ℤ) :
 {ω|y∈MR true ω 0 (T+T) ({0}:Set ℤ)} ⊆ {ω|ω∈afterEvent T y (mid T ω)} := by
 intro ω h
 change y∈run (env ω) (keep ω) 0 ({0}:Set ℤ) (T+T) at h
 rw [run_add,Nat.zero_add] at h
 have alive' : (run (env ω) (keep ω) 0 ({0}:Set ℤ) T).Nonempty := by
    by_contra! e
    rw [e,run_empty] at h; exact h
 have hsub := envelope_bounds (env ω) (keep ω) 0 T ({0}:Set ℤ) 0 0 (by simp)
 have h' := run_mono (env ω) (keep ω) alive T hsub (by simp [alive]) T h
 simp [afterEvent,mid,alive',MR,modeKeep]
 exact h'
lemma after_count (p : Params) (T : ℕ) (a : MidState) (ha : a∈mids T) :
 ∑ y∈cone ({0}:Finset ℤ) (T+T),P p (afterEvent T y a) =
 ind a*(W p T 1+(gsize a:ℝ)*D p T 1) := by
 have H : 0≤a.1 ∧ a.1≤(T:ℤ) ∧ 0≤a.2.1 ∧ a.2.1≤(T:ℤ) ∧ a.1≤a.2.1 := by
   have hh := Finset.mem_filter.mp ha
   have l := Finset.mem_Icc.mp (Finset.mem_product.mp hh.1).1
   have r := Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_product.mp hh.1).2).1
   exact ⟨l.1,l.2,r.1,r.2,hh.2⟩
 by_cases h : a.2.2=true
 · simp only [afterEvent,ind,h,if_true,one_mul]
   have e : (Finset.Icc 0 ((↑(gsize a+1):ℤ)-1)).map (translate a.1) = Finset.Icc a.1 a.2.1 := by
      ext z; simp only [mem_map,translate_apply,Finset.mem_Icc,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
      have g : (gsize a:ℤ)=a.2.1-a.1 := Int.toNat_of_nonneg (sub_nonneg.mpr H.2.2.2.2)
      rw [g]
      constructor
      · rintro ⟨x,hx,rfl⟩; omega
      · intro hx; exact ⟨z-a.1,by omega,by omega⟩
   have hB (ω : Omega) : MR false ω T T (↑(Finset.Icc a.1 a.2.1):Set ℤ)⊆
         (↑(cone ({0}:Finset ℤ) (T+T)):Set ℤ) := by
     intro z hz
     obtain ⟨x,hx,hl,hr⟩ := run_loc _ _ _ _ _ _ hz
     simp only [Finset.mem_coe,Finset.mem_Icc] at hx
     apply (mem_cone _ _ _).mpr
     exact ⟨0,by simp,by omega,by omega⟩
   rw [← W_linear p T (gsize a)]
   have hc := count_on p false T T (Finset.Icc a.1 a.2.1) _ hB
   simp only [Finset.coe_Icc] at hc
   exact hc.symm.trans (by rw [← e,count_shift] <;> rfl)
 · simp [afterEvent,ind,h,P_empty]

lemma two_slab (p : Params) (T : ℕ) :
 count p true 0 (T+T) {0} ≤
 ∑ a∈mids T,mass p T a*(ind a*(W p T 1+(gsize a:ℝ)*D p T 1)) := by
 unfold count
 simp only [Finset.coe_singleton]
 calc
   _ ≤ ∑ y∈cone ({0}:Finset ℤ) (T+T), P p {ω|ω∈afterEvent T y (mid T ω)} :=
      sum_le_sum fun y _=>P_mono p (mid_cover T y)
   _ = _ := by
      have eq (y : ℤ) := P_cases p T T (mid T) (mids T) (mid_meas T) (mid_dep T) (mid_range T) (afterEvent T y)
                   (after_meas T y) (after_dep T y)
      simp_rw [eq]
      rw [sum_comm]
      apply sum_congr rfl; intro a ha
      rw [← mul_sum,after_count p T a ha]; rfl
lemma first_moment_contract (p : Params) (H : ℕ) (hH : 1≤H)
 (hd : p.d=1/(16*(H:ℝ))) (hK : 100000000≤p.ε*(16*(H:ℝ))^2) :
 count p true 0 (2*(16*H)^2) {0} ≤ 1/2 := by
 let N : ℝ := 16*(H:ℝ)
 let T : ℕ := (16*H)^2
 have hHp : 0<(H:ℝ) := by exact_mod_cast (show 0<H by omega)
 have hN : 0<N := by dsimp [N]; positivity
 have hT : (T:ℝ)=N^2 := by simp [T,N]
 have hd' : p.d=1/N := hd
 have hW : W p T 1≤33 := by
   rw [W_telescope,hd']
   have h := width_life p H hH hd
   change F (D p) T 1≤32*N at h
   have h' := mul_le_mul_of_nonneg_left h (show 0≤1/N by positivity)
   rw [show 1/N*(32*N)=32 by field_simp] at h'
   linarith
 have hD : D p T 1≤32/N := by
   have h := width_small p H hH hd
   change D p T 1*(T:ℝ)≤32*N at h
   rw [hT] at h
   apply (le_div_iff₀ hN).mpr
   apply le_of_mul_le_mul_right _ hN
   nlinarith only [h]
 have hS : P p {ω|(run (env ω) (keep ω) 0 {0} T).Nonempty}≤33/100000000 := by
   have h := single_small p H hH hd
   change C p T 0*(T:ℝ)≤33/p.ε at h
   rw [hT] at h
   have h' := mul_le_mul_of_nonneg_left h p.he.le
   rw [show p.ε*(33/p.ε)=33 by field_simp [p.he.ne']] at h'
   have hh : C p T 0*100000000≤33 := by
     have hh' := mul_le_mul_of_nonneg_left hK (C_nn p T 0)
     dsimp only [N] at hh' h'
     nlinarith
   exact (single_bound p T).trans (by linarith)
 have hM : M2 p T 0≤2*N^2 := by
   have h := M2_bound p T 0
   rw [hd',hT] at h
   have hh : 1/N*N^2=N := by field_simp
   rw [hh] at h; norm_num at h; linarith
 have point (a : MidState) :
    ind a*(W p T 1+(gsize a:ℝ)*D p T 1) ≤
    ((gsize a:ℝ)^2/N^2)/8+2081*ind a := by
   by_cases ha : a.2.2=true
   · simp [ind,ha]
     have h1 := mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg (α:=ℝ) (gsize a))
     have h2 : (gsize a:ℝ)*(32/N) ≤ ((gsize a:ℝ)^2/N^2)/8 + 2048 := by
       apply (le_of_mul_le_mul_right _ (show 0<N^2 by positivity))
       have h3 : ((gsize a:ℝ)*(32/N))*N^2=32*(gsize a:ℝ)*N := by field_simp <;> ring
       have h4 : (((gsize a:ℝ)^2/N^2)/8+2048)*N^2 =
            (gsize a:ℝ)^2/8+2048*N^2 := by field_simp <;> ring
       rw [h3,h4]; nlinarith [sq_nonneg ((gsize a:ℝ)-128*N)]
     linarith
   · simp [ind,ha]; positivity
 rw [show 2*(16*H)^2=T+T by dsimp [T]; omega]
 calc
   _ ≤ ∑ a∈mids T,mass p T a*(ind a*(W p T 1+(gsize a:ℝ)*D p T 1)) := two_slab p T
   _ ≤ ∑ a∈mids T,mass p T a*(((gsize a:ℝ)^2/N^2)/8+2081*ind a) := by
      apply sum_le_sum; intro a ha
      exact mul_le_mul_of_nonneg_left (point a) (P_nn _ _)
   _ = M2 p T 0/N^2/8+2081*P p {ω|(run (env ω) (keep ω) 0 {0} T).Nonempty} := by
      rw [← massGap p T, ← massI p T, Finset.sum_div, Finset.sum_div, Finset.mul_sum,
          ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro a _; ring
   _ ≤ 1/2 := by
      have h := div_le_div_of_nonneg_right hM (show 0≤N^2 by positivity)
      rw [show 2*N^2/N^2=2 by field_simp] at h
      linarith
end DK
