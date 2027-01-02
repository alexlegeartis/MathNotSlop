import Average
import Greedy
import Tail
namespace Water
open Finset Filter Set
open scoped Topology
noncomputable def mark (n : ℕ) : Bool := @decide (WaterGreedy.forced (n+1)) (Classical.propDecidable _)
theorem mark_iff (n : ℕ) : mark n=true ↔ WaterGreedy.forced (n+1) := by unfold mark; simp
def K (mark : ℕ→Bool) : ℕ→ℕ
  | 0=>0
  | n+1=>K mark n+if mark n then 1 else 0
def stat (mark : ℕ→Bool) (a : ℕ) : ℕ→ℕ→ℕ
  | 0,_=>0
  | n+1,q=>stat mark a n (q/2)+if mark n ∧ q%2=a then 1 else 0
theorem stat_child (mark : ℕ→Bool) (a n q d : ℕ) (hd : d<2) :
    stat mark a (n+1) (2*q+d)=stat mark a n q+if mark n ∧ d=a then 1 else 0 := by
  rw [stat,show (2*q+d)/2=q by omega,show (2*q+d)%2=d by omega]
theorem stat_zero_child (mark : ℕ→Bool) (a n q : ℕ) :
    stat mark a (n+1) (2*q)=stat mark a n q+if mark n ∧ 0=a then 1 else 0 := by
  simpa only [add_zero] using stat_child mark a n q 0 (by decide)
theorem stat_sum (mark : ℕ→Bool) (n q : ℕ) : stat mark 0 n q+stat mark 1 n q=K mark n := by
  induction n generalizing q with
  | zero=>rfl
  | succ n ih=>
    rw [stat,stat,K]
    have he := ih (q/2)
    have h : q%2<2 := Nat.mod_lt _ (by decide)
    by_cases hm : mark n=true
    · have hq : q%2=0 ∨ q%2=1 := by omega
      rcases hq with hq|hq <;> simp [hm,hq] <;> omega
    · simp [hm]; omega
theorem Kmono (mark : ℕ→Bool) : Monotone (K mark) :=
  monotone_nat_of_le_succ (by intro n; rw [K]; omega)
theorem K_diverge : Tendsto (K mark) atTop atTop := by
  have h : ∀ m : ℕ, m≤K mark (2^(m^2)) := by
    intro m
    induction m with
    | zero=>omega
    | succ m ih=>
      have he : 0<2^((m+1)^2) := by positivity
      have hF : mark (2^((m+1)^2)-1)=true := (mark_iff _).mpr ⟨m+1,by omega,by omega⟩
      have hh : 2^(m^2)<2^((m+1)^2) :=
        pow_lt_pow_right₀ (by decide : (1:ℕ)<2) (by nlinarith)
      have H := Kmono mark (show 2^(m^2)≤2^((m+1)^2)-1 by omega)
      have E : K mark (2^((m+1)^2))=K mark (2^((m+1)^2)-1)+1 := by
        conv_lhs => rw [show 2^((m+1)^2)=(2^((m+1)^2)-1)+1 by omega]
        simp [K,hF]
      rw [E]; omega
  apply tendsto_atTop.mpr
  intro m
  filter_upwards [eventually_ge_atTop (2^(m^2))] with n hn
  exact (h m).trans (Kmono mark hn)
noncomputable def biasedBase : ℝ := 3/4+WaterTail.z^8/4
noncomputable def uniformBase : ℝ := (1+WaterTail.z^8)/2
noncomputable def cB : ℝ := biasedBase/WaterTail.z^3
noncomputable def cU : ℝ := uniformBase/WaterTail.z^5
lemma cB_bounds : 0≤cB ∧ cB<1 := by norm_num [cB,biasedBase,WaterTail.z]
lemma cU_bounds : 0≤cU ∧ cU<1 := by norm_num [cU,uniformBase,WaterTail.z]
theorem moment (b : ℕ→Bool) (a : Bool) (A : ℝ)
    (hA : ∀ n, mark n=true →
      (((M b n-1:ℕ):ℝ)*(if a then 1 else WaterTail.z^8)+(if a then WaterTail.z^8 else 1))/(M b n:ℝ)=A) (n : ℕ) :
    avg b n (fun q=>WaterTail.z^(8*stat mark (if a then 1 else 0) n q))=A^(K mark n) := by
  induction n with
  | zero=>simp [avg,P,lo,node,stat,K]
  | succ n ih=>
    rw [avg_refine,K]
    by_cases h : mark n=true
    · simp only [h,if_true,pow_succ]
      have E : (fun q=> (((M b n-1:ℕ):ℝ)*WaterTail.z^(8*stat mark (if a then 1 else 0) (n+1) (2*q))+
            WaterTail.z^(8*stat mark (if a then 1 else 0) (n+1) (2*q+1)))/(M b n:ℝ)) =
          fun q=> A*WaterTail.z^(8*stat mark (if a then 1 else 0) n q) := by
        funext q
        rw [stat_zero_child mark _ n q,stat_child mark _ n q 1 (by decide)]
        rw [←hA n h]
        cases a <;> simp [h,Nat.mul_add,pow_add] <;> ring
      rw [E,avg_smul,ih,mul_comm]
    · have h' : mark n=false := by cases e:mark n <;> simp_all
      have E : (fun q=> (((M b n-1:ℕ):ℝ)*WaterTail.z^(8*stat mark (if a then 1 else 0) (n+1) (2*q))+
            WaterTail.z^(8*stat mark (if a then 1 else 0) (n+1) (2*q+1)))/(M b n:ℝ)) =
          fun q=>WaterTail.z^(8*stat mark (if a then 1 else 0) n q) := by
        funext q
        rw [stat_zero_child mark _ n q,stat_child mark _ n q 1 (by decide)]
        simp only [h',Bool.false_eq_true,false_and,if_false,add_zero]
        have hm:=M_pos b n
        have H : ((M b n-1:ℕ):ℝ)+1=(M b n:ℝ) := by exact_mod_cast Nat.sub_add_cancel hm
        have E : ((M b n-1:ℕ):ℝ)*WaterTail.z^(8*stat mark (if a then 1 else 0) n q)+WaterTail.z^(8*stat mark (if a then 1 else 0) n q) = (M b n:ℝ)*WaterTail.z^(8*stat mark (if a then 1 else 0) n q) := by
          linear_combination H*WaterTail.z^(8*stat mark (if a then 1 else 0) n q)
        rw [E,mul_div_cancel_left₀ _ (by exact_mod_cast hm.ne')]
      simp [E,ih,h']
theorem biased_moment (b : ℕ→Bool) (hb : ∀ n, mark n=true → b n=true) (n : ℕ) :
    avg b n (fun q=>WaterTail.z^(8*stat mark 1 n q))=biasedBase^(K mark n) := by
  apply moment b true biasedBase _ n
  intro i hi; norm_num [M,hb i hi,biasedBase]; ring
theorem uniform_moment (n : ℕ) :
    avg uniform n (fun q=>WaterTail.z^(8*stat mark 0 n q))=uniformBase^(K mark n) := by
  apply moment uniform false uniformBase _ n
  intro i hi; norm_num [M,uniform,uniformBase]; ring
end Water
