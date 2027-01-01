import Trim
import Mathlib.Algebra.Order.Archimedean.Real.Basic
open scoped BigOperators
namespace Poz
noncomputable section
local instance propDecWait (p:Prop) : Decidable p := Classical.propDecidable p
variable {A:Type*} [DecidableEq A] [Fintype A]

/-- Expected number of further symbols up to the smaller of first completion
and a finite time horizon; this is the exact finite iid recursion. -/
def cutWait (π:A→ℝ) {m:Model A} : ℕ→History m→ℝ
  | 0,_ => 0
  | n+1,w => if m.live w.val then 1+∑ a,π a*cutWait π n (next w a) else 0

def expectedWait (π:A→ℝ) {m:Model A} (w:History m) : ℝ :=
  sSup (Set.range (fun n=>cutWait π n w))

lemma cutWait_terminal (π:A→ℝ) {m:Model A} (w:History m) (h:¬m.live w.val) (n:ℕ) :
    cutWait π n w=0 := by cases n <;> simp [cutWait,h]
lemma cutWait_nonneg {π:A→ℝ} (hp:∀ a,0≤π a) {m:Model A} (n:ℕ) (w:History m) :
    0≤cutWait π n w := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    rw [cutWait]
    split
    · have h:0≤∑ a,π a*cutWait π n (next w a):=Finset.sum_nonneg fun a ha=>mul_nonneg (hp a) (ih _)
      linarith
    · exact le_rfl
lemma cutWait_step {π:A→ℝ} (hp:∀ a,0≤π a) {m:Model A} (n:ℕ) (w:History m) :
    cutWait π n w≤cutWait π (n+1) w := by
  induction n generalizing w with
  | zero => exact cutWait_nonneg hp _ _
  | succ n ih =>
    by_cases h:m.live w.val
    · rw [cutWait,cutWait,if_pos h,if_pos h]
      exact add_le_add le_rfl (Finset.sum_le_sum fun a ha=>mul_le_mul_of_nonneg_left (ih _) (hp a))
    · rw [cutWait_terminal π w h,cutWait_terminal π w h]
lemma cutWait_mono {π:A→ℝ} (hp:∀ a,0≤π a) {m:Model A} (w:History m) :
    Monotone (fun n=>cutWait π n w) := monotone_nat_of_le_succ (fun n=>cutWait_step hp n w)
lemma cutWait_trim (π:A→ℝ) {m:Model A} (n:ℕ) (w:History m) :
    cutWait π n w=cutWait π n (trimHistory w) := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    by_cases h:m.live w.val
    · have h':m.live (trimHistory w).val:=(trimWord_live_iff w.property).mpr h
      rw [cutWait,cutWait,if_pos h,if_pos h']
      congr 1
      apply Finset.sum_congr rfl
      intro a ha
      rw [ih (next w a),ih (next (trimHistory w) a),trimHistory_next]
    · have h':¬m.live (trimHistory w).val:=fun hl=>h ((trimWord_live_iff w.property).mp hl)
      rw [cutWait_terminal π w h,cutWait_terminal π (trimHistory w) h']
lemma expectedWait_trim (π:A→ℝ) {m:Model A} (w:History m) : expectedWait π w=expectedWait π (trimHistory w) := by
  exact congrArg (fun f:ℕ→ℝ=>sSup (Set.range f)) (funext fun n=>cutWait_trim π n w)

lemma history_terminal_exists (m:Model A) : ∃ w:History m,¬m.live w.val := by
  apply history_reach m (fun _=>∃ w:History m,¬m.live w.val) ?_ ?_ (emptyHistory m)
  · intro w hw; exact ⟨w,hw⟩
  · intro w hw ⟨a,ha⟩; exact ha

/-- Any nonnegative Bellman solution bounds every finite-horizon wait. -/
lemma cutWait_bound {π:A→ℝ} (hp:∀ a,0≤π a) {m:Model A} (H:History m→ℝ)
    (Hnon:∀ w,0≤H w) (Hterm:∀ w,¬m.live w.val→H w=0)
    (Hlive:∀ w,m.live w.val→H w=1+∑ a,π a*H (next w a)) (n:ℕ) (w:History m) :
    cutWait π n w≤H w := by
  induction n generalizing w with
  | zero => exact Hnon w
  | succ n ih =>
    by_cases h:m.live w.val
    · rw [cutWait,if_pos h,Hlive w h]
      exact add_le_add le_rfl (Finset.sum_le_sum fun a ha=>mul_le_mul_of_nonneg_left (ih _) (hp a))
    · rw [cutWait_terminal π w h,Hterm w h]

/-- The expected wait is the supremum of finite-horizon expectations, and
satisfies the Bellman equations whenever a nonnegative finite bound exists. -/
theorem expectedWait_bellman {π:A→ℝ} (hp:∀ a,0<π a) (hone:∑ a,π a=1) {m:Model A}
    (H:History m→ℝ) (Hnon:∀ w,0≤H w) (Hterm:∀ w,¬m.live w.val→H w=0)
    (Hlive:∀ w,m.live w.val→H w=1+∑ a,π a*H (next w a)) :
    (∀ w:History m,¬m.live w.val→expectedWait π w=0) ∧
    ∀ w:History m,m.live w.val→expectedWait π w=1+∑ a,π a*expectedWait π (next w a) := by
  have B:∀ w:History m, BddAbove (Set.range (fun n=>cutWait π n w)):=
    fun w=>⟨H w,by rintro x ⟨n,rfl⟩; exact cutWait_bound (fun a=>(hp a).le) H Hnon Hterm Hlive n w⟩
  have leF:∀ n (w:History m),cutWait π n w≤expectedWait π w:=fun n w=>by unfold expectedWait; exact le_csSup (B w) (Set.mem_range_self n)
  have Fnon:∀ w:History m,0≤expectedWait π w:=fun w=>leF 0 w
  refine ⟨?_,?_⟩
  · intro w hw
    apply le_antisymm ?_ (Fnon w)
    apply csSup_le (Set.range_nonempty _)
    rintro z ⟨n,rfl⟩
    change cutWait π n w≤0
    rw [cutWait_terminal π w hw]
  · intro w hw
    apply le_antisymm
    · apply csSup_le (Set.range_nonempty _)
      rintro x ⟨n,rfl⟩
      change cutWait π n w≤_
      cases n with
      | zero => have h:=Finset.sum_nonneg (s:=Finset.univ) (fun a ha=>mul_nonneg (hp a).le (Fnon (next w a))); change 0≤_; linarith
      | succ n =>
        rw [cutWait,if_pos hw]
        exact add_le_add le_rfl (Finset.sum_le_sum fun a ha=>mul_le_mul_of_nonneg_left (leF n _) (hp a).le)
    · by_contra! hbad
      let ε:ℝ:=(1+∑ a,π a*expectedWait π (next w a)-expectedWait π w)/2
      have he:0<ε:=by dsimp [ε]; linarith
      have hN:∀ a:A,∃ n, expectedWait π (next w a)-ε<cutWait π n (next w a) := by
        intro a
        obtain ⟨x,⟨n,rfl⟩,hx⟩:=exists_lt_of_lt_csSup (Set.range_nonempty (fun n=>cutWait π n (next w a)))
          (show expectedWait π (next w a)-ε<expectedWait π (next w a) by linarith)
        exact ⟨n,hx⟩
      choose N hN using hN
      let k:=Finset.univ.sup N
      have hNk:∀ a:A,N a≤k:=fun a=>Finset.le_sup (f:=N) (Finset.mem_univ a)
      have hbound:∀ a, expectedWait π (next w a)-ε≤cutWait π k (next w a):=
        fun a=>(hN a).le.trans (cutWait_mono (fun b=>(hp b).le) _ (hNk a))
      have hs:=Finset.sum_le_sum (s:=Finset.univ) (fun a ha=>mul_le_mul_of_nonneg_left (hbound a) (hp a).le)
      simp only [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,hone,one_mul] at hs
      have Hk:=leF (k+1) w
      rw [cutWait,if_pos hw] at Hk
      dsimp [ε] at hs
      linarith

lemma finite_of_trim {m:Model A} (F:History m→ℝ) (h:∀ w,F w=F (trimHistory w)) : (Set.range F).Finite := by
  apply ((trim_finite (m:=m)).image F).subset
  rintro x ⟨w,rfl⟩
  exact ⟨trimHistory w,Set.mem_range_self w,(h w).symm⟩

/-- A nonnegative Bellman solution depending on the finite suffix state is
necessarily the exact (finite-horizon supremum) expected wait. -/
theorem expectedWait_eq_of_bellman {π:A→ℝ} (hp:∀ a,0<π a) (hone:∑ a,π a=1) {m:Model A}
    (H:History m→ℝ) (Hnon:∀ w,0≤H w) (Hterm:∀ w,¬m.live w.val→H w=0)
    (Hlive:∀ w,m.live w.val→H w=1+∑ a,π a*H (next w a))
    (Htrim:∀ w,H w=H (trimHistory w)) : ∀ w,expectedWait π w=H w := by
  let F:=fun w:History m=>expectedWait π w
  obtain ⟨Ft,Fl⟩:=expectedWait_bellman hp hone H Hnon Hterm Hlive
  let G:=fun w:History m=>H w-F w
  have Gt:∀ w,¬m.live w.val→G w=0:=by intro w h; simp [G,F,Hterm w h,Ft w h]
  have Gl:∀ w,m.live w.val→G w=∑ a,π a*G (next w a) := by
    intro w h
    dsimp [G,F]
    rw [Hlive w h,Fl w h,add_sub_add_left_eq_sub]
    simp only [mul_sub,Finset.sum_sub_distrib]
  have gt:∀ w,G w=G (trimHistory w):=fun w=>by dsimp [G,F]; rw [←Htrim w,←expectedWait_trim π w]
  have gf: (Set.range G).Finite:=finite_of_trim G gt
  have gn: (Set.range (fun w=>-G w)).Finite:=finite_of_trim _ (fun w=>by rw [←gt w])
  obtain ⟨z,hz⟩:=history_terminal_exists m
  have rc : ∀ P:History m→Prop,(∀ s,¬m.live s.val→P s)→
      (∀ s,¬¬m.live s.val→(∃ a,P (next s a))→P s)→∀ s,P s := by
    intro P h1 h2
    exact history_reach m P h1 (fun s hs h=>h2 s (not_not_intro hs) h)
  have up:=maxPrinciple π hp hone G gf ⟨z,Gt z hz⟩ next (fun w=>¬m.live w.val) Gt rc
    (fun s hs h=> (Gl s (not_not.mp hs)).le)
  have lo:=maxPrinciple π hp hone (fun w=>-G w) gn ⟨z,by rw [Gt z hz,neg_zero]⟩ next
    (fun w=>¬m.live w.val) (fun w h=>by rw [Gt w h,neg_zero]) rc
    (fun s hs h=>by rw [Gl s (not_not.mp hs)]; simp [mul_neg,Finset.sum_neg_distrib])
  intro w
  have H0:G w=0:=le_antisymm (up w) (by linarith [lo w])
  exact (sub_eq_zero.mp H0).symm
end
end Poz
