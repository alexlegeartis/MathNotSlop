module
public import Link
public import GraphFinite
@[expose] public section
open Finset Set
namespace DH
noncomputable def oldSegments (n : ℕ) : Finset Segment :=
  ((finite_segments_le n).subset (by intro s h; exact Nat.le_of_lt h : {s : Segment | s.stage<n} ⊆ _)).toFinset
theorem oldSegments_mem (n : ℕ) (s : Segment) : s∈oldSegments n ↔ s.stage<n := by simp [oldSegments]
namespace Run
variable {L : Segment→ℕ} {lam : ℝ} (R : Run L lam)
noncomputable def oldRaw (n : ℕ) : ℝ := ∑ s∈oldSegments n,R.raw s
theorem raw_nonneg (s : Segment) : 0≤R.raw s := R.prefixWeight_nonneg _ _
theorem oldRaw_nonneg (n : ℕ) : 0≤R.oldRaw n := Finset.sum_nonneg fun s _=>R.raw_nonneg s
theorem raw_le_old {s : Segment} {n : ℕ} (h : s.stage<n) : R.raw s≤R.oldRaw n :=
  Finset.single_le_sum (f:=R.raw) (fun s _=>R.raw_nonneg s) ((oldSegments_mem _ _).mpr h)

theorem time_step_abs (s : Segment) {j : ℕ} (hj : j<L s) :
    |R.time (atP L s (j+1))-R.time (atP L s j)|≤R.wAt s j := by
  have hf := R.local_forward_bound s hj
  have hb := R.local_backward_bound s hj
  rw [abs_le]
  have hdiv (c : Bool) : R.wAt s j/rate lam c≤R.wAt s j := by
    exact div_le_self (R.wAt_nonneg s j) (rate_bounds R.rate_ge c).1
  constructor
  · linarith [hdiv (R.color (atP L s (j+1)))]
  · linarith [hdiv (R.color (atP L s j))]

theorem time_path_abs (s : Segment) : ∀ k≤L s,
    |R.time (atP L s k)-R.time (atP L s 0)|≤R.prefixWeight s k := by
  intro k
  induction k with
  | zero => intro hk; simp [prefixWeight]
  | succ k ih =>
    intro hk
    have hh := ih (by omega)
    have hstep := R.time_step_abs s (show k<L s by omega)
    rw [R.prefixWeight_succ s k]
    calc
      _ = |(R.time (atP L s (k+1))-R.time (atP L s k))+
        (R.time (atP L s k)-R.time (atP L s 0))| := by congr 1; ring
      _ ≤ _ := (abs_add_le ..).trans (add_le_add hstep hh) |>.trans_eq (add_comm _ _)

theorem term_time_abs (hL : ∀ s,2≤L s) (n : ℕ) :
    ∀ k≤n,∀ i (hi : i≤active k),
      |R.time (.inl (term k i hi))-R.time (.inl (mainTerm 0))|≤(k:ℝ)*R.oldRaw n := by
  intro k
  induction k with
  | zero =>
    intro hk i hi
    have he : i=0 := by rw [active_zero] at hi; omega
    subst i
    simp [mainTerm]
  | succ k ih =>
    intro hk i hi
    let s : Segment:=.vertical k i hi
    have hparent := ih (by omega) (parentIndex k i) (parentIndex_le k i)
    have hpath := R.time_path_abs s (L s) le_rfl
    rw [atP_last hL,atP_zero] at hpath
    have hpath' : |R.time (.inl (term (k+1) i hi))-R.time (.inl (term k (parentIndex k i) (parentIndex_le k i)))|≤R.oldRaw n :=
      hpath.trans (R.raw_le_old (s:=s) (by change k<n; omega))
    have htri := abs_add_le (R.time (.inl (term (k+1) i hi))-R.time (.inl (term k (parentIndex k i) (parentIndex_le k i))))
        (R.time (.inl (term k (parentIndex k i) (parentIndex_le k i)))-R.time (.inl (mainTerm 0)))
    rw [show (R.time (.inl (term (k+1) i hi))-R.time (.inl (term k (parentIndex k i) (parentIndex_le k i))))+
        (R.time (.inl (term k (parentIndex k i) (parentIndex_le k i)))-R.time (.inl (mainTerm 0)))=
          R.time (.inl (term (k+1) i hi))-R.time (.inl (mainTerm 0)) by ring] at htri
    rw [Nat.cast_succ]
    linarith

theorem vertex_time_abs (hL : ∀ s,2≤L s) (n : ℕ) {v : Vertex L} (hv : v.level≤n) :
    |R.time v-R.time (.inl (mainTerm 0))|≤((n:ℝ)+1)*R.oldRaw n := by
  cases v with
  | inl t =>
    have hh := R.term_time_abs hL n t.val.1 hv t.val.2 t.property
    apply hh.trans
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show t.val.1≤n+1 by exact hv.trans (Nat.le_succ _))) (R.oldRaw_nonneg _)
  | inr p =>
    let s:=p.val.1
    have hs : s.stage<n := by change s.stage+1≤n at hv; omega
    have hstart : s.start.val.1≤n := by
      have hh := (point_level (L:=L) s 0 (Nat.zero_le _)).2
      rw [point_zero] at hh
      exact hh.trans (Nat.succ_le_of_lt hs)
    have hp := R.time_path_abs s p.val.2 p.property.2.le
    rw [atP_eq _ p.property.2.le,point_inner _ _ p.property.1 p.property.2,atP_zero] at hp
    have hpath : |R.time (.inr p)-R.time (.inl s.start)|≤R.oldRaw n :=
      hp.trans ((R.prefixWeight_mono s p.property.2.le).trans (R.raw_le_old hs))
    have ht := R.term_time_abs hL n s.start.val.1 hstart s.start.val.2 s.start.property
    have ht' : |R.time (.inl s.start)-R.time (.inl (mainTerm 0))|≤(n:ℝ)*R.oldRaw n := ht.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hstart) (R.oldRaw_nonneg n))
    have htri := abs_add_le (R.time (.inr p)-R.time (.inl s.start))
      (R.time (.inl s.start)-R.time (.inl (mainTerm 0)))
    rw [show (R.time (.inr p)-R.time (.inl s.start))+
      (R.time (.inl s.start)-R.time (.inl (mainTerm 0)))=
        R.time (.inr p)-R.time (.inl (mainTerm 0)) by ring] at htri
    linarith

theorem old_time_bound (hL : ∀ s,2≤L s) {N n : ℕ} (hN : R.SeedBefore N) (hn : N≤n) :
    ∀ v : Vertex L,v.level≤n→R.time v≤2*((n:ℝ)+1)*R.oldRaw n := by
  obtain ⟨v,hv⟩ := R.seed_exists
  have hlev : v.level≤n := by
    by_contra! h
    exact hv (hN _ (hn.trans_lt h))
  obtain ⟨c,hc⟩ : ∃ c,R.seed v=some c := by cases he:R.seed v <;> simp_all
  have hz := (R.seed_time v c hc).1
  have hroot := R.vertex_time_abs hL n hlev
  rw [hz,zero_sub,abs_neg,abs_of_nonneg (R.nonneg _)] at hroot
  intro w hw
  have ht := le_of_abs_le (R.vertex_time_abs hL n hw)
  linarith

#print axioms DH.Run.old_time_bound
end Run
end DH
