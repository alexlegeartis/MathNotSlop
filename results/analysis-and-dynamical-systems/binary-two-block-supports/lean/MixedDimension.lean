import DimensionBasic
open Set Function Cardinal
open scoped BigOperators
namespace BinaryTwoBlock

theorem run_count_false (k : ℕ) : (run k).count false=0 := by
  induction k with
  | zero=>rfl
  | succ k ih=>change (true::run k).count false=0; simpa using ih

theorem word_first_zero (w : Word) :
    w=run w.length ∨ ∃ k : ℕ,∃ v : Word,w=run k++[false]++v := by
  induction w with
  | nil=>exact Or.inl rfl
  | cons b w ih=>
    cases b
    · exact Or.inr ⟨0,w,rfl⟩
    · rcases ih with h|⟨k,v,h⟩
      · exact Or.inl (by rw [h]; simp [run,List.replicate_succ])
      · exact Or.inr ⟨k+1,v,by rw [h]; rfl⟩

theorem run_eval_separates (P : Law) (f : V P)
    (h : ∀ i : ℕ,eval P (run i) f=0) : f=0 := by
  have hh (n : ℕ) : ∀ w : Word,w.count false=n→eval P w f=0 := by
    induction n using Nat.strong_induction_on with
    | h n ih=>
      intro w hw
      rcases word_first_zero w with he|⟨k,v,he⟩
      · rw [he]; exact h _
      · rw [he] at hw ⊢
        have hcnt : v.count false+1=n := by simpa [run_count_false,add_comm] using hw
        have hv : eval P v f=0 := ih _ (by omega) v rfl
        have hv' : eval P (run k++[true]++v) f=0 :=
          ih (v.count false) (by omega) _ (by simp [run_count_false])
        have hg := residual_gap P f (run k) v
        rw [hv,hv',mul_zero,add_zero] at hg
        exact hg
  apply Subtype.ext
  funext w
  exact hh _ w rfl

theorem run_eval_eq {P : Law} {f g : V P}
    (h : ∀ i : ℕ,eval P (run i) f=eval P (run i) g) : f=g := by
  apply sub_eq_zero.mp
  apply run_eval_separates P
  intro i
  rw [map_sub,h,sub_self]

theorem span_run_is_top (P : Law) :
    Submodule.span ℝ (range (fun n : ℕ=>gen P (run n)))=⊤ := by
  let S := Submodule.span ℝ (range (fun n : ℕ=>gen P (run n)))
  have hy : initial P∈S := Submodule.subset_span (mem_range_self 0)
  have hA (f : V P) (hf : f∈S) : letter P true f∈S := by
    change f∈Submodule.span ℝ _ at hf
    induction hf using Submodule.span_induction with
    | mem f hf=>
      obtain ⟨n,rfl⟩ := hf
      rw [letter_gen]
      exact Submodule.subset_span (mem_range_self (n+1))
    | zero=>simp [S]
    | add f g hf hg h1 h2=>rw [map_add]; exact S.add_mem h1 h2
    | smul a f hf h=>rw [map_smul]; exact S.smul_mem a h
  have hB (f : V P) (hf : f∈S) : letter P false f∈S := by
    rw [eq_sub_of_add_eq (letter_sum P f)]
    exact S.sub_mem (S.smul_mem _ hy) (hA _ hf)
  apply spans_generators P S
  intro w
  induction w with
  | nil=>exact hy
  | cons b w ih=>
    rw [←letter_gen]
    cases b
    · exact hB _ ih
    · exact hA _ ih

theorem mixed_gap (P : Law) {a : ℕ} (hw : ShortestMissing (occurs P) (mixed a))
    {i j : ℕ} (hi : a ≤ i) (hj : a ≤ j) :
    r P (i+j+1)=r P i*r P j := by
  have he : run i++[false]++run j=run (i-a)++mixed a++run (j-a) := by
    unfold mixed
    have he1 : run i=run (i-a)++run a := by rw [←run_append,Nat.sub_add_cancel hi]
    have he2 : run j=run a++run (j-a) := by rw [←run_append,Nat.add_sub_of_le hj]
    conv_lhs=>rw [he1,he2]
    simp [List.append_assoc]
  have h0 : P.p (run i++[false]++run j)=0 := by
    rw [he]
    exact p_zero_extension P (shortest_zero P hw) _ _
  have hgap := P.gap (run i) (run j)
  rw [h0,zero_add] at hgap
  unfold r
  have he' : run i++[true]++run j=run (i+j+1) := by
    change run i++run 1++run j=_
    rw [←run_append,←run_append]
    congr 1; omega
  rwa [he'] at hgap

theorem mixed_tail (P : Law) {a : ℕ} (ha : 0<a)
    (hw : ShortestMissing (occurs P) (mixed a)) :
    ∃ t : ℝ,0<t ∧ (∀ n≥a,r P n=t^(n+1)) ∧ t^a<r P (a-1) := by
  have hA : 0<r P a := hw.2 _ (by rw [run_length,mixed_length]; omega)
  have hA' : 0<r P (a+1) := hw.2 _ (by rw [run_length,mixed_length]; omega)
  let t := r P (a+1)/r P a
  have ht : 0<t := div_pos hA' hA
  have hrec (n : ℕ) (hn : a≤n) : r P (n+1)=t*r P n := by
    have h1 := mixed_gap P hw (i:=n+1) (j:=a) (by omega) le_rfl
    have h2 := mixed_gap P hw (i:=n) (j:=a+1) hn (Nat.le_succ _)
    rw [show n+1+a+1=n+(a+1)+1 by omega] at h1
    unfold t
    field_simp [hA.ne']
    linarith
  have hpow (k : ℕ) : r P (a+k)=r P a*t^k := by
    induction k with
    | zero=>simp
    | succ k ih=>
      rw [show a+(k+1)=a+k+1 by omega,hrec _ (by omega),ih,pow_succ]
      ring
  have hh := mixed_gap P hw (i:=a) (j:=a) le_rfl le_rfl
  rw [show a+a+1=a+(a+1) by omega,hpow] at hh
  have haeq : r P a=t^(a+1) := by
    apply mul_left_cancel₀ hA.ne'
    linarith only [hh]
  have htail (n : ℕ) (hn : a≤n) : r P n=t^(n+1) := by
    rw [←Nat.add_sub_of_le hn,hpow,haeq,←pow_add]
    congr 1; omega
  refine ⟨t,ht,htail,?_⟩
  have hgap := P.gap (run (a-1)) (run a)
  have hpos : 0<P.p (run (a-1)++[false]++run a) := hw.2 _ (by simp [run,mixed_length]; omega)
  have he : run (a-1)++[true]++run a=run (2*a) := by
    change run (a-1)++run 1++run a=_
    rw [←run_append,←run_append]
    congr 1; omega
  rw [he] at hgap
  change P.p (run (a-1)++[false]++run a)+r P (2*a)=r P (a-1)*r P a at hgap
  rw [htail _ (by omega),haeq] at hgap
  have hprod : t^a*t^(a+1)=t^(2*a+1) := by rw [←pow_add]; congr 1; omega
  have hlt : t^a*t^(a+1)<r P (a-1)*t^(a+1) := by rw [hprod]; linarith
  by_contra! hcontra
  exact (not_lt_of_ge (mul_le_mul_of_nonneg_right hcontra (pow_pos ht _).le)) hlt

theorem run_gen_tail (P : Law) {a : ℕ} {t : ℝ} (ht : ∀ n≥a,r P n=t^(n+1))
    (j : ℕ) (hj : a≤j) :
    gen P (run j)=t^(j-a) • gen P (run a) := by
  apply run_eval_eq
  intro i
  rw [map_smul,smul_eq_mul,eval_gen,eval_gen,←run_append,←run_append]
  change r P (i+j)=t^(j-a)*r P (i+a)
  rw [ht _ (by omega),ht _ (by omega),←pow_add]
  congr 1; omega

theorem mixed_dimension (P : Law) {a : ℕ} (ha : 0<a)
    (hw : ShortestMissing (occurs P) (mixed a)) : MinDim P (a+1) := by
  letI : Module.Finite ℝ (V P) := finite_of_forbidden P (shortest_zero P hw)
  obtain ⟨t,ht,htail,hedge⟩ := mixed_tail P ha hw
  let cols : Fin (a+1)→V P := fun i=>gen P (run i.val)
  have hu : Module.finrank ℝ (V P)≤a+1 := by
    have hS : Submodule.span ℝ (range cols)=⊤ := by
      rw [←span_run_is_top P]
      apply le_antisymm
      · exact Submodule.span_mono (by rintro x ⟨i,rfl⟩; exact ⟨i.val,rfl⟩)
      · apply Submodule.span_le.mpr
        rintro x ⟨j,rfl⟩
        by_cases h : j≤a
        · exact Submodule.subset_span (mem_range_self (⟨j,by omega⟩ : Fin (a+1)))
        · change gen P (run j)∈Submodule.span ℝ (range cols)
          rw [run_gen_tail P htail j (by omega)]
          exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self (⟨a,by omega⟩ : Fin (a+1))))
    simpa using finrank_le_of_span_eq_top hS
  -- Subtract the geometric tail, placing its nonzero column first.
  let v : Fin (a+1)→V P := fun i=>
    if i.val=0 then gen P (run a)
    else t^(a+1) • gen P (run (i.val-1))-t^i.val • gen P (run a)
  let ell : ℕ→V P→ₗ[ℝ]ℝ := fun i=>eval P (run i)
  have heval (j : Fin (a+1)) (k : ℕ) (hj : j.val≠0) :
      ell k (v j)=t^(a+1)*r P (k+(j.val-1))-t^j.val*r P (k+a) := by
    unfold ell v
    rw [if_neg hj,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,eval_gen,eval_gen,←run_append,←run_append]
    rfl
  have hli : LinearIndependent ℝ v := by
    apply antidiagonal_indep v ell
    · intro i
      by_cases h0 : i.val=0
      · unfold v ell
        rw [if_pos h0,h0,eval_gen,←run_append]
        change r P (a+1-1-0+a)≠0
        rw [htail _ (by omega)]
        exact ne_of_gt (pow_pos ht _)
      · rw [heval _ _ h0]
        have he : a+1-1-i.val+(i.val-1)=a-1 := by omega
        rw [he,htail (a+1-1-i.val+a) (by omega)]
        -- The geometric tail contribution equals t^(a+1)*t^a.
        have hprod : t^i.val*t^(a+1-1-i.val+a+1)=t^(a+1)*t^a := by
          rw [←pow_add,←pow_add]; congr 1; omega
        rw [hprod]
        exact ne_of_gt (sub_pos.mpr (mul_lt_mul_of_pos_left hedge (pow_pos ht _)))
    · intro i j hij
      have hj : j.val≠0 := by omega
      rw [heval _ _ hj,htail (a+1-1-i.val+(j.val-1)) (by omega),htail (a+1-1-i.val+a) (by omega)]
      have heq : t^(a+1)*t^(a+1-1-i.val+(j.val-1)+1)=t^j.val*t^(a+1-1-i.val+a+1) := by
        rw [←pow_add,←pow_add]; congr 1; omega
      rw [heq,sub_self]
  have hlo : a+1≤Module.finrank ℝ (V P) := by simpa using hli.fintype_card_le_finrank
  rw [←le_antisymm hu hlo]
  exact canonical_minimal P

#print axioms mixed_tail
#print axioms mixed_dimension
end BinaryTwoBlock
