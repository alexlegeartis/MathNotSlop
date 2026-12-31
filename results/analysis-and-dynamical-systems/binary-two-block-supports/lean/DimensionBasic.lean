import Residual
import GraphBasic
open Set Function Cardinal
open scoped BigOperators
namespace BinaryTwoBlock

-- Finite real coordinate spaces; linear forms are row vectors and endomorphisms
-- are real matrices via the standard basis of Fin d → ℝ.
structure Rep (P : Law) (d : ℕ) where
  y : Fin d→ℝ
  phi : (Fin d→ℝ)→ₗ[ℝ]ℝ
  A : Bool→(Fin d→ℝ)→ₗ[ℝ](Fin d→ℝ)
  norm : phi y=1
  split : ∀ f,A false f+A true f=phi f • y
  value : ∀ w,phi (product A w y)=P.p w

def MinDim (P : Law) (d : ℕ) : Prop :=
  Nonempty (Rep P d) ∧ ∀ k,Nonempty (Rep P k)→d≤k

noncomputable def canonicalRep (P : Law) [Module.Finite ℝ (V P)] :
    Rep P (Module.finrank ℝ (V P)) := by
  let e := (Module.finBasis ℝ (V P)).equivFun
  let A : Bool→(Fin (Module.finrank ℝ (V P))→ℝ)→ₗ[ℝ](Fin (Module.finrank ℝ (V P))→ℝ) :=
    fun b=>e.toLinearMap.comp ((letter P b).comp e.symm.toLinearMap)
  have he (w : Word) (f : V P) : product A w (e f)=e (op P w f) := by
    induction w with
    | nil=>rfl
    | cons b w ih=>
      change A b (product A w (e f))=e (letter P b (op P w f))
      rw [ih]
      simp [A]
  refine ⟨e (initial P),(phi P).comp e.symm.toLinearMap,A,?_,?_,?_⟩
  · simp [phi_initial]
  · intro f
    change e (letter P false (e.symm f))+e (letter P true (e.symm f))=
      phi P (e.symm f) • e (initial P)
    rw [←map_add,letter_sum,map_smul]
  · intro w
    change phi P (e.symm (product A w (e (initial P))))=P.p w
    rw [he,e.symm_apply_apply,phi_op_initial]

def evalMap {P : Law} {d : ℕ} (rep : Rep P d) : (Fin d→ℝ)→ₗ[ℝ](Word→ℝ) where
  toFun f u := rep.phi (product rep.A u f)
  map_add' f g := by funext u; simp
  map_smul' c f := by funext u; simp

theorem canonical_space_le_range (P : Law) {d : ℕ} (rep : Rep P d) :
    space P≤(evalMap rep).range := by
  apply Submodule.span_le.mpr
  rintro f ⟨v,rfl⟩
  refine ⟨product rep.A v rep.y,?_⟩
  funext u
  change rep.phi (product rep.A u (product rep.A v rep.y))=P.p (u++v)
  rw [show product rep.A u (product rep.A v rep.y)=product rep.A (u++v) rep.y by rw [product_append]; rfl,rep.value]

theorem canonical_lower_bound (P : Law) {d : ℕ} (rep : Rep P d) :
    Module.finrank ℝ (V P)≤d := by
  calc
    _ ≤ Module.finrank ℝ (evalMap rep).range := Submodule.finrank_mono (canonical_space_le_range P rep)
    _ ≤ Module.finrank ℝ (Fin d→ℝ) := LinearMap.finrank_range_le _
    _ = d := by simp

theorem canonical_minimal (P : Law) [Module.Finite ℝ (V P)] :
    MinDim P (Module.finrank ℝ (V P)) :=
  ⟨⟨canonicalRep P⟩,fun d ⟨rep⟩=>canonical_lower_bound P rep⟩

theorem minDim_swap (P : Law) (d : ℕ) : MinDim (swapLaw P) d→MinDim P d := by
  have swapRep (Q : Law) (k : ℕ) (r : Rep Q k) : Rep (swapLaw Q) k := by
    let A : Bool→(Fin k→ℝ)→ₗ[ℝ](Fin k→ℝ) := fun b=>r.A (!b)
    have h (w : Word) : product A w=product r.A (swap w) := by
      induction w with
      | nil=>rfl
      | cons b w ih=>simp [A,ih]
    refine ⟨r.y,r.phi,A,r.norm,?_,?_⟩
    · intro f
      change r.A true f+r.A false f=_
      rw [add_comm,r.split]
    · intro w
      exact h w ▸ r.value (swap w)
  have originalRep (k : ℕ) (r : Rep (swapLaw P) k) : Rep P k := by
    let A : Bool→(Fin k→ℝ)→ₗ[ℝ](Fin k→ℝ) := fun b=>r.A (!b)
    have h (w : Word) : product A w=product r.A (swap w) := by
      induction w with
      | nil=>rfl
      | cons b w ih=>simp [A,ih]
    refine ⟨r.y,r.phi,A,r.norm,?_,?_⟩
    · intro f
      change r.A true f+r.A false f=_
      rw [add_comm,r.split]
    · intro w
      rw [h,r.value]
      change P.p (swap (swap w))=_
      rw [swap_swap]
  intro ⟨⟨r⟩,h⟩
  exact ⟨⟨originalRep d r⟩,fun k ⟨rr⟩=>h k ⟨swapRep P k rr⟩⟩

-- A generic antidiagonal criterion, with no numerical determinant assumption.
theorem antidiagonal_indep {E : Type*} [AddCommGroup E] [Module ℝ E]
    {n : ℕ} (v : Fin n→E) (ell : ℕ→E→ₗ[ℝ]ℝ)
    (hdiag : ∀ i : Fin n,ell (n-1-i.val) (v i)≠0)
    (hzero : ∀ i j : Fin n,i.val<j.val→ell (n-1-i.val) (v j)=0) :
    LinearIndependent ℝ v := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hh (k : ℕ) (hk : k<n) : c ⟨k,hk⟩=0 := by
    induction k using Nat.strong_induction_on with
    | h k ih=>
      let j : Fin n := ⟨k,hk⟩
      have hs := congrArg (ell (n-1-k)) hc
      simp only [map_sum,map_smul,smul_eq_mul,map_zero] at hs
      rw [Finset.sum_eq_single j] at hs
      · exact (mul_eq_zero.mp hs).resolve_right (hdiag j)
      · intro t _ ht
        have hne : t.val≠k := fun he=>ht (Fin.ext he)
        rcases lt_or_gt_of_ne hne with hlt|hgt
        · rw [ih t.val hlt t.isLt,zero_mul]
        · rw [show ell (n-1-k) (v t)=0 from hzero j t hgt,mul_zero]
      · simp
  exact hh i.val i.isLt

def r (P : Law) (n : ℕ) := P.p (run n)

theorem r_pos {P : Law} {a : ℕ} (h : ShortestMissing (occurs P) (run a)) {n : ℕ} (hn : n<a) :
    0<r P n := h.2 _ (by simpa [run_length] using hn)

theorem r_zero {P : Law} {a : ℕ} (h : ShortestMissing (occurs P) (run a)) {n : ℕ} (hn : a≤n) :
    r P n=0 := by
  have h0 := shortest_zero P h
  have he : run n=run a++run (n-a) := by rw [←run_append,Nat.add_sub_of_le hn]
  unfold r
  rw [he]
  simpa using p_zero_extension P h0 [] (run (n-a))

theorem run_dimension (P : Law) {a : ℕ} (ha : 0<a) (hw : ShortestMissing (occurs P) (run a)) :
    MinDim P a := by
  letI : Module.Finite ℝ (V P) := finite_of_forbidden P (shortest_zero P hw)
  have hu : Module.finrank ℝ (V P)≤a := by
    obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
    have h' : ShortestMissing (occurs P) (true::run b) := hw
    exact (shortest_one_dimension_bound P h').trans_eq (by simp [run])
  let v : Fin a→V P := fun i=>gen P (run i.val)
  let ell : ℕ→V P→ₗ[ℝ]ℝ := fun i=>eval P (run i)
  have hli : LinearIndependent ℝ v := by
    apply antidiagonal_indep v ell
    · intro i
      change P.p (run (a-1-i.val)++run i.val)≠0
      rw [←run_append,show a-1-i.val+i.val=a-1 by omega]
      exact ne_of_gt (r_pos hw (by omega))
    · intro i j h
      change P.p (run (a-1-i.val)++run j.val)=0
      rw [←run_append]
      exact r_zero hw (by omega)
  have hlo : a≤Module.finrank ℝ (V P) := by simpa using hli.fintype_card_le_finrank
  rw [←le_antisymm hu hlo]
  exact canonical_minimal P

def pairs : ℕ→Word
| 0=>[]
| n+1=>true::false::pairs n

theorem pairs_length (n : ℕ) : (pairs n).length=2*n := by
  induction n with
  | zero=>rfl
  | succ n ih=>simp [pairs,ih]; omega

theorem pairs_append (a b : ℕ) : pairs (a+b)=pairs a++pairs b := by
  induction a with
  | zero=>simp [pairs]
  | succ a ih=>
    rw [show a+1+b=a+b+1 by omega]
    change true::false::pairs (a+b)=(true::false::pairs a)++pairs b
    rw [ih]
    rfl

theorem pairs_succ_alt (n : ℕ) : pairs (n+1)=alt n++[false] := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    change true::false::pairs (n+1)=(true::false::alt n)++[false]
    rw [ih]
    rfl

theorem pairs_pos {P : Law} {a n : ℕ} (hw : ShortestMissing (occurs P) (alt a)) (hn : n≤a) :
    0<P.p (pairs n) := hw.2 _ (by rw [pairs_length,alt_length]; omega)

theorem pairs_zero {P : Law} {a n : ℕ} (hw : ShortestMissing (occurs P) (alt a)) (hn : a<n) :
    P.p (pairs n)=0 := by
  have he : pairs n=alt a++([false]++pairs (n-(a+1))) := by
    rw [←List.append_assoc,←pairs_succ_alt,←pairs_append,Nat.add_sub_of_le (Nat.succ_le_of_lt hn)]
  rw [he]
  simpa using p_zero_extension P (shortest_zero P hw) [] ([false]++pairs (n-(a+1)))

theorem alternating_dimension (P : Law) {a : ℕ} (hw : ShortestMissing (occurs P) (alt a)) :
    MinDim P (a+1) := by
  letI : Module.Finite ℝ (V P) := finite_of_forbidden P (shortest_zero P hw)
  have hu : Module.finrank ℝ (V P)≤a+1 := by
    have hh : ∃ v, alt a=true::v := by cases a <;> exact ⟨_,rfl⟩
    obtain ⟨v,hv⟩ := hh
    rw [hv] at hw
    have h' := shortest_one_dimension_bound P hw
    rw [←hv,alt_count_true] at h'
    exact h'
  let v : Fin (a+1)→V P := fun i=>gen P (pairs i.val)
  let ell : ℕ→V P→ₗ[ℝ]ℝ := fun i=>eval P (pairs i)
  have hli : LinearIndependent ℝ v := by
    apply antidiagonal_indep v ell
    · intro i
      change P.p (pairs (a+1-1-i.val)++pairs i.val)≠0
      rw [←pairs_append,show a+1-1-i.val+i.val=a by omega]
      exact ne_of_gt (pairs_pos hw le_rfl)
    · intro i j h
      change P.p (pairs (a+1-1-i.val)++pairs j.val)=0
      rw [←pairs_append]
      exact pairs_zero hw (by omega)
  have hlo : a+1≤Module.finrank ℝ (V P) := by simpa using hli.fintype_card_le_finrank
  rw [←le_antisymm hu hlo]
  exact canonical_minimal P

#print axioms run_dimension
#print axioms alternating_dimension
end BinaryTwoBlock
