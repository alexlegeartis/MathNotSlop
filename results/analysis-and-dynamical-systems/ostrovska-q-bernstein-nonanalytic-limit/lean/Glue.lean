import Trace
open Filter Set Finset Polynomial
open scoped Topology BigOperators Polynomial
noncomputable section
namespace QB

-- The exact prescription is ordered only to choose a representative.
-- Subsequent lemmas prove that all prescriptions agree on their overlaps.
def Old (q : ℝ) (N : ℕ) (x : ℝ) : Prop := ∃ n k : ℕ, n<N ∧ k≤n ∧ x=node q n k

def NewData (q : ℝ) (N : ℕ) (P : ℝ[X]) (x v : ℝ) : Prop :=
  ∃ n k : ℕ, N≤n ∧ k≤n ∧ x=node q n k ∧ v=coord q n k P

def glue (q : ℝ) (N : ℕ) (P : ℝ[X]) (f : ℝ→ℝ) (x : ℝ) : ℝ := by
  classical
  exact if Old q N x then f x else if x∈J q then P.eval x else
    if h : ∃ v, NewData q N P x v then Classical.choose h else f x

theorem glue_old {q : ℝ} {N : ℕ} {P : ℝ[X]} {f : ℝ→ℝ} {n k : ℕ} (hn : n<N) (hk : k≤n) :
    glue q N P f (node q n k)=f (node q n k) := by
  unfold glue
  rw [if_pos (show Old q N (node q n k) from ⟨n,k,hn,hk,rfl⟩)]

theorem glue_grid {q : ℝ} (hq : 1<q) {M : ℕ} (hB : Bound q M) {t : ℕ→ℝ} {f : ℝ→ℝ}
    (hf : Good q M t f) {N : ℕ} {P : ℝ[X]} (hP0 : P.eval 0=0)
    (hPJ : ∀ l≤M,P.eval (invPow q l)=0) {x : ℝ} (hj : x∈J q) : glue q N P f x=P.eval x := by
  classical
  unfold glue
  by_cases h : Old q N x
  · rw [if_pos h]
    obtain ⟨n,k,hn,hk,rfl⟩ := h
    exact old_nodeJ hq hB hP0 hPJ hf hk hj
  · rw [if_neg h,if_pos hj]

theorem glue_new {q : ℝ} (hq : 1<q) {M : ℕ} (hB : Bound q M) {t : ℕ→ℝ} {f : ℝ→ℝ}
    (hf : Good q M t f) {N : ℕ} (hN : 0<N) {P : ℝ[X]} (hD : P.natDegree≤N)
    (hP : ∀ i≤M,P.coeff i=0) (hP0 : P.eval 0=0) (hPJ : ∀ l≤M,P.eval (invPow q l)=0)
    {n k : ℕ} (hn : N≤n) (hk : k≤n) : glue q N P f (node q n k)=coord q n k P := by
  classical
  unfold glue
  by_cases h : Old q N (node q n k)
  · rw [if_pos h]
    obtain ⟨m,l,hm,hl,heq⟩ := h
    exact coord_conflict hq hB hP hP0 hPJ hf (show m<n by omega) hk hl (by omega) heq
  rw [if_neg h]
  by_cases hj : node q n k∈J q
  · rw [if_pos hj]
    obtain ⟨_,h0,h1⟩ := coord_nodeJ hq hB hP hP0 hPJ hf (show 0<n by omega) hk (by omega) hj
    rw [h0,h1]
  rw [if_neg hj]
  have he : ∃ v, NewData q N P (node q n k) v := ⟨coord q n k P,n,k,hn,hk,rfl,rfl⟩
  rw [dif_pos he]
  obtain ⟨m,l,hm,hl,hEq,hVal⟩ := Classical.choose_spec he
  rw [hVal]
  exact coord_equal hq hB hP hP0 hPJ hf (show 0<m by omega) (show 0<n by omega) hl hk (by omega) (by omega) hEq.symm

theorem glue_E {q : ℝ} (hq : 1<q) {M : ℕ} (hB : Bound q M) {t : ℕ→ℝ} (ht : Trace q t) {f : ℝ→ℝ}
    (hf : Good q M t f) {N : ℕ} {P : ℝ[X]} (hP0 : P.eval 0=0)
    (hPJ : ∀ l≤M,P.eval (invPow q l)=0) {x : ℝ} (hx : x∈E t) : glue q N P f x=f x := by
  classical
  by_cases h : x∈A q
  · have H := trace_intersection ht hx h
    subst x
    rw [glue_grid hq hB hf hP0 hPJ (show (0:ℝ)∈J q from Or.inl rfl),hP0,hf.2.1]
  · unfold glue
    have ho : ¬Old q N x := by
      rintro ⟨n,k,hn,hk,rfl⟩; exact h (sample_in_A q hk)
    have hj : x∉J q := fun H=>h (J_in_A q H)
    have hn : ¬∃ v, NewData q N P x v := by
      rintro ⟨v,n,k,hn,hk,rfl,hv⟩; exact h (sample_in_A q hk)
    rw [if_neg ho,if_neg hj,dif_neg hn]

theorem glue_repeated {q : ℝ} (hq : 1<q) {M : ℕ} (hB : Bound q M) {t : ℕ→ℝ} {f : ℝ→ℝ}
    (hf : Good q M t f) {N : ℕ} (hN : 0<N) {P : ℝ[X]} (hD : P.natDegree≤N)
    (hP : ∀ i≤M,P.coeff i=0) (hP0 : P.eval 0=0) (hPJ : ∀ l≤M,P.eval (invPow q l)=0)
    {x : ℝ} (hx : Repeated q x) : glue q N P f x=0 := by
  obtain ⟨n,m,k,l,hk0,hk,hl0,hl,hnm,hx1,hx2⟩ := hx
  have hrep : Repeated q x := ⟨n,m,k,l,hk0,hk,hl0,hl,hnm,hx1,hx2⟩
  by_cases hn : n<N
  · rw [hx1,glue_old hn hk.le,←hx1,hf.2.2.2.1 x hrep]
  · have hbound := hB.1 n m k l hk0 hk hl0 hl hnm (hx1.symm.trans hx2)
    rw [hx1,glue_new hq hB hf hN hD hP hP0 hPJ (show N≤n by omega) hk.le,coord_low hbound.1 hP]

theorem glue_cont {q : ℝ} (hq : 1<q) {M : ℕ} (hB : Bound q M) {t : ℕ→ℝ} (ht : Trace q t) {f : ℝ→ℝ}
    (hf : Good q M t f) {N : ℕ} (hN : 0<N) {P : ℝ[X]} (hD : P.natDegree≤N)
    (hP : ∀ i≤M,P.coeff i=0) (hP0 : P.eval 0=0) (hPJ : ∀ l≤M,P.eval (invPow q l)=0) :
    ContinuousOn (glue q N P f) (A q∪E t) := by
  have hgrid : ∀ x∈J q, glue q N P f x-P.eval x=0 := fun x hx=>sub_eq_zero.mpr (glue_grid hq hB hf hP0 hPJ hx)
  have hsmall : ∀ ε>0, ∃ L, ∀ n≥L, ∀ x∈level q n, |glue q N P f x-P.eval x| < ε := by
    intro ε hε
    obtain ⟨L,hL⟩ := coord_uniform hq P hε
    refine ⟨max N L,fun n hn x hx => ?_⟩
    obtain ⟨k,hk,rfl⟩ := hx
    rw [glue_new hq hB hf hN hD hP hP0 hPJ (show N≤n by omega) hk]
    exact hL n (by omega) k hk
  have H := residual_continuous (J_closed hq) (level_finite q) (fun ε hε=>level_near hq hε) hgrid hsmall
  have H' : ContinuousOn (glue q N P f) (A q) :=
    (H.add P.continuous.continuousOn).congr (fun x hx=>by dsimp; ring)
  have HE : ContinuousOn (glue q N P f) (E t) := hf.1.continuousOn.congr (fun x hx=>glue_E hq hB ht hf hP0 hPJ hx)
  exact H'.union_of_isClosed HE (A_closed hq) (E_closed ht)

-- Construct the next continuous function while preserving the previous low levels exactly.
theorem stage (T : TietzeBound) {q : ℝ} (hq : 1<q) {M : ℕ} (hB : Bound q M) {t : ℕ→ℝ} (ht : Trace q t)
    {f : ℝ→ℝ} (hf : Good q M t f) (N0 : ℕ) {ε : ℝ} (hε : 0<ε) :
    ∃ (g : ℝ→ℝ) (N : ℕ) (P : ℝ[X]), Good q M t g ∧ N0<N ∧
      (∀ x, |g x-f x| ≤ 2*ε) ∧ (∀ x∈I, |P.eval x-f x| < ε) ∧
      (∀ n<N, ∀ k≤n, g (node q n k)=f (node q n k)) ∧
      (∀ n≥N, ∀ k≤n, g (node q n k)=coord q n k P) ∧ P.natDegree≤N := by
  have hzero : ∀ x∈I, (weight q M).eval x=0 → f x=0 := by
    intro x hx h0
    rcases weight_zero_iff.mp h0 with rfl|⟨l,hl,rfl⟩
    · exact hf.2.1
    · exact hf.2.2.1 l hl
  obtain ⟨R,hR⟩ := weight_poly_approx (weight q M) hf.1 hzero hε
  let P := weight q M*R
  obtain ⟨hP,hP0,hPJ⟩ := weight_conditions (q:=q) (M:=M) R
  obtain ⟨L,hL⟩ := coord_uniform hq P hε
  let N := max (max L P.natDegree) (N0+1)
  have hNL : L≤N := by dsimp [N]; omega
  have hD : P.natDegree≤N := by dsimp [N]; omega
  have hN0 : N0<N := by dsimp [N]; omega
  have hN : 0<N := by omega
  let F := glue q N P f
  have hF : ContinuousOn F (A q∪E t) := glue_cont hq hB ht hf hN hD hP hP0 hPJ
  have hc : ContinuousOn (fun x=>F x-f x) (A q∪E t) := hF.sub hf.1.continuousOn
  have hsmall : ∀ x∈A q∪E t, |F x-f x| ≤ 2*ε := by
    intro x hx
    rcases hx with hx|hx
    · rcases hx with hx|hx
      · have H := hR x (J_subset hq hx)
        dsimp [F]; rw [glue_grid hq hB hf hP0 hPJ hx]
        linarith
      · obtain ⟨n,hn⟩ := mem_iUnion.mp hx
        obtain ⟨k,hk,rfl⟩ := hn
        by_cases H : n<N
        · dsimp [F]; rw [glue_old H hk,sub_self,abs_zero]; linarith
        · dsimp [F]; rw [glue_new hq hB hf hN hD hP hP0 hPJ (show N≤n by omega) hk]
          have h1 := hL n (by omega) k hk
          have h2 := hR (node q n k) (level_subset hq n ⟨k,hk,rfl⟩)
          have he : coord q n k P-f (node q n k)=(coord q n k P-P.eval (node q n k))+(P.eval (node q n k)-f (node q n k)) := by ring
          rw [he]; exact le_trans (abs_add_le ..) (by linarith)
    · dsimp [F]; rw [glue_E hq hB ht hf hP0 hPJ hx,sub_self,abs_zero]; linarith
  obtain ⟨d,hd,heq,hbound⟩ := T _ ((A_closed hq).union (E_closed ht)) _ hc (2*ε) (by positivity) hsmall
  let g : ℝ→ℝ := fun x=>f x+d x
  have hg : Continuous g := hf.1.add hd
  have hgF : EqOn g F (A q∪E t) := by
    intro x hx; dsimp [g]; rw [heq hx]; dsimp; ring
  refine ⟨g,N,P,?_,hN0,?_,hR,?_,?_,hD⟩
  · refine ⟨hg,?_,?_,?_,?_⟩
    · rw [hgF (Or.inl (zero_in_A q)),show F 0=P.eval 0 from glue_grid hq hB hf hP0 hPJ (Or.inl rfl),hP0]
    · intro l hl
      rw [hgF (Or.inl (grid_in_A q l)),show F (invPow q l)=P.eval (invPow q l) from glue_grid hq hB hf hP0 hPJ (Or.inr ⟨l,rfl⟩),hPJ l hl]
    · intro x hx
      obtain ⟨n,m,k,l,hk0,hk,hl0,hl,hnm,hx1,hx2⟩ := hx
      have hxA : x∈A q := hx1 ▸ sample_in_A q hk.le
      rw [hgF (Or.inl hxA)]
      exact glue_repeated hq hB hf hN hD hP hP0 hPJ ⟨n,m,k,l,hk0,hk,hl0,hl,hnm,hx1,hx2⟩
    · intro j
      have hj : t j∈E t := Or.inr ⟨j,rfl⟩
      rw [hgF (Or.inr hj),show F (t j)=f (t j) from glue_E hq hB ht hf hP0 hPJ hj,hf.2.2.2.2 j]
  · intro x; dsimp [g]; convert hbound x using 1 <;> ring
  · intro n hn k hk; rw [hgF (Or.inl (sample_in_A q hk)),show F (node q n k)=f (node q n k) from glue_old hn hk]
  · intro n hn k hk; rw [hgF (Or.inl (sample_in_A q hk)),show F (node q n k)=coord q n k P from glue_new hq hB hf hN hD hP hP0 hPJ hn hk]

end QB
