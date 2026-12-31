import Means
import Mathlib.Data.Fintype.Perm

noncomputable section
open scoped BigOperators
open Finset
namespace Lassak

lemma volume_relabel {n:ℕ}(v:Vertices n)(σ:Equiv.Perm (Fin (n+1))):
    volumeDet (v ∘ σ)=volumeDet v:=by
  have H:hom (v ∘ σ)=(hom v).submatrix σ id:=by
    ext i j
    refine Fin.cases ?_ (fun k=>?_) j <;> rfl
  unfold volumeDet
  rw [H,Matrix.det_permute,abs_mul]
  have hs:|((Equiv.Perm.sign σ:ℤ):ℝ)|=1:=by exact_mod_cast Equiv.Perm.sign_abs σ
  rw [hs,one_mul]

lemma maximal_relabel {n:ℕ}{G:Gauge n}{v:Vertices n}(hv:Maximal G v)(σ:Equiv.Perm (Fin (n+1))):
    Maximal G (v ∘ σ):=by
  refine ⟨fun i=>hv.1 (σ i),?_⟩
  intro w hw
  rw [volume_relabel]
  exact hv.2 w hw

/-- Every cyclic ordering (permutation) of the vertices, even for an
asymmetric gauge, obeys the bound and exact equality criterion. -/
theorem hamiltonian {n:ℕ}(hn:0<n){G:Gauge n}{v:Vertices n}(hv:Maximal G v)
    (σ:Equiv.Perm (Fin (n+1))):
    cycleBound n≤perimeter G (v ∘ σ):=
  cycle_lower hn (maximal_relabel hv σ)

theorem hamiltonian_equality {n:ℕ}(hn:0<n){G:Gauge n}{v:Vertices n}(hv:Maximal G v)
    (σ:Equiv.Perm (Fin (n+1))):
    perimeter G (v ∘ σ)=cycleBound n ↔
      (∀ i,ell G (v ∘ σ) i=edgeBound n)∧Maximal G (normEdges G (v ∘ σ)):=
  cycle_equality hn (maximal_relabel hv σ)

/-- Any ordered distinct pair is sent to any other by a permutation. -/
lemma pair_perm {ι:Type*} [DecidableEq ι] {a b c d:ι}(hab:a≠b)(hcd:c≠d):
    ∃ τ:Equiv.Perm ι,τ a=c ∧ τ b=d:=by
  let σ:=Equiv.swap a c
  have ha:σ a=c:=Equiv.swap_apply_left a c
  let k:=σ b
  have hk:k≠c:=by
    intro he
    exact hab (σ.injective (ha.trans he.symm))
  let ρ:=Equiv.swap k d
  refine ⟨σ.trans ρ,?_ ,?_⟩
  · change ρ (σ a)=c
    rw [ha]
    exact Equiv.swap_apply_of_ne_of_ne hk.symm hcd
  · change ρ k=d
    exact Equiv.swap_apply_left k d

def permReindex {ι:Type*}(τ:Equiv.Perm ι):Equiv.Perm (Equiv.Perm ι) where
  toFun σ:=τ.trans σ
  invFun σ:=τ.symm.trans σ
  left_inv σ:=by ext i; simp
  right_inv σ:=by ext i; simp

lemma perm_pair_sum {ι:Type*}[Fintype ι][DecidableEq ι](F:ι→ι→ℝ)
    {a b c d:ι}(hab:a≠b)(hcd:c≠d):
    (∑ σ:Equiv.Perm ι,F (σ a) (σ b))=∑ σ:Equiv.Perm ι,F (σ c) (σ d):=by
  obtain ⟨τ,h1,h2⟩:=pair_perm hab hcd
  have H:=Equiv.sum_comp (permReindex τ) (fun σ:Equiv.Perm ι=>F (σ a) (σ b))
  simpa [permReindex,h1,h2] using H.symm

abbrev Ix (n:ℕ):=Fin (n+1)
def orderedSum {n:ℕ}(F:Ix n→Ix n→ℝ):ℝ:=∑ i,∑ j,F i j

def undirectedSum {n:ℕ}(F:Ix n→Ix n→ℝ):ℝ:=
  ∑ i,∑ j,if i < j then F i j else 0

lemma twice_undirected {n:ℕ}(F:Ix n→Ix n→ℝ)(hdiag:∀ i,F i i=0)
    (hsym:∀ i j,F i j=F j i):
    orderedSum F=2*undirectedSum F:=by
  have pair (i j:Ix n):F i j=(if i < j then F i j else 0)+(if j < i then F j i else 0):=by
    rcases lt_trichotomy i j with h|rfl|h
    · simp [h,not_lt_of_gt h]
    · simp [hdiag]
    · simp [h,not_lt_of_gt h,hsym i j]
  unfold orderedSum undirectedSum
  have hp:(∑ i:Ix n,∑ j:Ix n,F i j) =
      ∑ i:Ix n,∑ j:Ix n,((if i < j then F i j else 0)+(if j < i then F j i else 0)) := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    exact pair i j
  rw [hp]
  simp only [Finset.sum_add_distrib]
  -- Use the involution (i,j)↦(j,i) only on the reversed term.
  have H:(∑ i:Ix n,∑ j:Ix n,if j < i then F j i else 0)=
      ∑ i:Ix n,∑ j:Ix n,if i < j then F i j else 0:=Finset.sum_comm
  rw [H]
  ring

/-- The finite averaging identity requires no division by a probability;
all permutations are counted with their actual cardinality. -/
theorem average_cycles {n:ℕ}(hn:0<n)(F:Ix n→Ix n→ℝ)(hdiag:∀ i,F i i=0)
    (C:ℝ)(hC:∀ σ:Equiv.Perm (Ix n),C≤∑ i,F (σ i) (σ (prev i))):
    (n:ℝ)*C≤orderedSum F:=by
  classical
  let a:Ix n:=0
  let b:Ix n:=prev a
  have hab:a≠b:=(prev_ne hn a).symm
  let U:=∑ σ:Equiv.Perm (Ix n),F (σ a) (σ b)
  let P:ℝ:=Fintype.card (Equiv.Perm (Ix n))
  have hP:0<P:=by
    dsimp[P]
    exact_mod_cast (Fintype.card_pos : 0<Fintype.card (Equiv.Perm (Ix n)))
  have off (i j:Ix n)(h:i≠j):(∑ σ:Equiv.Perm (Ix n),F (σ i) (σ j))=U:=
    perm_pair_sum F h hab
  have rowsum (i:Ix n):(∑ j:Ix n,∑ σ:Equiv.Perm (Ix n),F (σ i) (σ j))=(n:ℝ)*U:=by
    have H (j:Ix n):(∑ σ:Equiv.Perm (Ix n),F (σ i) (σ j))=U-(if j=i then U else 0):=by
      by_cases hj:j=i
      · subst j; simp [hdiag]
      · simp [hj,off i j (Ne.symm hj)]
    simp_rw [H,Finset.sum_sub_distrib]
    simp [nsmul_eq_mul,Nat.cast_succ]
    ring
  have hsum : P*orderedSum F=((n:ℝ)+1)*(n:ℝ)*U:=by
    calc
      _=∑ _σ:Equiv.Perm (Ix n),orderedSum F:=by simp [P,nsmul_eq_mul]
      _=∑ σ:Equiv.Perm (Ix n),∑ i:Ix n,∑ j:Ix n,F (σ i) (σ j):=by
        apply Finset.sum_congr rfl
        intro σ _
        unfold orderedSum
        have E (i:Ix n):(∑ j:Ix n,F (σ i) (σ j))=∑ j:Ix n,F (σ i) j:=Equiv.sum_comp σ _
        simp_rw [E]
        exact (Equiv.sum_comp σ (fun i=>∑ j:Ix n,F i j)).symm
      _=∑ i:Ix n,∑ j:Ix n,∑ σ:Equiv.Perm (Ix n),F (σ i) (σ j):=by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        exact Finset.sum_comm
      _= _:=by simp [rowsum,nsmul_eq_mul,Nat.cast_succ]; ring
  have hcycle:P*C≤((n:ℝ)+1)*U:=by
    calc
      _=∑ _σ:Equiv.Perm (Ix n),C:=by simp [P,nsmul_eq_mul]
      _≤∑ σ:Equiv.Perm (Ix n),∑ i:Ix n,F (σ i) (σ (prev i)):=by
        apply Finset.sum_le_sum
        intro σ _
        exact hC σ
      _=∑ i:Ix n,∑ σ:Equiv.Perm (Ix n),F (σ i) (σ (prev i)):=Finset.sum_comm
      _=_:=by simp [off _ _ (prev_ne hn _).symm,nsmul_eq_mul,Nat.cast_succ]
  have hnR:0≤(n:ℝ):=by positivity
  have hfinal:=mul_le_mul_of_nonneg_right hcycle hnR
  apply le_of_mul_le_mul_left _ hP
  calc
    P*((n:ℝ)*C)=(P*C)*(n:ℝ):=by ring
    _≤(((n:ℝ)+1)*U)*(n:ℝ):=hfinal
    _=P*orderedSum F:=by rw [hsum]; ring

/-- Sum all undirected edge lengths exactly once in a genuine symmetric
norm. The gauge extension is intentionally only the oriented cycle theorem. -/
def totalEdges {n:ℕ}(G:Gauge n)(v:Vertices n):ℝ:=
  undirectedSum (fun i j=>G.length (v i-v j))

theorem total_edges_lower {n:ℕ}(hn:2≤n){G:Gauge n}{v:Vertices n}(hv:Maximal G v)
    (hsym:∀ x:Vec n,G.length (-x)=G.length x):
    ((n:ℝ)/2)*cycleBound n≤totalEdges G v:=by
  have hn0:0<n:=by omega
  let F:Ix n→Ix n→ℝ:=fun i j=>G.length (v i-v j)
  have hdiag:∀ i,F i i=0:=by intro i; simp [F,G.length_zero]
  have hs:∀ i j,F i j=F j i:=by
    intro i j
    change G.length (v i-v j)=G.length (v j-v i)
    rw [←hsym (v j-v i),neg_sub]
  have H:=average_cycles hn0 F hdiag (cycleBound n) (fun σ=>hamiltonian hn0 hv σ)
  rw [twice_undirected F hdiag hs] at H
  change _≤totalEdges G v
  unfold totalEdges
  change ((n:ℝ)/2)*cycleBound n≤undirectedSum F
  linarith

theorem total_edges_strict_improvement {n:ℕ}(hn:2≤n){G:Gauge n}{v:Vertices n}(hv:Maximal G v)
    (hsym:∀ x:Vec n,G.length (-x)=G.length x):
    ((n:ℝ)+1)^2/2<totalEdges G v:=by
  have hnR:(0:ℝ)<n:=by exact_mod_cast (show 0<n by omega)
  have hm:0<(n:ℝ)+1:=by positivity
  have H:=mul_lt_mul_of_pos_left (improved_factor hn) (show 0<((n:ℝ)/2)*((n:ℝ)+1) by positivity)
  have he:((n:ℝ)/2)*((n:ℝ)+1)*(((n:ℝ)+1)/(n:ℝ))=((n:ℝ)+1)^2/2:=by field_simp <;> ring
  rw [he] at H
  exact (H.trans_le (by rw [cycle_eq_mul]; exact (by ring_nf; exact le_rfl))).trans_le
    (total_edges_lower hn hv hsym)

#print axioms hamiltonian
#print axioms hamiltonian_equality
#print axioms total_edges_lower
#print axioms total_edges_strict_improvement
end Lassak
