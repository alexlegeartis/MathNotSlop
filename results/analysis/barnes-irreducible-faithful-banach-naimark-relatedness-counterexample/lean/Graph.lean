import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic

noncomputable section
open Filter Set Finset
open scoped Topology BigOperators
namespace Barnes

abbrev Op (X:Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] := X →L[ℂ] X
variable {X H:Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup H] [NormedSpace ℂ H]

-- The graph of a closed, densely defined injective linear operator with
-- dense range. These are precisely the two single-valuedness properties
-- and the two dense projections in Barnes's definition.
structure DenseGraph (X H:Type*) [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup H] [NormedSpace ℂ H] where
  G : Submodule ℂ (X×H)
  closed : IsClosed (G:Set (X×H))
  domain_dense : Dense (Prod.fst '' (G:Set (X×H)))
  range_dense : Dense (Prod.snd '' (G:Set (X×H)))
  zero_left : ∀ y:H,(0,y)∈G→y=0
  zero_right : ∀ x:X,(x,0)∈G→x=0

def DenseGraph.intertwines (G:DenseGraph X H) (T:Op X) (S:Op H):Prop :=
  ∀ p:X×H,p∈G.G→(T p.1,S p.2)∈G.G

lemma DenseGraph.one (G:DenseGraph X H):G.intertwines 1 1:=by intro p hp; simpa using hp
lemma DenseGraph.zero (G:DenseGraph X H):G.intertwines 0 0:=by intro p hp; exact G.G.zero_mem
lemma DenseGraph.add {G:DenseGraph X H} {T A:Op X} {S B:Op H}
    (h:G.intertwines T S) (k:G.intertwines A B):G.intertwines (T+A) (S+B):=by
  intro p hp; exact G.G.add_mem (h p hp) (k p hp)
lemma DenseGraph.sub {G:DenseGraph X H} {T A:Op X} {S B:Op H}
    (h:G.intertwines T S) (k:G.intertwines A B):G.intertwines (T-A) (S-B):=by
  intro p hp; exact G.G.sub_mem (h p hp) (k p hp)
lemma DenseGraph.smul {G:DenseGraph X H} {T:Op X} {S:Op H} (h:G.intertwines T S) (c:ℂ):
    G.intertwines (c•T) (c•S):=by
  intro p hp; exact G.G.smul_mem c (h p hp)
lemma DenseGraph.mul {G:DenseGraph X H} {T A:Op X} {S B:Op H}
    (h:G.intertwines T S) (k:G.intertwines A B):G.intertwines (T*A) (S*B):=by
  intro p hp; exact h (A p.1,B p.2) (k p hp)
lemma DenseGraph.pow {G:DenseGraph X H} {T:Op X} {S:Op H} (h:G.intertwines T S) (n:ℕ):
    G.intertwines (T^n) (S^n):=by
  induction n with
  | zero=> simpa using G.one
  | succ n ih=> rw [pow_succ,pow_succ]; exact DenseGraph.mul ih h
lemma DenseGraph.sum {ι:Type*} {G:DenseGraph X H} (s:Finset ι) {T:ι→Op X} {S:ι→Op H}
    (h:∀ i∈s,G.intertwines (T i) (S i)):G.intertwines (∑ i∈s,T i) (∑ i∈s,S i):=by
  classical
  induction s using Finset.induction_on with
  | empty=> simpa using G.zero
  | @insert i s hi ih=>
    rw [sum_insert hi,sum_insert hi]
    exact DenseGraph.add (h i (mem_insert_self ..)) (ih (fun j hj=>h j (mem_insert_of_mem hj)))

lemma DenseGraph.limit {G:DenseGraph X H} {T:ℕ→Op X} {S:ℕ→Op H} {A:Op X} {B:Op H}
    (h:∀ n,G.intertwines (T n) (S n))
    (hT:Tendsto T atTop (𝓝 A)) (hS:Tendsto S atTop (𝓝 B)):G.intertwines A B:=by
  intro p hp
  have H1:Tendsto (fun n=>T n p.1) atTop (𝓝 (A p.1)):=((ContinuousLinearMap.apply ℂ X p.1).continuous.tendsto _).comp hT
  have H2:Tendsto (fun n=>S n p.2) atTop (𝓝 (B p.2)):=((ContinuousLinearMap.apply ℂ H p.2).continuous.tendsto _).comp hS
  exact G.closed.mem_of_tendsto (H1.prodMk_nhds H2) (Eventually.of_forall (fun n=>h n p hp))
lemma DenseGraph.zero_source {G:DenseGraph X H} {B:Op H} (h:G.intertwines 0 B):B=0:=by
  have hs : Prod.snd '' (G.G:Set (X×H)) ⊆ {y:H|B y=0}:=by
    rintro y ⟨p,hp,rfl⟩
    exact G.zero_left _ (by simpa using h p hp)
  have hc:IsClosed {y:H|B y=0}:=isClosed_eq B.continuous continuous_const
  have H:=closure_minimal hs hc
  rw [G.range_dense.closure_eq] at H
  ext y; exact H (mem_univ y)
lemma DenseGraph.zero_target {G:DenseGraph X H} {A:Op X} (h:G.intertwines A 0):A=0:=by
  have hs : Prod.fst '' (G.G:Set (X×H)) ⊆ {x:X|A x=0}:=by
    rintro x ⟨p,hp,rfl⟩
    exact G.zero_right _ (by simpa using h p hp)
  have hc:IsClosed {x:X|A x=0}:=isClosed_eq A.continuous continuous_const
  have H:=closure_minimal hs hc
  rw [G.domain_dense.closure_eq] at H
  ext x; exact H (mem_univ x)

-- Constructor linking the graph formalization to the literal operator on a
-- dense natural domain. Conversely a graph's vertical single-valuedness
-- gives exactly such a linear operator on its first projection.
def graphLM (D:Submodule ℂ X) (V:D→ₗ[ℂ] H):D→ₗ[ℂ] X×H where
  toFun x:=(x.1,V x)
  map_add' := by intro x y; ext <;> simp
  map_smul' := by intro c x; ext <;> simp
def graphSubmodule (D:Submodule ℂ X) (V:D→ₗ[ℂ] H):Submodule ℂ (X×H) := (graphLM D V).range
lemma mem_graphSubmodule (D:Submodule ℂ X) (V:D→ₗ[ℂ] H) (p:X×H):
  p∈graphSubmodule D V ↔ ∃ x:D,(x.1,V x)=p:=Iff.rfl

def DenseGraph.ofOperator (D:Submodule ℂ X) (V:D→ₗ[ℂ] H)
    (hc:IsClosed (graphSubmodule D V:Set (X×H))) (hD:Dense (D:Set X)) (hR:DenseRange V) (hi:Function.Injective V):DenseGraph X H where
  G:=graphSubmodule D V
  closed:=hc
  domain_dense:=by
    apply hD.mono; intro x hx; exact ⟨(x,V ⟨x,hx⟩),(mem_graphSubmodule D V _).mpr ⟨⟨x,hx⟩,rfl⟩,rfl⟩
  range_dense:=by
    apply hR.mono; rintro y ⟨x,rfl⟩; exact ⟨(x,V x),(mem_graphSubmodule D V _).mpr ⟨x,rfl⟩,rfl⟩
  zero_left:=by
    intro y hy; obtain ⟨x,hx⟩:=(mem_graphSubmodule D V _).mp hy
    have H0:(x:X)=0:=congrArg Prod.fst hx
    have H1:x=0:=Subtype.ext H0
    exact (congrArg Prod.snd hx).symm.trans (by simp [H1])
  zero_right:=by
    intro x hx; obtain ⟨z,hz⟩:=(mem_graphSubmodule D V _).mp hx
    have H0:V z=0:=congrArg Prod.snd hz
    have Hz:z=0:=hi (H0.trans (map_zero V).symm)
    exact (congrArg Prod.fst hz).symm.trans (by simp [Hz])
lemma ofOperator_intertwines (D:Submodule ℂ X) (V:D→ₗ[ℂ] H)
    (hc:IsClosed (graphSubmodule D V:Set (X×H))) (hD:Dense (D:Set X)) (hR:DenseRange V) (hi:Function.Injective V)
    {T:Op X} {S:Op H} (h:∀ x:D,T (x:X)∈D) (he:∀ x:D,V ⟨T (x:X),h x⟩=S (V x)):
    (DenseGraph.ofOperator D V hc hD hR hi).intertwines T S:=by
  intro p hp; obtain ⟨x,rfl⟩:=(mem_graphSubmodule D V _).mp hp
  exact (mem_graphSubmodule D V _).mpr ⟨⟨T (x:X),h x⟩,by ext <;> simp [he]⟩

end Barnes
