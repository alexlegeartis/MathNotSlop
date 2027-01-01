import Enumeration
import Mathlib.Order.Preorder.Finite
open Set
namespace Toric
noncomputable section

/-- Predecessor counts give the usual rank of a point in a finite strict order. -/
def SO.predSet {n : ℕ} (o : SO (Fin n)) (a : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun b => o.rel b a)

theorem SO.mem_predSet {n : ℕ} (o : SO (Fin n)) (a b : Fin n) :
    b∈o.predSet a ↔ o.rel b a := by
  classical
  simp [SO.predSet]

theorem SO.pred_card_lt {n : ℕ} (o : SO (Fin n)) (a : Fin n) :
    (o.predSet a).card<n := by
  have hs : o.predSet a ⊆ Finset.univ := Finset.subset_univ _
  have hn : o.predSet a ⊂ (Finset.univ : Finset (Fin n)) :=
    (Finset.ssubset_iff_of_subset hs).2 ⟨a,Finset.mem_univ _,fun ha => o.irrefl a ((o.mem_predSet ..).1 ha)⟩
  simpa using Finset.card_lt_card hn

def SO.rankFin {n : ℕ} (o : SO (Fin n)) (a : Fin n) : Fin n :=
  ⟨(o.predSet a).card,o.pred_card_lt a⟩

theorem SO.rankFin_lt {n : ℕ} (o : SO (Fin n)) (a b : Fin n) :
    o.rel a b ↔ o.rankFin a<o.rankFin b := by
  have hforward {a b} (h : o.rel a b) : o.rankFin a<o.rankFin b := by
    have hs : o.predSet a ⊆ o.predSet b := fun c hc => (o.mem_predSet ..).2
      (o.trans ((o.mem_predSet ..).1 hc) h)
    have hss : o.predSet a ⊂ o.predSet b := (Finset.ssubset_iff_of_subset hs).2
      ⟨a,(o.mem_predSet ..).2 h,fun ha => o.irrefl a ((o.mem_predSet ..).1 ha)⟩
    exact Finset.card_lt_card hss
  refine ⟨hforward,?_⟩
  intro h
  have hne : a≠b := fun he => by subst b; exact (lt_irrefl _ h)
  exact (o.total hne).resolve_right (fun hr => (not_lt_of_ge h.le) (hforward hr))

theorem SO.rankFin_inj {n : ℕ} (o : SO (Fin n)) : Function.Injective o.rankFin := by
  intro a b h
  by_contra hn
  rcases o.total hn with hh|hh
  · have := (o.rankFin_lt a b).1 hh; simp_all
  · have := (o.rankFin_lt b a).1 hh; simp_all

def SO.rankEquiv {n : ℕ} (o : SO (Fin n)) : Fin n ≃ Fin n :=
  Equiv.ofBijective o.rankFin ((Fintype.bijective_iff_injective_and_card _).2 ⟨o.rankFin_inj,rfl⟩)

theorem SO.rankEquiv_lt {n : ℕ} (o : SO (Fin n)) (a b : Fin n) :
    o.rel a b ↔ o.rankEquiv a<o.rankEquiv b := o.rankFin_lt a b

/-- Ordinary one-line permutations: the index is position, and the bijection
    reads off value rank. -/
def Ordinary := Σ n : ℕ, Equiv.Perm (Fin n)

def normalForm (P : Perm) : Ordinary :=
  ⟨P.1,P.2.x.rankEquiv.symm.trans P.2.y.rankEquiv⟩

def ordinaryModel (P : Ordinary) : Perm :=
  ⟨P.1,⟨SO.nat,SO.nat.pull P.2 P.2.injective⟩⟩

theorem normalize_embedding (P : Perm) :
    Emb P.2 (ordinaryModel (normalForm P)).2 P.2.x.rankEquiv := by
  refine ⟨P.2.x.rankEquiv.injective,?_,?_⟩
  · exact P.2.x.rankEquiv_lt
  · intro a b
    change P.2.y.rel a b ↔ P.2.y.rankEquiv (P.2.x.rankEquiv.symm (P.2.x.rankEquiv a)) <
      P.2.y.rankEquiv (P.2.x.rankEquiv.symm (P.2.x.rankEquiv b))
    simpa only [Equiv.symm_apply_apply] using P.2.y.rankEquiv_lt a b

theorem normalize_equiv (P : Perm) : Equivalent P (ordinaryModel (normalForm P)) :=
  ⟨⟨_,normalize_embedding P⟩,contains_same_size ⟨_,normalize_embedding P⟩ rfl⟩

theorem equivalent_ordinary_eq {P Q : Ordinary}
    (h : Equivalent (ordinaryModel P) (ordinaryModel Q)) : P=Q := by
  obtain ⟨⟨f,hf⟩,hr⟩ := h
  have hn : P.1=Q.1 := le_antisymm (contains_size ⟨f,hf⟩) (contains_size hr)
  rcases P with ⟨n,p⟩
  rcases Q with ⟨m,q⟩
  change n=m at hn
  subst m
  have hmono : StrictMono f := fun a b hab => (hf.2.1 a b).mp hab
  have hid : f=id := hmono.eq_id
  have hval (a b : Fin n) : p a<p b ↔ q a<q b := by
    have hh := hf.2.2 a b
    rw [hid] at hh
    exact hh
  have hmon : StrictMono (q ∘ p.symm) := by
    intro a b hab
    apply (hval _ _).1
    simpa using hab
  have hh : q ∘ p.symm=id := hmon.eq_id
  have he : p=q := by
    apply Equiv.ext
    intro a
    have he := congrFun hh (p a)
    simpa [Function.comp_def] using he.symm
  subst q
  rfl

theorem equivalent_normal_iff (P Q : Perm) :
    Equivalent P Q ↔ normalForm P=normalForm Q := by
  constructor
  · intro h
    exact equivalent_ordinary_eq (equiv_trans (equiv_symm (normalize_equiv P)) (equiv_trans h (normalize_equiv Q)))
  · intro h
    exact equiv_trans (normalize_equiv P)
      (by rw [h]; exact equiv_symm (normalize_equiv Q))

/-- The basis list expressed in ordinary permutations, without isomorphic
    duplicates. -/
def ordinaryBasis (compiler : CompilerInput) : List Ordinary :=
  (computeBasis compiler).map normalForm

theorem ordinary_basis_exact (basis : TwoLabelBasisInput) (sep : SeparableInput)
    (tree : Tree231Input) (compiler : CompilerInput) :
    (ordinaryBasis compiler).Nodup ∧
    (∀ Q∈ordinaryBasis compiler, Minimal (Torus Av231) (ordinaryModel Q)) ∧
    (∀ P : Ordinary, Minimal (Torus Av231) (ordinaryModel P) → P∈ordinaryBasis compiler) ∧
    ∀ P : Ordinary, ordinaryModel P∈Torus Av231 ↔
      ∀ Q∈ordinaryBasis compiler, ¬Contains (ordinaryModel Q) (ordinaryModel P) := by
  have hC : Hereditary (Torus Av231) := close_hereditary av231_hereditary true true
  obtain ⟨hd,hs,hcomp,he⟩ := computeBasis_exact basis sep tree compiler
  refine ⟨?_,?_,?_,?_⟩
  · rw [ordinaryBasis,List.nodup_iff_pairwise_ne,List.pairwise_map]
    exact hd.imp (fun {a b} hn he => hn ((equivalent_normal_iff a b).2 he))
  · intro Q hQ
    obtain ⟨R,hR,rfl⟩ := List.mem_map.mp hQ
    exact (minimal_transfer hC (normalize_equiv R).1 (normalize_equiv R).2).1 (hs R hR)
  · intro P hP
    obtain ⟨Q,hQ,hPQ⟩ := hcomp _ hP
    have hE := equiv_trans hPQ (normalize_equiv Q)
    have hn : P=normalForm Q := equivalent_ordinary_eq hE
    exact List.mem_map.mpr ⟨Q,hQ,hn.symm⟩
  · intro P
    rw [he]
    constructor
    · intro h Q hQ hc
      obtain ⟨R,hR,rfl⟩ := List.mem_map.mp hQ
      exact h R hR (contains_trans (normalize_equiv R).1 hc)
    · intro h Q hQ hc
      exact h (normalForm Q) (List.mem_map.mpr ⟨Q,hQ,rfl⟩) (contains_trans (normalize_equiv Q).2 hc)

end
end Toric
