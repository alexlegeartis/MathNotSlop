import ActualRadius
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Powerset

open scoped BigOperators
namespace OSP.Erdos827
noncomputable section
variable {n d : ℕ}

def templateTuples (p : Fin n → Point) (A B : Finset (Fin d)) :
    Finset (Fin d → Fin n) := by
  classical
  exact Finset.univ.filter (fun x => Function.Injective x ∧
    actualRadiusSq p (A.image x) = actualRadiusSq p (B.image x))

theorem templateTuples_bound (hn : 0<n) (p : Fin n → Point)
    (inj : Function.Injective p)
    (noncol : ∀ i j k, i≠j → i≠k → j≠k → detTriangle (p i) (p j) (p k) ≠0)
    (noFour : ∀ (c : Point) (r : ℝ),
      (Finset.univ.filter (fun z : Fin n => squareDist c (p z) = r)).card≤3)
    (A B : Finset (Fin d)) (hB : B.card=3)
    (k : Fin d) (hk : k∈B) (hkA : k∉A) :
    (templateTuples p A B).card≤2*n^(d-1) := by
  classical
  let T:=templateTuples p A B
  have HD : (B.erase k).card=2 := by rw [Finset.card_erase_of_mem hk,hB]
  obtain ⟨u,v,huv,he⟩ := Finset.card_eq_two.mp HD
  have hu : u≠k := by
    have h : u ∈ B.erase k := by rw [he];simp
    exact (Finset.mem_erase.mp h).1
  have hv : v≠k := by
    have h : v ∈ B.erase k := by rw [he];simp
    exact (Finset.mem_erase.mp h).1
  have hB' : B = {k,u,v} := by
    rw [← he, Finset.insert_erase hk]
  have ht (x) (hx : x∈T) : Function.Injective x ∧
      actualRadiusSq p (A.image x)=actualRadiusSq p (B.image x) := by
    simpa [T,templateTuples] using hx
  have h := count_completions T ∅ k (by simp) (fun _ => (⟨0,hn⟩:Fin n)) 2
    (fun _ _ i hi => by simp at hi) ?_
  · simpa using h
  · intro x hx
    let r := actualRadiusSq p (A.image x)
    refine ⟨Finset.univ.filter (fun z => z≠x u ∧ z≠x v ∧ actualRadiusSq p {z,x u,x v}=r),
      at_most_two_radius_completions p inj (actualRadiusSq p) (radius_is_derived p noncol)
        noFour (x u) (x v) r ((ht x hx).1.ne huv),?_⟩
    intro y hy hyx
    have hYA : A.image y=A.image x := Finset.image_congr (fun j hj=>hyx j (ne_of_mem_of_not_mem hj hkA))
    have hb := (ht y hy).2
    rw [hYA,hB',Finset.image_insert,Finset.image_insert,Finset.image_singleton,hyx u hu,hyx v hv] at hb
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa [hyx u hu] using (ht y hy).1.ne hu.symm,
      by simpa [hyx v hv] using (ht y hy).1.ne hv.symm,hb.symm⟩

#print axioms templateTuples_bound
end
end OSP.Erdos827

namespace OSP.Erdos827
noncomputable section
variable {n d : ℕ}
def templates (d : ℕ) : Finset (Finset (Fin d) × Finset (Fin d)) := by
  classical
  let D := (Finset.univ : Finset (Fin d)).powersetCard 3
  exact (D ×ˢ D).filter (fun x => x.1≠x.2)

def smallEdges (p : Fin n → Point) (d : ℕ) : Finset (Finset (Fin n)) :=
  ((templates d).biUnion (fun t => templateTuples p t.1 t.2)).image
    (fun f => Finset.univ.image f)

theorem smallEdges_count (hn : 0<n) (p : Fin n → Point)
    (inj : Function.Injective p)
    (noncol : ∀ i j k, i≠j → i≠k → j≠k → detTriangle (p i) (p j) (p k) ≠0)
    (noFour : ∀ (c : Point) (r : ℝ),
      (Finset.univ.filter (fun z : Fin n => squareDist c (p z) = r)).card≤3) :
    (smallEdges p d).card ≤ (d.choose 3)^2 * (2*n^(d-1)) := by
  classical
  let D := (Finset.univ : Finset (Fin d)).powersetCard 3
  have H : (templates d).card≤(d.choose 3)^2 := by
    change ((D ×ˢ D).filter _).card ≤ _
    have h := Finset.card_filter_le (s := D ×ˢ D) (p := fun t=> t.1 ≠ t.2)
    simpa [D,Finset.card_powersetCard,pow_two] using h
  have hterm : ∀ t ∈ templates d, (templateTuples p t.1 t.2).card≤2*n^(d-1) := by
    intro t ht
    have hh : t∈(D ×ˢ D).filter (fun t=>t.1≠t.2) := ht
    obtain ⟨mem,ne⟩ := Finset.mem_filter.mp hh
    obtain ⟨ma,mb⟩ := Finset.mem_product.mp mem
    have ha := (Finset.mem_powersetCard.mp ma).2
    have hb := (Finset.mem_powersetCard.mp mb).2
    have hsub : ¬t.2 ⊆ t.1 := by
      intro h
      apply ne
      exact (Finset.eq_of_subset_of_card_le h (by rw [ha,hb])).symm
    obtain ⟨k,hk,hka⟩ := Finset.not_subset.mp hsub
    exact templateTuples_bound hn p inj noncol noFour _ _ hb k hk hka
  unfold smallEdges
  calc
    _ ≤ ((templates d).biUnion (fun t => templateTuples p t.1 t.2)).card := Finset.card_image_le
    _ ≤ ∑ t ∈ templates d, (templateTuples p t.1 t.2).card := Finset.card_biUnion_le
    _ ≤ ∑ _t ∈ templates d, 2*n^(d-1) := Finset.sum_le_sum hterm
    _ = (templates d).card * (2*n^(d-1)) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ H

#print axioms smallEdges_count
end
end OSP.Erdos827

namespace OSP.Erdos827
noncomputable section
variable {n d : ℕ}

theorem mem_smallEdges_of_pair (p : Fin n → Point) (A B : Finset (Fin n))
    (ca : A.card=3) (cb : B.card=3) (ne : A≠B) (hd : (A∪B).card=d)
    (hr : actualRadiusSq p A=actualRadiusSq p B) :
    A∪B∈smallEdges p d := by
  classical
  let e := (Finset.equivFinOfCardEq hd).symm
  let x (i : Fin d) : Fin n := (e i).val
  have hi : Function.Injective x :=
    fun _ _ hj => e.injective (Subtype.ext hj)
  have hrep (v : Fin n) (hv : v∈A∪B) : ∃ j : Fin d, x j=v := by
    exact ⟨e.symm ⟨v,hv⟩,by simp [x]⟩
  let U := (Finset.univ : Finset (Fin d)).filter (fun i => x i∈A)
  let W := (Finset.univ : Finset (Fin d)).filter (fun i => x i∈B)
  have ha : U.image x=A := by
    ext v
    constructor
    · intro hv
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
      exact (Finset.mem_filter.mp hi).2
    · intro hv
      obtain ⟨i,rfl⟩ := hrep v (Finset.mem_union_left B hv)
      exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩,rfl⟩
  have hb : W.image x=B := by
    ext v
    constructor
    · intro hv
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
      exact (Finset.mem_filter.mp hi).2
    · intro hv
      obtain ⟨i,rfl⟩ := hrep v (Finset.mem_union_right A hv)
      exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩,rfl⟩
  have cu : U.card=3 := by rw [← Finset.card_image_of_injective U hi,ha,ca]
  have cw : W.card=3 := by rw [← Finset.card_image_of_injective W hi,hb,cb]
  have hne : U≠W := by
    intro h; exact ne (ha.symm.trans ((congrArg (fun s => Finset.image x s) h).trans hb))
  have ph : (U,W) ∈ templates d := by
    unfold templates
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_,?_⟩,hne⟩
    · exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,cu⟩
    · exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,cw⟩
  have hx : x∈templateTuples p U W := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _,hi,ha.symm ▸ hb.symm ▸ hr⟩
  have hx' : x∈(templates d).biUnion (fun t=>templateTuples p t.1 t.2) :=
    Finset.mem_biUnion.mpr ⟨(U,W),ph,hx⟩
  refine Finset.mem_image.mpr ⟨x,hx',?_⟩
  ext v
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j,rfl⟩
    exact (e j).property
  · exact hrep v

#print axioms mem_smallEdges_of_pair
end
end OSP.Erdos827
