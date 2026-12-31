import ProfileResults
import Mathlib.Data.Sym.Card
open scoped BigOperators
open Finset Matrix
namespace CrossOddtown
variable {F : Type*} [Field F]

def powLeft {a c : Type*} (U : Matrix a c F) (s : ℕ) : Matrix a (Fin s → c) F :=
  fun i t => ∏ h, U i (t h)
def powRight {b c : Type*} (V : Matrix c b F) (s : ℕ) : Matrix (Fin s → c) b F :=
  fun t j => ∏ h, V (t h) j

theorem pow_factor {a b c : Type*} [Fintype c]
    (U : Matrix a c F) (V : Matrix c b F) (s : ℕ) :
    entryPow (U*V) s = powLeft U s * powRight V s := by
  classical
  ext i j
  change (∑ t, U i t * V t j)^s = ∑ t : Fin s → c, (∏ h, U i (t h)) * ∏ h, V (t h) j
  rw [Fintype.sum_pow]
  simp only [Finset.prod_mul_distrib]

theorem compressed_rank {a b c d : Type*} [Fintype b] [Fintype c] [Fintype d]
    (U : Matrix a c F) (V : Matrix c b F) (g : c→d) (W : Matrix a d F)
    (H : ∀ i j, U i j = W i (g j)) : (U*V).rank ≤ Fintype.card d := by
  classical
  let V' : Matrix d b F := fun t j => ∑ q : c, if g q=t then V q j else 0
  have he : U*V = W*V' := by
    ext i j
    change (∑ q : c, U i q * V q j) = ∑ t : d, W i t * ∑ q : c, if g q=t then V q j else 0
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro q _
    have ht (t : d) : W i t * (if g q=t then V q j else 0) =
        if t=g q then U i q * V q j else 0 := by
      by_cases h : t=g q
      · subst t; simp [H]
      · simp [h, Ne.symm h]
    simp only [ht]
    simp
  rw [he]
  exact (Matrix.rank_mul_le_left W V').trans W.rank_le_card_width

def toSym {c : Type*} (s : ℕ) (t : Fin s → c) : Sym c s :=
  ⟨(univ : Finset (Fin s)).val.map t,by simp⟩

theorem rank_pow_binomial_factor {a b c : Type*} [Fintype b] [Fintype c]
    (U : Matrix a c F) (V : Matrix c b F) (s : ℕ) :
    (entryPow (U*V) s).rank ≤ (Fintype.card c+s-1).choose s := by
  classical
  let W : Matrix a (Sym c s) F := fun i m => (m.1.map (U i)).prod
  rw [pow_factor, ← Sym.card_sym_eq_choose (α:=c) s]
  apply compressed_rank (powLeft U s) (powRight V s) (toSym s) W
  intro i t
  change (∏ h, U i (t h)) = (((univ : Finset (Fin s)).val.map t).map (U i)).prod
  rw [Multiset.map_map, Finset.prod_map_val]
  rfl

theorem rank_pow_binomial {a b : Type*} [Fintype a] [Fintype b]
    (A : Matrix a b F) (s : ℕ) : (entryPow A s).rank ≤ (A.rank+s-1).choose s := by
  obtain ⟨U,V,h⟩ := rank_factorization A
  calc
    (entryPow A s).rank = (entryPow (U*V) s).rank := by rw [← h]
    _ ≤ (A.rank+s-1).choose s := by simpa using rank_pow_binomial_factor U V s

abbrev Sparse (c : Type*) [DecidableEq c] (s : ℕ) :=
  {S : Finset c // 1≤S.card ∧ S.card≤s}

theorem sparse_card (c : Type*) [Fintype c] [DecidableEq c] (s : ℕ) :
    Fintype.card (Sparse c s) = ∑ j ∈ Icc 1 s, (Fintype.card c).choose j := by
  classical
  let E : Sparse c s ≃ (Σ j : {j // j∈Icc 1 s}, {S // S ∈ (univ : Finset c).powersetCard j.1}) :=
    { toFun := fun S => ⟨⟨S.1.card,mem_Icc.mpr S.2⟩,⟨S.1,mem_powersetCard.mpr ⟨subset_univ _,rfl⟩⟩⟩
      invFun := fun jS => ⟨jS.2.1,by
        have h := (mem_powersetCard.mp jS.2.2).2
        rw [h]; exact mem_Icc.mp jS.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun jS => by
        rcases jS with ⟨⟨j,hj⟩,⟨S,hS⟩⟩
        have he : S.card=j := (mem_powersetCard.mp hS).2
        subst j
        rfl }
  rw [Fintype.card_congr E,Fintype.card_sigma]
  simp only [Fintype.card_coe,card_powersetCard,card_univ]
  exact Finset.sum_attach _ _

noncomputable def toSparse {c : Type*} [DecidableEq c] {s : ℕ} (hs : 0<s) (t : Fin s→c) :
    Sparse c s :=
  ⟨univ.image t,⟨card_pos.mpr ⟨t ⟨0,hs⟩,mem_image.mpr ⟨⟨0,hs⟩,mem_univ _,rfl⟩⟩,
    (card_image_le).trans (by simp)⟩⟩

theorem prod_bool_image {a c : Type*} [DecidableEq c] {s : ℕ}
    (U : Matrix a c F) (H : ∀ i j, U i j = 0 ∨ U i j=1) (i : a) (t : Fin s→c) :
    (∏ h, U i (t h)) = ∏ j ∈ univ.image t, U i j := by
  classical
  by_cases h : ∀ u, U i (t u)=1
  · have hl : (∏ u, U i (t u))=1 := Finset.prod_eq_one fun u _ => h u
    have hr : (∏ j ∈ univ.image t, U i j)=1 := Finset.prod_eq_one fun j hj => by
      obtain ⟨u,_,rfl⟩ := mem_image.mp hj
      exact h u
    rw [hl,hr]
  · push Not at h
    obtain ⟨u,hu⟩ := h
    have hz : U i (t u)=0 := (H i (t u)).resolve_right hu
    rw [Finset.prod_eq_zero (mem_univ u) hz,
        Finset.prod_eq_zero (mem_image.mpr ⟨u,mem_univ _,rfl⟩) hz]

theorem rank_pow_boolean_factor {a b c : Type*} [Fintype b] [Fintype c]
    (U : Matrix a c F) (V : Matrix c b F) (H : ∀ i j, U i j=0 ∨ U i j=1)
    (s : ℕ) (hs : 0<s) :
    (entryPow (U*V) s).rank ≤ ∑ j ∈ Icc 1 s, (Fintype.card c).choose j := by
  classical
  let W : Matrix a (Sparse c s) F := fun i S => ∏ j∈S.1, U i j
  rw [pow_factor, ← sparse_card c s]
  apply compressed_rank (powLeft U s) (powRight V s) (toSparse hs) W
  intro i t
  exact prod_bool_image U H i t

end CrossOddtown

