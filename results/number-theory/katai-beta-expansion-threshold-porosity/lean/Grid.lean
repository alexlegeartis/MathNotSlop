import Porosity
import Inside
open Set Filter MeasureTheory
open scoped ENNReal Topology BigOperators
namespace Katai
noncomputable section

def Covers (E : Set ℝ) (s : ℝ) (F : Finset ℝ) : Prop :=
  ∀ x∈E,∃ a∈F,x∈Icc a (a+s)

def Within (F : Finset ℝ) (M s : ℝ) : Prop :=
  ∀ a∈F,0≤a ∧ a+s≤M

theorem grid_cover {a w x : ℝ} {N : ℕ} (hw : 0<w) (hN : 0<N)
    (hx : x∈Icc a (a+(N:ℝ)*w)) :
    ∃ i : Fin N,x∈Icc (a+(i.val:ℝ)*w) (a+((i.val:ℝ)+1)*w) := by
  by_cases he : x=a+(N:ℝ)*w
  · have hn : N-1<N := Nat.sub_lt hN (by norm_num)
    refine ⟨⟨N-1,hn⟩,?_⟩
    have hh : ((N-1:ℕ):ℝ)+1=N := by exact_mod_cast Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hN.ne')
    change a+((N-1:ℕ):ℝ)*w≤x ∧ x≤a+(((N-1:ℕ):ℝ)+1)*w
    rw [he,hh]
    exact ⟨by nlinarith only [congrArg (fun z : ℝ=>z*w) hh,hw],le_rfl⟩
  · let k := ⌊(x-a)/w⌋₊
    have hnon : 0≤(x-a)/w := div_nonneg (sub_nonneg.mpr hx.1) hw.le
    have hlt : (x-a)/w<(N:ℝ) := (div_lt_iff₀ hw).mpr (by linarith [lt_of_le_of_ne hx.2 he])
    have hle : (k:ℝ)≤(x-a)/w := Nat.floor_le hnon
    have hK : k<N := by exact_mod_cast hle.trans_lt hlt
    have hh : (x-a)/w<(k:ℝ)+1 := Nat.lt_floor_add_one _
    refine ⟨⟨k,hK⟩,?_⟩
    have h1 := (le_div_iff₀ hw).mp hle
    have h2 := (div_lt_iff₀ hw).mp hh
    exact ⟨by change a+(k:ℝ)*w≤x; linarith,by change x≤a+((k:ℝ)+1)*w; linarith⟩

theorem subdivide_hole {E : Set ℝ} {a s u v : ℝ} {N : ℕ}
    (hs : 0<s) (hN : 2≤N) (hu : a≤u) (hv : v≤a+s)
    (hwide : 3*(s/(N:ℝ))<v-u) (hd : Disjoint (Ioo u v) E) :
    ∃ F : Finset ℝ,F.card≤N-1 ∧ Covers (E∩Icc a (a+s)) (s/(N:ℝ)) F ∧
      ∀ l∈F,a≤l ∧ l+s/(N:ℝ)≤a+s := by
  let w := s/(N:ℝ)
  have hNp : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hw : 0<w := div_pos hs hNp
  have he : a+s=a+(N:ℝ)*w := by unfold w; field_simp
  obtain ⟨k,hk⟩ := closed_cell_in_hole hw he hu hv hwide
  let I : Finset (Fin N) := Finset.univ.erase k
  let F : Finset ℝ := I.image (fun i : Fin N=>a+(i.val:ℝ)*w)
  have hI : I.card=N-1 := by simp [I]
  refine ⟨F,Finset.card_image_le.trans_eq hI,?_,?_⟩
  · intro x hx
    have hxp : x∈Icc a (a+(N:ℝ)*w) := by rw [←he]; exact hx.2
    obtain ⟨i,hi⟩ := grid_cover hw (show 0<N by omega) hxp
    have hine : i≠k := by
      intro h; subst i
      exact Set.disjoint_left.mp hd (hk hi) hx.1
    have himem : i∈I := Finset.mem_erase.mpr ⟨hine,Finset.mem_univ _⟩
    refine ⟨a+(i.val:ℝ)*w,Finset.mem_image.mpr ⟨i,himem,rfl⟩,hi.1,?_⟩
    change x≤a+(i.val:ℝ)*w+w
    linarith [hi.2]
  · intro l hl
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hl
    have hiN : (i.val:ℝ)+1≤(N:ℝ) := by exact_mod_cast (Nat.succ_le_of_lt i.isLt)
    have hcast : 0≤(i.val:ℝ) := Nat.cast_nonneg _
    refine ⟨by nlinarith [mul_nonneg hcast hw.le],?_⟩
    change a+(i.val:ℝ)*w+w≤a+s
    rw [he]
    nlinarith [mul_le_mul_of_nonneg_right hiN hw.le]

theorem porous_subdivide {E : Set ℝ} {M c a s : ℝ} {N : ℕ}
    (por : UniformPorous E M c) (hN : 2≤N) (hsmall : (N:ℝ)⁻¹<c/3)
    (ha : 0≤a) (hs : 0<s) (hbound : a+s≤M) :
    ∃ F : Finset ℝ,F.card≤N-1 ∧ Covers (E∩Icc a (a+s)) (s/(N:ℝ)) F ∧ Within F M (s/(N:ℝ)) := by
  obtain ⟨u,v,hu,hv,hlen,hd⟩ := por a (a+s) ha (by linarith) hbound
  have hwidth : 3*(s/(N:ℝ))<v-u := by
    have h := mul_lt_mul_of_pos_right hsmall hs
    rw [show a+s-a=s by ring] at hlen
    rw [div_eq_mul_inv]
    linarith only [h,hlen]
  obtain ⟨F,hF,hcov,hwithin⟩ := subdivide_hole hs hN hu hv hwidth hd
  refine ⟨F,hF,hcov,?_⟩
  intro l hl
  have h := hwithin l hl
  exact ⟨ha.trans h.1,h.2.trans hbound⟩

def gridWidth (M : ℝ) (N j : ℕ) : ℝ := M/(N:ℝ)^j

theorem gridWidth_pos {M : ℝ} (hM : 0<M) {N : ℕ} (hN : 0<N) (j : ℕ) :
    0<gridWidth M N j := div_pos hM (pow_pos (by exact_mod_cast hN) _)

theorem gridWidth_succ {M : ℝ} (N j : ℕ) :
    gridWidth M N (j+1)=gridWidth M N j/(N:ℝ) := by unfold gridWidth; rw [pow_succ,div_div]

theorem level_covers {E : Set ℝ} {M c : ℝ} (hM : 0<M) (hE : E⊆Icc 0 M)
    (por : UniformPorous E M c) {N : ℕ} (hN : 2≤N) (hsmall : (N:ℝ)⁻¹<c/3)
    (j : ℕ) :
    ∃ F : Finset ℝ,F.card≤(N-1)^j ∧ Covers E (gridWidth M N j) F ∧ Within F M (gridWidth M N j) := by
  induction j with
  | zero =>
    refine ⟨{0},by simp,?_,?_⟩
    · intro x hx
      exact ⟨0,Finset.mem_singleton_self _,by simpa [gridWidth] using hE hx⟩
    · intro a ha
      have he : a=0 := Finset.mem_singleton.mp ha
      subst a
      simp [gridWidth]
  | succ j ih =>
    obtain ⟨A,hA,hcov,hwithin⟩ := ih
    let s := gridWidth M N j
    have hs : 0<s := gridWidth_pos hM (show 0<N by omega) j
    have hex (a : ℝ) (ha : a∈A) :
        ∃ F : Finset ℝ,F.card≤N-1 ∧ Covers (E∩Icc a (a+s)) (s/(N:ℝ)) F ∧ Within F M (s/(N:ℝ)) :=
      porous_subdivide por hN hsmall (hwithin a ha).1 hs (hwithin a ha).2
    let child : ℝ→Finset ℝ := fun a=>if h : a∈A then (hex a h).choose else ∅
    have hc (a : ℝ) (ha : a∈A) : (child a).card≤N-1 ∧
        Covers (E∩Icc a (a+s)) (s/(N:ℝ)) (child a) ∧ Within (child a) M (s/(N:ℝ)) := by
      simpa only [child,dif_pos ha] using (hex a ha).choose_spec
    let F := A.biUnion child
    have hcard : F.card≤(N-1)^(j+1) := by
      calc
        F.card≤A.card*(N-1) := Finset.card_biUnion_le_card_mul _ _ _ (fun a ha=>(hc a ha).1)
        _ ≤ (N-1)^j*(N-1) := Nat.mul_le_mul_right _ hA
        _ = _ := (pow_succ _ _).symm
    refine ⟨F,hcard,?_,?_⟩
    · rw [gridWidth_succ]
      intro x hx
      obtain ⟨a,ha,hxa⟩ := hcov x hx
      obtain ⟨l,hl,hxl⟩ := (hc a ha).2.1 x ⟨hx,hxa⟩
      exact ⟨l,Finset.mem_biUnion.mpr ⟨a,ha,hl⟩,hxl⟩
    · rw [gridWidth_succ]
      intro l hl
      obtain ⟨a,ha,hl'⟩ := Finset.mem_biUnion.mp hl
      exact (hc a ha).2.2 l hl'

#print axioms level_covers
end
end Katai
