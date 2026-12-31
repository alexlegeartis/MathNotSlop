import MixNorm
open scoped BigOperators
open Set Function
namespace Kontorovich
noncomputable section

/-- Zero-extension of a genuine prefix, with no restriction on the history. -/
def padPrefix {m : ℕ} (i : Coord m) (z : PrefixWord i) : BlockWord m :=
  fun r=>(if h : num (r,false)≤num i then z ⟨(r,false),h⟩ else false,
    if h : num (r,true)≤num i then z ⟨(r,true),h⟩ else false)

theorem padPrefix_left {m : ℕ} (i : Coord m) (z : PrefixWord i) :
    prefixBits i (padPrefix i z)=z := by
  funext k
  rcases k with ⟨⟨r,b⟩,hk⟩
  cases b <;> simp [prefixBits,padPrefix,bit,hk]

theorem prefixBits_surjective {m : ℕ} (i : Coord m) : Surjective (prefixBits i) :=
  fun z=>⟨padPrefix i z,padPrefix_left i z⟩

theorem genuine_prefix_positive {m : ℕ} {w : Weight (BlockWord m)} (hw : FullSupport w)
    (i : Coord m) (p : PrefixWord i) : 0<pushWeight w (prefixBits i) p := by
  rw [←padPrefix_left i p]
  exact push_pos_fiber hw _ _

def agreesBeforePrefix {m : ℕ} (i : Coord m) (p q : PrefixWord i) : Prop :=
  ∀k : {k : Coord m // num k≤num i}, num k.val<num i→p k=q k

theorem before_equiv {m : ℕ} (i : Coord m) (h k : BlockWord m) :
    agreesBeforePrefix i (prefixBits i h) (prefixBits i k) ↔ SameBefore i h k := by
  constructor
  · intro H j hj
    exact H ⟨j,hj.le⟩ hj
  · intro H j hj
    exact H j.val hj

def historySuffixLaw {m : ℕ} (w : Weight (BlockWord m)) (i j : Coord m) (p : PrefixWord i) :
    Weight (SuffixWord j) :=
  pushWeight (conditional w (prefixBits i) p) (suffixBits j)

/-- Maximize literally over genuine prefix histories sharing the earlier
coordinates, not over a restricted collection of full word extensions. -/
def genuineValues {m : ℕ} (w : Weight (BlockWord m)) (i j : Coord m) : Finset ℝ := by
  classical
  exact (Finset.univ.filter (fun pq : PrefixWord i × PrefixWord i=>agreesBeforePrefix i pq.1 pq.2)).image
    (fun pq=>tv (historySuffixLaw w i j pq.1) (historySuffixLaw w i j pq.2))

theorem genuineValues_eq {m : ℕ} (w : Weight (BlockWord m)) (i j : Coord m) :
    genuineValues w i j=etaValues w i j := by
  classical
  ext t
  rw [eta_mem]
  simp only [genuineValues,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨⟨p,q⟩,H,he⟩
    refine ⟨padPrefix i p,padPrefix i q,?_,?_⟩
    · apply (before_equiv i _ _).mp
      rw [padPrefix_left,padPrefix_left]
      exact H
    · unfold sourceEtaRaw sourceSuffixLaw
      rw [padPrefix_left,padPrefix_left]
      exact he
  · rintro ⟨h,k,H,he⟩
    exact ⟨(prefixBits i h,prefixBits i k),(before_equiv i h k).mpr H,he⟩

theorem genuine_eta_max {m : ℕ} (w : Weight (BlockWord m)) (i j : Coord m) :
    etaBar w i j=(genuineValues w i j).max' (by rw [genuineValues_eq]; exact etaValues_nonempty w i j) := by
  simp [etaBar,genuineValues_eq]

theorem one_le_mixNorm {m : ℕ} (w : Weight (BlockWord m)) : 1≤mixNorm w := by
  unfold mixNorm
  exact Finset.le_max' _ _ (by simp [rows])

theorem inserted_row_already_attained (m : ℕ) (hm : 0<m) :
    rows (mu m)=Finset.univ.image (rowSum (mu m)) := by
  classical
  unfold rows
  apply Finset.insert_eq_of_mem
  refine Finset.mem_image.mpr ⟨(⟨0,hm⟩,true),Finset.mem_univ _,?_⟩
  simp [row_formula]

end
end Kontorovich
