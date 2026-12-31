import FiniteMetric
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
noncomputable section
open Finset Set Function
namespace BCZ

abbrev Cube (d:ℕ) := {a:Fin d→ℝ // ∀ i,0≤a i∧a i≤1}

def coordLen {d:ℕ} (a:Cube d) (i:Fin d) : ℝ :=
  1+(2*((i.val:ℝ)+1)+a.val i)/(10*((d:ℝ)+1))

theorem coordLen_range {d:ℕ} (a:Cube d) (i:Fin d) :
    1<coordLen a i ∧ coordLen a i<3/2 := by
  have H := a.property i
  have hi : (i.val:ℝ)<d := by exact_mod_cast i.isLt
  have hpos : 0<10*((d:ℝ)+1) := by positivity
  unfold coordLen
  constructor
  · have H' : 0<(2*((i.val:ℝ)+1)+a.val i)/(10*((d:ℝ)+1)) := by
      exact div_pos (by linarith [show 0≤(i.val:ℝ) by positivity,H.1]) hpos
    linarith
  · have H' : (2*((i.val:ℝ)+1)+a.val i)/(10*((d:ℝ)+1)) < 1/2 :=
      (div_lt_iff₀ hpos).mpr (by linarith [H.2,hi])
    linarith

theorem coordLen_decode {d:ℕ} (a b:Cube d) (i j:Fin d)
    (h:coordLen a i=coordLen b j) : i=j∧a.val i=b.val j := by
  unfold coordLen at h
  have H : 2*((i.val:ℝ)+1)+a.val i=2*((j.val:ℝ)+1)+b.val j := by
    have H' : (2*((i.val:ℝ)+1)+a.val i)/(10*((d:ℝ)+1))=(2*((j.val:ℝ)+1)+b.val j)/(10*((d:ℝ)+1)) := by linarith
    exact (div_left_inj' (show 10*((d:ℝ)+1)≠0 by positivity)).mp H'
  have hi := a.property i
  have hj := b.property j
  have he : i=j := by
    apply Fin.ext
    by_contra hn
    rcases lt_or_gt_of_ne hn with hlt|hlt
    · have hlt' : (i.val:ℝ)+1≤j.val := by exact_mod_cast (show i.val+1≤j.val by omega)
      linarith
    · have hlt' : (j.val:ℝ)+1≤i.val := by exact_mod_cast (show j.val+1≤i.val by omega)
      linarith
  subst j
  exact ⟨rfl,by linarith⟩

-- Coordinate edges emanate from vertex 0 to vertices 1,...,d.
-- The edge to vertex d+1 is the unique length-one edge; all other
-- edges are length 3/2. The separated coordinate intervals encode
-- all coordinates even up to similarity.
def markLen {d n:ℕ} (a:Cube d) (i j:Fin n) : ℝ :=
  if i=j then 0 else
    if min i.val j.val=0 ∧ max i.val j.val=d+1 then 1 else
      if h: min i.val j.val=0 ∧ 0<max i.val j.val ∧ max i.val j.val≤d then
        coordLen a ⟨max i.val j.val-1,by omega⟩
      else 3/2

theorem markLen_self {d n:ℕ} (a:Cube d) (i:Fin n) : markLen a i i=0 := by simp [markLen]

theorem markLen_symm {d n:ℕ} (a:Cube d) (i j:Fin n) : markLen a i j=markLen a j i := by
  unfold markLen
  by_cases h:i=j
  · subst j; rfl
  · have h' : j≠i := Ne.symm h
    simp only [if_neg h,if_neg h']
    simp only [min_comm j.val i.val,max_comm j.val i.val]

theorem markLen_bounds {d n:ℕ} (a:Cube d) {i j:Fin n} (h:i≠j) :
    1≤markLen a i j ∧ markLen a i j≤3/2 := by
  unfold markLen; rw [if_neg h]; split
  · norm_num
  · split
    · exact ⟨(coordLen_range _ _).1.le,(coordLen_range _ _).2.le⟩
    · norm_num

theorem markLen_nonneg {d n:ℕ} (a:Cube d) (i j:Fin n) : 0≤markLen a i j := by
  by_cases h:i=j
  · subst j; rw [markLen_self]
  · linarith [(markLen_bounds a h).1]

def markerPD {d n:ℕ} (a:Cube d) : PD (Fin n) where
  d := markLen a
  self := markLen_self a
  symm := markLen_symm a
  tri x y z := by
    by_cases h1:x=y
    · subst y; rw [markLen_self,zero_add]
    by_cases h2:y=z
    · subst z; rw [markLen_self,add_zero]
    by_cases h3:x=z
    · subst z; rw [markLen_self]; exact add_nonneg (markLen_nonneg _ _ _) (markLen_nonneg _ _ _)
    · linarith [(markLen_bounds a h1).1,(markLen_bounds a h2).1,(markLen_bounds a h3).2]

theorem marker_sep {d n:ℕ} (a:Cube d) : (markerPD (n:=n) a).Separating := by
  intro i j h
  by_contra hn
  change markLen a i j=0 at h
  linarith [(markLen_bounds a hn).1]

theorem marker_strict {d n:ℕ} (a:Cube d) {x y z:Fin n} (h1:x≠z) (h2:z≠y) (h3:x≠y) :
    (markerPD a).d x y < (markerPD a).d x z+(markerPD a).d z y := by
  change markLen a x y<markLen a x z+markLen a z y
  linarith [(markLen_bounds a h1).1,(markLen_bounds a h2).1,(markLen_bounds a h3).2]

theorem marker_diam_bound {d n:ℕ} (a:Cube d) (i j:Fin n) :
    (markerPD a).d i j≤3/2 := by
  by_cases h:i=j
  · subst j; rw [(markerPD a).self]; norm_num
  · exact (markLen_bounds a h).2

theorem min_edge {d n:ℕ} (a:Cube d) (hn:d+2≤n) :
    ∃ i j:Fin n,i≠j∧markLen a i j=1 := by
  let i:Fin n := ⟨0,by omega⟩
  let j:Fin n := ⟨d+1,by omega⟩
  have h:i≠j := by intro h; have H:=congrArg Fin.val h; dsimp [i,j] at H; omega
  refine ⟨i,j,h,?_⟩
  unfold markLen; rw [if_neg h]
  simp [i,j]

theorem coordinate_edge {d n:ℕ} (a:Cube d) (hn:d+2≤n) (k:Fin d) :
    ∃ i j:Fin n,i≠j∧markLen a i j=coordLen a k := by
  let i:Fin n := ⟨0,by omega⟩
  let j:Fin n := ⟨k.val+1,by have := k.isLt; omega⟩
  have h:i≠j := by intro h; have H:=congrArg Fin.val h; dsimp [i,j] at H; omega
  refine ⟨i,j,h,?_⟩
  unfold markLen; rw [if_neg h]
  have hspecial : ¬(min i.val j.val=0 ∧ max i.val j.val=d+1) := by
    dsimp [i,j]; simp only [zero_min,zero_max,true_and]
    have := k.isLt; omega
  rw [if_neg hspecial]
  have hc : min i.val j.val=0 ∧ 0<max i.val j.val ∧ max i.val j.val≤d := by
    dsimp [i,j]; simp only [zero_min,zero_max,true_and]
    have := k.isLt; omega
  rw [dif_pos hc]
  congr 1

theorem markLen_decode {d n:ℕ} (a b:Cube d) (i:Fin d) {x y:Fin n}
    (h:markLen b x y=coordLen a i) : a.val i=b.val i := by
  by_cases he:x=y
  · subst y; rw [markLen_self] at h; linarith [(coordLen_range a i).1]
  unfold markLen at h
  rw [if_neg he] at h
  split at h
  · linarith [(coordLen_range a i).1]
  · split at h
    · obtain ⟨he,hv⟩ := coordLen_decode b a _ i h
      rw [he] at hv; exact hv.symm
    · linarith [(coordLen_range a i).2]

-- Any similarity between two scaled markers recovers all parameters;
-- the positive scales must agree because both unscaled minima are 1.
theorem marker_similarity_decode {d n m:ℕ} (a b:Cube d) (hn:d+2≤n) (hm:d+2≤m)
    (s t:ℝ) (hs:0<s) (ht:0<t) (e:Fin n≃Fin m)
    (he:∀ x y,s*markLen a x y=t*markLen b (e x) (e y)) :
    s=t∧n=m∧a=b := by
  have hst : s=t := by
    obtain ⟨i,j,hij,hi⟩ := min_edge a hn
    have H := he i j
    rw [hi,mul_one] at H
    have H' := mul_le_mul_of_nonneg_left (markLen_bounds b (fun h=>hij (e.injective h))).1 ht.le
    have ht_le : t≤s := by linarith
    obtain ⟨u,v,huv,hu⟩ := min_edge b hm
    have H := he (e.symm u) (e.symm v)
    rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply,hu,mul_one] at H
    have H'' := mul_le_mul_of_nonneg_left (markLen_bounds a (fun h=>huv (e.symm.injective h))).1 hs.le
    exact le_antisymm (by linarith) ht_le
  have hnm : n=m := by simpa using Fintype.card_congr e
  refine ⟨hst,hnm,Subtype.ext ?_⟩
  funext k
  obtain ⟨i,j,hij,hi⟩ := coordinate_edge a hn k
  have H := he i j
  rw [hi,← hst] at H
  have H' := (mul_left_cancel₀ hs.ne' H).symm
  exact markLen_decode a b k H'

end BCZ
