import StarFamilies
import Weighted
open Finset
namespace Trace
variable {n d s a b : ℕ}
lemma cross_qz (L : Lovasz) (hb : 0<b) (hs : 2*b≤s) (U V : Finset (Layer s b))
    (h : Cross U V) (hq : 0<q U) : q U≤z V := by
  have hD := D_pos hb hs
  have hE := sub_pos.mpr (D_lt_B0 hb hs)
  have hz0 := (qz_hi hb hs (q_positive hb hs hq).le).1
  have Sh := (shadow_chord L hb hs hb (show b≤s-b by omega) U).1
  rw [hz0,Jb hb hs] at Sh
  change B0 s b-D s b+(B0 s b-(B0 s b-D s b))*q U-(B0 s b-D s b)*0 ≤ _ at Sh
  have hc : (V.card:ℝ)+((bad b U).card:ℝ)≤B0 s b := by
    have H : Disjoint V (bad b U) := Finset.disjoint_left.mpr fun v hv hh => by
      obtain ⟨u,hu,hd⟩ := mem_bad _ _ _ |>.mp hh
      exact h u hu v hv hd.symm
    rw [← Nat.cast_add,← card_union_of_disjoint H]
    unfold B0; exact_mod_cast card_le_univ _
  have E := (qz_data hb hs V).2.2.2
  have hqv := (qz_data hb hs V).1.1
  apply le_of_mul_le_mul_left _ hD
  nlinarith only [Sh,hc,E,mul_nonneg hE.le hqv]
noncomputable def supportQ (B : Layer n d → Finset (Layer s b)) (t : ℝ) : Finset (Layer n d) :=
  univ.filter (fun U => t<q (B U))
noncomputable def supportZ (B : Layer n d → Finset (Layer s b)) (t : ℝ) : Finset (Layer n d) :=
  univ.filter (fun U => t<z (B U))
lemma mem_supportQ {B : Layer n d → Finset (Layer s b)} {t : ℝ} {U : Layer n d} :
    U∈supportQ B t ↔ t<q (B U) := by simp [supportQ]
lemma mem_supportZ {B : Layer n d → Finset (Layer s b)} {t : ℝ} {U : Layer n d} :
    U∈supportZ B t ↔ t<z (B U) := by simp [supportZ]
lemma support_cross (L : Lovasz) (hb : 0<b) (hs : 2*b≤s) (B : Layer n d → Finset (Layer s b))
    (h : ∀ U V, Disjoint U.val V.val → Cross (B U) (B V)) {t : ℝ} (ht : 0≤t) :
    Cross (supportQ B t) (supportQ B t) := by
  intro U hu V hv hd
  have hU := mem_supportQ.mp hu
  have hV := mem_supportQ.mp hv
  have H := cross_qz L hb hs _ _ (h U V hd) (ht.trans_lt hU)
  rw [(qz_hi hb hs (q_positive hb hs (ht.trans_lt hV)).le).1] at H
  linarith
lemma support_bad (L : Lovasz) (hb : 0<b) (hs : 2*b≤s) (B : Layer n d → Finset (Layer s b))
    (h : ∀ U V, Disjoint U.val V.val → Cross (B U) (B V)) {t : ℝ} (ht : 0≤t) :
    bad d (supportQ B t)⊆supportZ B t := by
  intro V hv
  obtain ⟨U,hu,hdis⟩ := mem_bad _ _ _ |>.mp hv
  have H := mem_supportQ.mp hu
  exact mem_supportZ.mpr (H.trans_le (cross_qz L hb hs _ _ (h U V hdis.symm) (ht.trans_lt H)))
noncomputable def Qsum (B : Layer n d → Finset (Layer s b)) := ∑ U, q (B U)
noncomputable def Zsum (B : Layer n d → Finset (Layer s b)) := ∑ U, z (B U)
lemma levels_eq (B : Layer n d → Finset (Layer s b)) (t : ℝ) :
    _root_.Layer.levels (fun U=>q (B U)) t=(supportQ B t).card ∧
    _root_.Layer.levels (fun U=>z (B U)) t=(supportZ B t).card := by
  constructor <;> simp only [_root_.Layer.levels,_root_.Layer.step,supportQ,supportZ] <;> rw [← sum_filter] <;> simp
lemma weighted_trace (L : Lovasz) (hd : 0<d) (hn : 2*d<n) (hb : 0<b) (hs : 2*b≤s)
    (B : Layer n d → Finset (Layer s b)) (h : ∀ U V, Disjoint U.val V.val → Cross (B U) (B V)) :
    Qsum B≤alpha n d ∧ (N n d/alpha n d-1)*Qsum B≤Zsum B := by
  apply _root_.Layer.weighted _ _ _ _ (fun U => (qz_data hb hs _).1) (fun U => (qz_data hb hs _).2.1)
  intro t ht
  have E := expansion L hd hn (supportQ B t) (support_cross L hb hs B h ht)
  have C := card_le_card (support_bad L hb hs B h ht)
  obtain ⟨hq,hz⟩ := levels_eq B t
  rw [hq,hz]
  exact ⟨E.1,E.2.1.trans (by exact_mod_cast C)⟩
lemma sum_qz (hb : 0<b) (hs : 2*b≤s) (B : Layer n d → Finset (Layer s b)) :
    0≤Qsum B ∧ 0≤Zsum B ∧ Qsum B+Zsum B≤N n d := by
  unfold Qsum Zsum N
  refine ⟨sum_nonneg (fun U _ => (qz_data hb hs _).1.1),sum_nonneg (fun U _ => (qz_data hb hs _).2.1.1),?_⟩
  rw [← sum_add_distrib]
  calc _ ≤ ∑ _U : Layer n d, (1:ℝ) := sum_le_sum fun U _ => (qz_data hb hs _).2.2.1
       _ = _ := by simp
end Trace
