import WeightedTrace
import OptPoint
open Finset
namespace Trace
variable {n d s a b : ℕ}
lemma gain_chord (L : Lovasz) (ha : 0<a) (hab : a<b) (hs : 2*b≤s)
    (B : Finset (Layer s b)) :
    gain a B ≤ H s a b+(G s a b-H s a b)*q B-H s a b*z B ∧
    (gain a B=H s a b+(G s a b-H s a b)*q B-H s a b*z B →
      B=∅ ∨ B=univ ∨ ∃ i : Fin s, B=star i) := by
  have hb : 0<b := by omega
  have Sh := shadow_chord L hb hs ha (show a≤s-b by omega) B
  have Ddata := (qz_data hb hs B).2.2.2
  unfold gain H G
  refine ⟨?_,fun E => ?_⟩
  · linarith only [Sh.1,Ddata]
  · apply Sh.2 (by omega)
    linarith only [E,Ddata]
lemma G_pos (hab : a<b) (hs : 2*b≤s) : 0<G s a b := by
  have hh := layer_card_lt hab hs
  unfold G A0 B0; exact sub_pos.mpr (by exact_mod_cast hh)
lemma sum_gain_bound (L : Lovasz) (ha : 0<a) (hab : a<b) (hs : 2*b≤s)
    (B : Layer n d → Finset (Layer s b)) :
    ∑ U, gain a (B U) ≤ N n d*H s a b+(G s a b-H s a b)*Qsum B-H s a b*Zsum B := by
  have E := sum_le_sum (s:=univ) (fun U _ => (gain_chord L ha hab hs (B U)).1)
  simp only [sum_sub_distrib,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum] at E
  exact E
lemma q_at_empty (hb : 0<b) (hs : 2*b≤s) : q (∅ : Finset (Layer s b))=0 :=
  (qz_lo hb hs (by simpa using (D_pos hb hs).le)).1
lemma q_at_full (hb : 0<b) (hs : 2*b≤s) : q (univ : Finset (Layer s b))=1 := by
  have h : D s b≤((univ : Finset (Layer s b)).card:ℝ) := by simpa [B0] using (D_lt_B0 hb hs).le
  rw [(qz_hi hb hs h).2,card_univ,← B0,div_self (sub_pos.mpr (D_lt_B0 hb hs)).ne']
lemma q_at_star (hb : 0<b) (hs : 2*b≤s) (i : Fin s) : q (star (k:=b) i)=0 := by
  apply (qz_lo hb hs ?_).1
  simp [D,star_count i hb]
lemma q_eq1_full (hb : 0<b) (hs : 2*b≤s) (B : Finset (Layer s b)) (h : q B=1) : B=univ := by
  have hP : 0<q B := by rw [h]; norm_num
  have hz0 := (qz_hi hb hs (q_positive hb hs hP).le).1
  have E := (qz_data hb hs B).2.2.2
  rw [h,hz0,mul_one,mul_zero,sub_zero] at E
  have hb' : (B.card:ℝ)=B0 s b := by linarith
  apply eq_of_subset_of_card_le (subset_univ _)
  rw [card_univ]
  unfold B0 at hb'; exact_mod_cast hb'.ge
lemma q_sum_support (hb : 0<b) (hs : 2*b≤s)
    (B : Layer n d → Finset (Layer s b)) : Qsum B≤(supportQ B 0).card := by
  unfold Qsum
  rw [← sum_filter_add_sum_filter_not univ (fun U => 0<q (B U)) (fun U => q (B U))]
  have e : ∑ x ∈ univ.filter (fun U => ¬0<q (B U)), q (B x)=0 := by
    refine sum_eq_zero fun U hu => ?_
    have hh := (mem_filter.mp hu).2
    exact le_antisymm (le_of_not_gt hh) (qz_data hb hs _).1.1
  rw [e,add_zero]
  calc
    _ ≤ ∑ _U ∈ supportQ B 0, (1:ℝ) := sum_le_sum fun U _ => (qz_data hb hs _).1.2
    _ = _ := by simp
lemma Q_binary_eq (hb : 0<b) (hs : 2*b≤s)
    (B : Layer n d → Finset (Layer s b)) (h : ∀ U, q (B U)=0 ∨ q (B U)=1) :
    Qsum B=(supportQ B 0).card := by
  rw [← (levels_eq B 0).1]
  unfold Qsum _root_.Layer.levels _root_.Layer.step
  refine sum_congr rfl fun U _ => ?_
  rcases h U with h|h <;> simp [h]
lemma strict_binary_expansion (L : Lovasz) (hd : 0<d) (hn : 2*d<n) (hb : 0<b) (hs : 2*b≤s)
    (B : Layer n d → Finset (Layer s b)) (hC : ∀ U V, Disjoint U.val V.val → Cross (B U) (B V))
    (h : ∀ U, q (B U)=0 ∨ q (B U)=1) (h0 : 0<Qsum B) (h1 : Qsum B<alpha n d) :
    (N n d/alpha n d-1)*Qsum B<Zsum B := by
  let T := supportQ B 0
  have E : Qsum B=(T.card:ℝ) := Q_binary_eq hb hs B h
  have hex := expansion L hd hn T (support_cross L hb hs B hC le_rfl)
  rw [E] at h0 h1 ⊢
  have HS : ((bad d T).card:ℝ) ≤ Zsum B := by
    calc
      _ = ∑ _U ∈ bad d T, (1:ℝ) := by simp
      _ ≤ ∑ U ∈ bad d T, z (B U) := sum_le_sum fun V hv => by
        obtain ⟨U,hu,hUV⟩ := mem_bad _ _ _ |>.mp hv
        have hU := mem_supportQ.mp hu
        have E' : q (B U)=1 := by rcases h U with he|he <;> linarith
        have H := cross_qz L hb hs _ _ (hC U V hUV.symm) hU
        linarith
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun U _ _ => (qz_data hb hs _).2.1.1
  exact (hex.2.2.1 (by exact_mod_cast h0) h1).trans_le HS
lemma sums_zero (hb : 0<b) (hs : 2*b≤s) (B : Layer n d → Finset (Layer s b))
    (hq : Qsum B=0) (hz : Zsum B=0) :
    ∀ U, q (B U)=0 ∧ z (B U)=0 := by
  intro U
  have Hq := single_le_sum (f:=fun U=>q (B U)) (fun U _ => (qz_data hb hs _).1.1) (mem_univ U)
  have Hz := single_le_sum (f:=fun U=>z (B U)) (fun U _ => (qz_data hb hs _).2.1.1) (mem_univ U)
  change q (B U)≤Qsum B at Hq
  change z (B U)≤Zsum B at Hz
  exact ⟨le_antisymm (by linarith) (qz_data hb hs _).1.1, le_antisymm (by linarith) (qz_data hb hs _).2.1.1⟩
lemma interior_by_Q (L : Lovasz) (hd : 0<d) (hn : 2*d<n) (ha : 0<a) (hab : a<b) (hs : 2*b≤s)
    (B : Layer n d → Finset (Layer s b))
    (hc : ∀ U V, Disjoint U.val V.val → Cross (B U) (B V)) (hQ : Qsum B=alpha n d) :
    ∃ i : Fin n, (complete B : Family n d s a b)=inStar i := by
  have hb : 0<b := by omega
  let T := supportQ B 0
  have hex := expansion L hd hn T (support_cross L hb hs B hc le_rfl)
  have hTc : (T.card:ℝ)=alpha n d := le_antisymm hex.1 (by rw [← hQ]; exact q_sum_support hb hs B)
  obtain ⟨i,hi⟩ := hex.2.2.2 hTc
  have sumT : ∑ U∈T,q (B U)=Qsum B := by
    unfold Qsum
    refine sum_subset (subset_univ T) ?_
    intro U _ hu
    have H : ¬0<q (B U) := fun h=>hu (mem_supportQ.mpr h)
    exact le_antisymm (le_of_not_gt H) (qz_data hb hs _).1.1
  have hOne : ∀ U∈T, q (B U)=1 := by
    have hE : ∑ U∈T,q (B U)=∑ _U∈T,(1:ℝ) := by rw [sumT,hQ,sum_const,nsmul_eq_mul]; simpa using hTc.symm
    exact (sum_eq_sum_iff_of_le (fun U _ => (qz_data hb hs _).1.2)).mp hE
  have hFull : ∀ U∈T, B U=univ := fun U hu => q_eq1_full hb hs _ (hOne U hu)
  have hB : B=(inStar (s:=s) (b:=b) i : Family n d s a b).2 := by
    funext V
    by_cases h : i∈V.val
    · have hV : V∈T := by rw [hi]; exact mem_star _ _ |>.mpr h
      simp [inStar,h,hFull V hV]
    · have E := outside_nbr hd hn V i h
      obtain ⟨U,hu,hUV⟩ := E
      have hU : U∈T := by rwa [hi]
      have hcross := hc U V hUV
      rw [hFull U hU] at hcross
      have hv : B V=∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro v hv
        obtain ⟨u,hu⟩ := disjoint_exists v (l:=b) (by omega)
        exact hcross u (mem_univ _) v hv hu
      simp [inStar,h,hv]
  refine ⟨i,?_⟩
  rw [hB,← inStar_complete (by omega) i]
lemma exterior_by_QZ (L : Lovasz) (hn : 2*d<n) (ha : 0<a) (hab : a<b) (hs : 2*b≤s)
    (B : Layer n d → Finset (Layer s b))
    (hc : ∀ U V, Disjoint U.val V.val → Cross (B U) (B V))
    (hQ : Qsum B=0) (hZ : Zsum B=0)
    (hk : ∀ U, gain a (B U)=H s a b+(G s a b-H s a b)*q (B U)-H s a b*z (B U)) :
    ∃ i : Fin s, (complete B : Family n d s a b)=outStar i := by
  classical
  have hb : 0<b := by omega
  have hQZ := sums_zero hb hs B hQ hZ
  have hB : ∀ U, ∃ i : Fin s, B U=star i := by
    intro U
    have E := (qz_data hb hs (B U)).2.2.2
    rw [(hQZ U).1,(hQZ U).2] at E
    have E' : ((B U).card:ℝ)=D s b := by linarith
    rcases (gain_chord L ha hab hs (B U)).2 (hk U) with h|h|h
    · rw [h,card_empty,Nat.cast_zero] at E'; linarith [D_pos hb hs]
    · rw [h,card_univ,← B0] at E'; linarith [D_lt_B0 hb hs]
    · exact h
  choose i hi using hB
  have E (U V : Layer n d) (hUV : Disjoint U.val V.val) : i U=i V := by
    by_contra h
    obtain ⟨u,hu,v,hv,hd⟩ := distinct_stars_disjoint hb hs (i U) (i V) h
    have H := hc U V hUV
    rw [hi U,hi V] at H
    exact H u hu v hv hd
  obtain ⟨U⟩ := layer_ne (n:=n) (k:=d) (by omega)
  have Const (V : Layer n d) : i V=i U := connected_disj hn i E V U
  refine ⟨i U,?_⟩
  have Hb : B=(outStar (n:=n) (d:=d) (a:=a) (b:=b) (i U)).2 := by
    funext V; simpa [outStar,Const V] using hi V
  rw [Hb,← outStar_complete hb (by omega)]
end Trace
