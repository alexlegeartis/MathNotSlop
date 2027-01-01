import Positive

open Finset Nat Filter
open scoped BigOperators Topology
namespace ErdosShift

def valVector (K m : ℕ) : Fin K→ℕ := fun i => d0 (m-(i.val+1))

noncomputable def capVector (P B K m : ℕ) : Fin K→ℝ :=
  fun i => cap 1 P B (m+modulus P B*(K+1)-(i.val+1))

theorem capVector_period (P B K : ℕ) : Function.Periodic (capVector P B K) (modulus P B) := by
  intro m
  funext i
  unfold capVector
  have hL : 0<modulus P B := modulus_pos _ _
  have hmul : K+1≤modulus P B*(K+1) := by simpa using Nat.mul_le_mul_right (K+1) (show 1≤modulus P B by omega)
  have he : m+modulus P B+modulus P B*(K+1)-(i.val+1)=
      m+modulus P B*(K+1)-(i.val+1)+modulus P B := by have := i.isLt; omega
  rw [he,cap_period]

theorem capVector_eq {P B K m : ℕ} (hm : K<m)
    (hbad : ∀ k∈range (K+1), ¬capBad P B m k) :
    capVector P B K m = fun i => (valVector K m i:ℝ) := by
  funext i
  unfold capVector valVector
  let k := i.val+1
  change cap 1 P B (m+modulus P B*(K+1)-k) = (d0 (m-k):ℝ)
  have hk : k≤K := i.isLt
  have hkm : k<m := by omega
  have hb := hbad k (Finset.mem_range.mpr (by omega))
  have hbig (p : ℕ) (hpp : p.Prime) (hp : P<p) : ¬p^2∣m-k :=
    fun hd => hb ⟨hkm,Or.inl ⟨p,hpp,hp,hd⟩⟩
  have hsmall (p : ℕ) (hp : p∈primeSet P) : ¬p^B∣m-k :=
    fun hd => hb ⟨hkm,Or.inr ⟨p,hp,hd⟩⟩
  rw [show m+modulus P B*(K+1)-k=(m-k)+modulus P B*(K+1) by omega,
    period_times _ _ (cap_period 1 P B)]
  simpa using cap_eq (by omega : 0<m-k) hbig hsmall 1

theorem vector_event_density (K : ℕ) (U : Set (Fin K→ℝ)) :
    ∃ b, HasDensity (fun m=>(fun i=>(valVector K m i:ℝ))∈U) b := by
  apply density_from_approximations
  intro ε hε
  obtain ⟨P,B,hPB⟩ := cap_choice K (show 0<ε/2 by positivity)
  let Q : ℕ→Prop := fun m=>capVector P B K m∈U
  have hQ (m : ℕ) : Q (m+modulus P B)↔Q m := by unfold Q; rw [capVector_period]
  refine ⟨Q, freq (modulus P B) Q,freq_periodic Q _ (modulus_pos _ _) hQ,?_⟩
  have ht := tendsto_const_div_atTop_nhds_zero_nat (K:ℝ)
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp ht (ε/2) (by positivity)
  apply eventually_atTop.mpr
  refine ⟨N,fun X hX=>?_⟩
  apply freq_close
  have hbad : freq X (fun m=>¬(((fun i=>(valVector K m i:ℝ))∈U)↔Q m)) ≤
      freq X (fun m=>m≤K ∨ ∃ k∈range (K+1),capBad P B m k) :=
    freq_mono _ (by
      intro m hm hmX hdiff
      by_contra! h
      have he := capVector_eq h.1 h.2
      exact hdiff (by unfold Q; rw [he]))
  apply hbad.trans
  apply (freq_union _ _ _).trans
  have h₁ := freq_small X K
  have h₂ : freq X (fun m=>∃ k∈range (K+1),capBad P B m k) ≤
      ((K+1:ℕ):ℝ)*(primeTail P+(P+1:ℝ)/(2:ℝ)^B) := by
    apply (freq_union_fin _ _ _).trans
    calc
      _ ≤ ∑ k∈range (K+1), (primeTail P+(P+1:ℝ)/(2:ℝ)^B) :=
        Finset.sum_le_sum fun k hk=>bad_cap_bound X k P B
      _ = _ := by simp [nsmul_eq_mul]; ring
  have hh := hN X hX
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)] at hh
  linarith

theorem tuple_density (K : ℕ) (t : Fin K→ℕ) :
    ∃ b, HasDensity (fun m=>valVector K m=t) b := by
  obtain ⟨b,hb⟩ := vector_event_density K {v | ∀ i, v i=(t i:ℝ)}
  refine ⟨b,density_congr hb ?_⟩
  intro m
  change (∀ i,(valVector K m i:ℝ)=(t i:ℝ)) ↔ valVector K m=t
  simp only [Nat.cast_inj]
  exact ⟨fun h=>funext h,fun h i=>congrFun h i⟩

noncomputable def tupleBeta (K : ℕ) (t : Fin K→ℕ) : ℝ := Classical.choose (tuple_density K t)

theorem tupleBeta_density (K : ℕ) (t : Fin K→ℕ) :
    HasDensity (fun m=>valVector K m=t) (tupleBeta K t) := Classical.choose_spec (tuple_density K t)

theorem tupleBeta_nonneg (K : ℕ) (t : Fin K→ℕ) : 0≤tupleBeta K t :=
    density_nonneg (tupleBeta_density K t)

theorem tuple_freq_sum (K X : ℕ) (F : Finset (Fin K→ℕ)) :
    freq X (fun m=>valVector K m∈F) = ∑ t∈F,freq X (fun m=>valVector K m=t) := by
  classical
  unfold freq
  rw [← avg_sum]
  congr 1
  funext m
  by_cases h : valVector K m∈F
  · rw [ind_eq_one h]
    symm
    rw [Finset.sum_eq_single (valVector K m)]
    · exact ind_eq_one rfl
    · intro t ht hne
      exact ind_eq_zero (fun he=>hne he.symm)
    · intro hnot
      exact (hnot h).elim
  · rw [ind_eq_zero h]
    symm
    apply Finset.sum_eq_zero
    intro t ht
    exact ind_eq_zero (fun he=>h (he.symm ▸ ht))

theorem tuple_sum_limit (K : ℕ) (F : Finset (Fin K→ℕ)) :
    HasDensity (fun m=>valVector K m∈F) (∑ t∈F,tupleBeta K t) := by
  unfold HasDensity
  simp_rw [tuple_freq_sum]
  exact tendsto_finset_sum _ (fun t _=>tupleBeta_density K t)

theorem tupleBeta_summable (K : ℕ) : Summable (tupleBeta K) :=
  summable_of_sum_le (tupleBeta_nonneg K) (fun F=>density_le_one (tuple_sum_limit K F))

noncomputable def boxTuples (K B : ℕ) : Finset (Fin K→ℕ) :=
  Finset.univ.image (fun (t : Fin K → Fin (B+1)) => fun i=> (t i).val)

theorem mem_boxTuples {K B : ℕ} {t : Fin K→ℕ} : t∈boxTuples K B ↔ ∀ i, t i≤B := by
  classical
  unfold boxTuples
  constructor
  · intro h
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp h
    intro i
    change (u i).val≤B
    have := (u i).isLt
    omega
  · intro h
    exact Finset.mem_image.mpr ⟨fun i=>⟨t i,by have := h i; omega⟩,mem_univ _,rfl⟩

theorem freq_shift_event (X k : ℕ) (P : ℕ→Prop) :
    freq X (fun m=>k<m ∧ P (m-k))≤freq X P := by
  classical
  rw [freq_card,freq_card]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hc : (sample X (fun m=>k<m ∧ P (m-k))).card≤(sample X P).card := by
    apply Finset.card_le_card_of_injOn (fun n=>n-k)
    · intro n hn
      simp only [Finset.mem_coe,mem_sample] at hn ⊢
      exact ⟨by omega,by simpa [show n-k+1=n+1-k by omega] using hn.2.2⟩
    · intro a ha b hb he
      simp only [Finset.mem_coe,mem_sample] at ha hb
      change a-k=b-k at he
      omega
  exact_mod_cast hc

theorem tuple_box_error (K B X : ℕ) :
    freq X (fun m=>valVector K m∉boxTuples K B) ≤ (K:ℝ)/(X:ℝ)+(K:ℝ)*boundC 1/(B+1:ℝ) := by
  apply (freq_mono X (Q:=fun m=>m≤K ∨ ∃ i∈(univ : Finset (Fin K)), i.val+1<m ∧ B<d0 (m-(i.val+1))) (by
    intro m hm hmX h
    by_cases hsmall : m≤K
    · exact Or.inl hsmall
    · right
      rw [mem_boxTuples] at h
      push_neg at h
      obtain ⟨i,hi⟩ := h
      exact ⟨i,mem_univ _,by have := i.isLt; omega,hi⟩)).trans
  apply (freq_union _ _ _).trans
  apply _root_.add_le_add (freq_small X K)
  apply (freq_union_fin _ _ _).trans
  calc
    _ ≤ ∑ i : Fin K, boundC 1/(B+1:ℝ) := Finset.sum_le_sum fun i _=>
      (freq_shift_event X (i.val+1) (fun n=>B<d0 n)).trans (by simpa using tail_freq 1 B X)
    _ = _ := by simp [nsmul_eq_mul,mul_div_assoc]

theorem tuple_box_lower (K B : ℕ) :
    1-(K:ℝ)*boundC 1/(B+1:ℝ) ≤ ∑ t∈boxTuples K B,tupleBeta K t := by
  have ht := tuple_sum_limit K (boxTuples K B)
  unfold HasDensity at ht
  have hz : Tendsto (fun X : ℕ=>(1:ℝ)-(K:ℝ)/(X:ℝ)-(K:ℝ)*boundC 1/(B+1:ℝ)) atTop
      (𝓝 (1-(K:ℝ)*boundC 1/(B+1:ℝ))) := by
    simpa using (tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat (K:ℝ))).sub_const ((K:ℝ)*boundC 1/(B+1:ℝ))
  apply le_of_tendsto_of_tendsto hz ht
  filter_upwards [eventually_gt_atTop (0:ℕ)] with X hX
  have hh := freq_complement X hX (fun m=>valVector K m∈boxTuples K B)
  linarith [tuple_box_error K B X]

theorem tupleBeta_hasSum (K : ℕ) : HasSum (tupleBeta K) 1 := by
  have hsum := tupleBeta_summable K
  have hle : (∑' t,tupleBeta K t)≤1 :=
    hsum.tsum_le_of_sum_le (fun F=>density_le_one (tuple_sum_limit K F))
  have hge : 1≤ ∑' t,tupleBeta K t := by
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨B,hB⟩ := exists_nat_gt ((K:ℝ)*boundC 1/ε)
    have hsmall : (K:ℝ)*boundC 1/(B+1:ℝ)≤ε := by
      apply (div_le_iff₀ (by positivity : 0<(B+1:ℝ))).mpr
      have := (div_lt_iff₀ hε).mp hB
      nlinarith
    have hh := hsum.sum_le_tsum (boxTuples K B) (fun t _=>tupleBeta_nonneg _ _)
    linarith [tuple_box_lower K B,hh,hsmall]
  have he := le_antisymm hle hge
  rw [← he]
  exact hsum.hasSum

#print axioms tupleBeta_density
#print axioms tupleBeta_hasSum
end ErdosShift
