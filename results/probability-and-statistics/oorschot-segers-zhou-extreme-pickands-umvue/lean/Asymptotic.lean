import Limits

set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
open MeasureTheory Real Set Filter Finset
open scoped BigOperators Topology ENNReal
namespace Pickands

lemma V_perm {n:ℕ} (x:Sample n) (e:Equiv.Perm (Fin n)):V n (x∘e)=V n x:=by
  unfold V
  congr 1
  exact pairSum_perm (fun i j=>h (x i) (x j)) (fun i j=>h_symm _ _) e
lemma U_perm {n:ℕ} (x:Sample n) (e:Equiv.Perm (Fin n)):U n (x∘e)=U n x:=by
  unfold U
  congr 1
  exact tripleSum_perm (fun i j k=>K (x i) (x j) (x k)) (fun i j k=>K_swap12 _ _ _)
    (fun i j k=>K_swap23 _ _ _) e

lemma pairSum_sub {n:ℕ} (f g₀:Fin n→Fin n→ℝ):
    pairSum n f-pairSum n g₀=pairSum n (fun i j=>f i j-g₀ i j):=by
  unfold pairSum
  simp_rw [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro i hi
  apply Finset.sum_congr rfl; intro j hj
  by_cases h:i<j <;> simp [h]

lemma tripleSum_sub {n:ℕ} (f g₀:Fin n→Fin n→Fin n→ℝ):
    tripleSum n f-tripleSum n g₀=tripleSum n (fun i j k=>f i j k-g₀ i j k):=by
  unfold tripleSum
  simp_rw [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro i hi
  apply Finset.sum_congr rfl; intro j hj
  apply Finset.sum_congr rfl; intro k hk
  by_cases h:i<j ∧ j<k <;> simp [h]

lemma pairSum_smul {n:ℕ} (a:ℝ) (f:Fin n→Fin n→ℝ):
    pairSum n (fun i j=>a*f i j)=a*pairSum n f:=by
  unfold pairSum
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i hi
  apply Finset.sum_congr rfl; intro j hj
  by_cases h:i<j <;> simp [h]

lemma tripleSum_smul {n:ℕ} (a:ℝ) (f:Fin n→Fin n→Fin n→ℝ):
    tripleSum n (fun i j k=>a*f i j k)=a*tripleSum n f:=by
  unfold tripleSum
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i hi
  apply Finset.sum_congr rfl; intro j hj
  apply Finset.sum_congr rfl; intro k hk
  by_cases h:i<j ∧ j<k <;> simp [h]

lemma pairSum_mono {n:ℕ} (f g₀:Fin n→Fin n→ℝ) (hf:∀ i j,i<j→f i j≤g₀ i j):
    pairSum n f≤pairSum n g₀:=by
  unfold pairSum
  apply Finset.sum_le_sum; intro i hi
  apply Finset.sum_le_sum; intro j hj
  by_cases h:i<j
  · exact by simpa [h] using hf i j h
  · simp [h]

lemma tripleSum_mono {n:ℕ} (f g₀:Fin n→Fin n→Fin n→ℝ)
    (hf:∀ i j k,i<j→j<k→f i j k≤g₀ i j k):
    tripleSum n f≤tripleSum n g₀:=by
  unfold tripleSum
  apply Finset.sum_le_sum; intro i hi
  apply Finset.sum_le_sum; intro j hj
  apply Finset.sum_le_sum; intro k hk
  by_cases h:i<j ∧ j<k
  · exact by simpa [h] using hf i j k h.1 h.2
  · simp [h]

lemma pairSum_abs_diff {n:ℕ} (f g₀:Fin n→Fin n→ℝ) (M:ℝ)
    (hf:∀ i j,i<j→|f i j-g₀ i j|≤M):
    |pairSum n f-pairSum n g₀|≤(n.choose 2:ℝ)*M:=by
  have hu:=pairSum_mono (fun i j=>f i j-g₀ i j) (fun _ _=>M)
    (fun i j h=>(abs_le.mp (hf i j h)).2)
  have hl:=pairSum_mono (fun _ _=>-M) (fun i j=>f i j-g₀ i j)
    (fun i j h=>(abs_le.mp (hf i j h)).1)
  rw [←pairSum_sub,pairSum_const] at hu hl
  exact abs_le.mpr ⟨by linarith,hu⟩

lemma tripleSum_abs_diff {n:ℕ} (f g₀:Fin n→Fin n→Fin n→ℝ) (M:ℝ)
    (hf:∀ i j k,i<j→j<k→|f i j k-g₀ i j k|≤M):
    |tripleSum n f-tripleSum n g₀|≤(n.choose 3:ℝ)*M:=by
  have hu:=tripleSum_mono (fun i j k=>f i j k-g₀ i j k) (fun _ _ _=>M)
    (fun i j k hij hjk=>(abs_le.mp (hf i j k hij hjk)).2)
  have hl:=tripleSum_mono (fun _ _ _=>-M) (fun i j k=>f i j k-g₀ i j k)
    (fun i j k hij hjk=>(abs_le.mp (hf i j k hij hjk)).1)
  rw [←tripleSum_sub,tripleSum_const] at hu hl
  exact abs_le.mpr ⟨by linarith,hu⟩

/-- One common, parameter-independent, square-integrable envelope for
all relevant coordinates and pair differences in a fixed sample. -/
def envelope (n:ℕ) (x:Sample n):ℝ:=
  (∑ i:Fin n,Remainder (x i))+
    ∑ i:Fin n,∑ j:Fin n,if i≠j then Remainder |x j-x i| else 0

lemma rem_nonneg {s:ℝ} (hs:0≤s):0≤Remainder s:=add_nonneg hs (abs_nonneg _)
lemma measurable_rem:Measurable Remainder:=by unfold Remainder; fun_prop

theorem envelope_L2 (E:KnownExp) (n:ℕ):L2 (expSample n) (envelope n):=by
  unfold envelope
  apply L2.add
  · apply L2.finset_sum; intro i hi
    exact (L2.map_iff (measurable_pi_apply i) measurable_rem (E.coord n i)).mpr (rem_L2 E)
  · apply L2.finset_sum; intro i hi
    apply L2.finset_sum; intro j hj
    by_cases h:i≠j
    · simpa [h,Function.comp_def] using ((L2.map_iff (show Measurable (fun x:Sample n=>|x j-x i|) by fun_prop)
        measurable_rem (E.gap_pair n i j h)).mpr (rem_L2 E))
    · simpa [h] using L2.zero (expSample n)

lemma envelope_coord {n:ℕ} (x:Sample n) (hx:∀ i:Fin n,0≤x i) (i:Fin n):
    Remainder (x i)≤envelope n x:=by
  have h1:Remainder (x i)≤∑ j:Fin n,Remainder (x j):=
    Finset.single_le_sum (fun j hj=>rem_nonneg (hx j)) (mem_univ i)
  have h2:0≤∑ i:Fin n,∑ j:Fin n,if i≠j then Remainder |x j-x i| else 0:=by
    apply Finset.sum_nonneg; intro a ha
    apply Finset.sum_nonneg; intro b hb
    split_ifs
    · exact rem_nonneg (abs_nonneg _)
    · norm_num
  unfold envelope
  linarith

lemma envelope_gap {n:ℕ} (x:Sample n) (hx:∀ i:Fin n,0≤x i) {i j:Fin n} (hij:i≠j):
    Remainder |x j-x i|≤envelope n x:=by
  have h0:∀ a b:Fin n,0≤(if a≠b then Remainder |x b-x a| else 0):=by
    intro a b
    split_ifs
    · exact rem_nonneg (abs_nonneg _)
    · norm_num
  have h1:(if i≠j then Remainder |x j-x i| else 0)≤∑ b:Fin n,if i≠b then Remainder |x b-x i| else 0:=
    Finset.single_le_sum (fun b _=>h0 i b) (mem_univ j)
  rw [if_pos hij] at h1
  have h2:(∑ b:Fin n,if i≠b then Remainder |x b-x i| else 0)≤
      ∑ a:Fin n,∑ b:Fin n,if a≠b then Remainder |x b-x a| else 0:=
    Finset.single_le_sum (fun a _=>Finset.sum_nonneg (fun b _=>h0 a b)) (mem_univ i)
  have h3:0≤∑ i:Fin n,Remainder (x i):=Finset.sum_nonneg (fun i _=>rem_nonneg (hx i))
  unfold envelope
  linarith

lemma sorted_strict {n:ℕ} {x:Sample n} (hx:∀ i j:Fin n,i≠j→x i≠x j)
    (ord:Sample n→Sample n) (hm:Monotone (ord x)) (e:Equiv.Perm (Fin n)) (he:ord x=x∘e):
    StrictMono (ord x):=by
  intro i j hij
  have hle:=hm hij.le
  have hne:ord x i≠ord x j:=by
    rw [he]
    exact hx (e i) (e j) (fun h=>hij.ne (e.injective h))
  exact lt_of_le_of_ne hle hne

/-- Exact uniform large-shape error for the actual averaged pair and
triple kernels. Sorting is just a relabeling; every relevant gap is
bounded by the same envelope. -/
theorem uniform_errors (E:KnownExp) {n:ℕ} (hn:3≤n) {γ:ℝ} (hγ:1≤γ):
    ∀ᵐ x ∂expSample n,
      |V n (couple γ x)/γ-VLim n x|≤4*envelope n x/γ ∧
      |U n (couple γ x)/γ-ULim n x|≤4*envelope n x/γ:=by
  have hγ0:0<γ:=by linarith
  obtain ⟨ord,hm,hs,hp,hlaw⟩:=E.order_law n
  filter_upwards [E.pos_distinct n] with x hx
  obtain ⟨e,he⟩:=hp x
  let y:=ord x
  have hy:StrictMono y:=sorted_strict hx.2 ord (hs x) e he
  have hye : ∀ i:Fin n,y i=x (e i):=fun i=>congrFun he i
  have hx0:∀ i:Fin n,0≤x i:=fun i=>(hx.1 i).le
  have hy0 (i:Fin n):0<y i:=by rw [hye]; exact hx.1 _
  have hc (i:Fin n):Remainder (y i)≤envelope n x:=by rw [hye]; exact envelope_coord x hx0 _
  have hd {i j:Fin n} (hij:i<j):Remainder (y j-y i)≤envelope n x:=by
    rw [←abs_of_pos (sub_pos.mpr (hy hij)),hye,hye]
    exact envelope_gap x hx0 (fun h=>hij.ne (e.injective h))
  have hU : U n (couple γ x)=U n (couple γ y):=by
    have hcoup : couple γ y=(couple γ x)∘e:=by funext i; simp [couple,hye]
    rw [hcoup,U_perm]
  have hVl:VLim n x=VLim n y:=by
    have hyy:y=x∘e:=he
    rw [hyy,VLim_perm]
  have hUl:ULim n x=ULim n y:=by
    have hyy:y=x∘e:=he
    rw [hyy,ULim_perm]
  have hV : V n (couple γ x)=V n (couple γ y):=by
    have hcoup : couple γ y=(couple γ x)∘e:=by funext i; simp [couple,hye]
    rw [hcoup,V_perm]
  rw [hV,hU,hVl,hUl,VLim_rank y hy.monotone,ULim_rank y hy.monotone]
  have hvPoint : ∀ i j:Fin n,i<j→
    |h (g γ (y i)) (g γ (y j))-γ*(y j-y i)|≤4*envelope n x:=by
    intro i j hij
    exact (h_uniform_error hγ (hy0 i) (hy hij)).trans (by linarith [hd hij,hc i,hc j])
  have huPoint : ∀ i j k:Fin n,i<j→j<k→
    |K (g γ (y i)) (g γ (y j)) (g γ (y k))-γ*(y k-y j)|≤4*envelope n x:=by
    intro i j k hij hjk
    exact (K_uniform_error hγ (hy hij) (hy hjk)).trans
      (by linarith [hd hij,hd hjk,hd (hij.trans hjk)])
  have hvb:=pairSum_abs_diff (fun i j=>h (g γ (y i)) (g γ (y j)))
    (fun i j=>γ*(y j-y i)) (4*envelope n x) hvPoint
  have hub:=tripleSum_abs_diff (fun i j k=>K (g γ (y i)) (g γ (y j)) (g γ (y k)))
    (fun _ j k=>γ*(y k-y j)) (4*envelope n x) huPoint
  rw [pairSum_smul] at hvb
  rw [tripleSum_smul] at hub
  constructor
  · unfold V couple rankPair
    have hpos:=choose2_pos hn
    have heq :
      pairSum n (fun i j=>h (g γ (y i)) (g γ (y j)))/(n.choose 2:ℝ)/γ-
          pairSum n (fun i j=>y j-y i)/(n.choose 2:ℝ)=
        (pairSum n (fun i j=>h (g γ (y i)) (g γ (y j)))-
          γ*pairSum n (fun i j=>y j-y i))/(n.choose 2:ℝ)/γ:=by field_simp [hpos.ne',hγ0.ne'] <;> ring
    rw [heq,abs_div,abs_div,abs_of_pos hpos,abs_of_pos hγ0]
    calc
      _ ≤ ((n.choose 2:ℝ)*(4*envelope n x))/(n.choose 2:ℝ)/γ:=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hvb hpos.le) hγ0.le
      _ = _:=by field_simp [hpos.ne',hγ0.ne']
  · unfold U couple rankTriple
    have hpos:=choose3_pos hn
    have heq :
      tripleSum n (fun i j k=>K (g γ (y i)) (g γ (y j)) (g γ (y k)))/(n.choose 3:ℝ)/γ-
          tripleSum n (fun _ j k=>y k-y j)/(n.choose 3:ℝ)=
        (tripleSum n (fun i j k=>K (g γ (y i)) (g γ (y j)) (g γ (y k)))-
          γ*tripleSum n (fun _ j k=>y k-y j))/(n.choose 3:ℝ)/γ:=by field_simp [hpos.ne',hγ0.ne'] <;> ring
    rw [heq,abs_div,abs_div,abs_of_pos hpos,abs_of_pos hγ0]
    calc
      _ ≤ ((n.choose 3:ℝ)*(4*envelope n x))/(n.choose 3:ℝ)/γ:=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hub hpos.le) hγ0.le
      _ = _:=by field_simp [hpos.ne',hγ0.ne']

theorem V_mse_limit (E:KnownExp) {n:ℕ} (hn:3≤n):
    Tendsto (fun γ:ℝ=>mean (expSample n) (fun x=>(V n (couple γ x)/γ-VLim n x)^2)) atTop (𝓝 0):=by
  apply mse_of_uniform_bound (fun γ x=>V n (couple γ x)/γ) (VLim n) (fun x=>4*envelope n x)
    ((envelope_L2 E n).smul 4) (VLim_exact E hn).1
  · intro a ha
    simpa [Function.comp_def,div_eq_mul_inv,mul_comm] using (V_coupled_L2 E n a).smul a⁻¹
  · exact fun a ha=>(uniform_errors E hn ha).mono (fun _ h=>h.1)

theorem U_mse_limit (E:KnownExp) {n:ℕ} (hn:3≤n):
    Tendsto (fun γ:ℝ=>mean (expSample n) (fun x=>(U n (couple γ x)/γ-ULim n x)^2)) atTop (𝓝 0):=by
  apply mse_of_uniform_bound (fun γ x=>U n (couple γ x)/γ) (ULim n) (fun x=>4*envelope n x)
    ((envelope_L2 E n).smul 4) (ULim_exact E hn).1
  · intro a ha
    simpa [Function.comp_def,div_eq_mul_inv,mul_comm] using (U_coupled_L2 E n a).smul a⁻¹
  · exact fun a ha=>(uniform_errors E hn ha).mono (fun _ h=>h.2)

#print axioms V_mse_limit
#print axioms U_mse_limit
end Pickands
