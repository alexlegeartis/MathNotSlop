import Core
namespace Water
open Set Filter Finset
open scoped Topology
def Vanish (w : ℕ→ℝ) (x : ℝ→ℝ) : Prop := Tendsto (fun m=>V (shift w m) x) atTop (𝓝 0)
def Conv (w : ℕ→ℝ) (xs : ℕ→ℝ→ℝ) (x : ℝ→ℝ) : Prop :=
  Tendsto (fun n=>N w (fun t=>xs n t-x t)) atTop (𝓝 0)
def PointCont (w : ℕ→ℝ) (h x : ℝ→ℝ) : Prop :=
  ∀ xs : ℕ→ℝ→ℝ, (∀ n,BV w (xs n)) → Conv w xs x → Conv w (fun n=>h ∘ xs n) (h ∘ x)
theorem total_split {w : ℕ→ℝ} {x : ℝ→ℝ} {n m : ℕ} (f : Fam n) (hm : m≤n) :
    total w x f=total w x (f.cut hm)+total (shift w m) x (f.tail (m:=m)) := by
  unfold total Fam.cut Fam.tail shift
  have E := sum_range_add (f:=fun i=>w i*|x (f.b i)-x (f.a i)|) m (n-m)
  rw [Nat.add_sub_of_le hm] at E
  simpa [add_comm] using E
theorem headtail {w : ℕ→ℝ} (hw : ∀ i,0<w i) (hm : Antitone w)
    {h x y : ℝ→ℝ} (hx : BV w x) (hy : BV w y) {L U : ℝ} (hL : 0≤L) (hU : 0≤U)
    (diff : ∀ t∈Icc (0:ℝ) 1, |h (y t)-h (x t)|≤L*U)
    (lipx : ∀ a∈Icc (0:ℝ) 1, ∀ b∈Icc (0:ℝ) 1, |h (x b)-h (x a)|≤L*|x b-x a|)
    (lipy : ∀ a∈Icc (0:ℝ) 1, ∀ b∈Icc (0:ℝ) 1, |h (y b)-h (y a)|≤L*|y b-y a|)
    (m : ℕ) :
    N w (fun t=>h (y t)-h (x t)) ≤ L*U*(1+2*∑ i∈range m,w i)+L*(V w (fun t=>y t-x t)+2*V (shift w m) x) := by
  let D := fun t=>h (y t)-h (x t)
  let d := fun t=>y t-x t
  have hw0 : ∀ i,0≤w i := fun i=>(hw i).le
  have hd : BV w d := BV_sub hw0 hy hx
  have tail : V (shift w m) y+V (shift w m) x≤V w d+2*V (shift w m) x := by
    have H := V_add (w:=shift w m) (fun i=>hw0 _) (BV_shift hm hd m) (BV_shift hm hx m)
    have E : (fun t=>d t+x t)=y := by funext t; simp [d]
    rw [E] at H
    linarith [V_shift hm hd m]
  have hTail : 0≤L*(V w d+2*V (shift w m) x) := by
    exact mul_nonneg hL (by linarith [V_nonneg hd,V_nonneg (BV_shift hm hx m)])
  have hhead : ∀ n≤m, ∀ f : Fam n, total w D f≤2*L*U*∑ i ∈ range m,w i := by
    intro n hn f
    unfold total
    calc
      _ ≤ ∑ i∈range n, (2*L*U)*w i := by
        apply sum_le_sum; intro i hi
        have hI := mem_range.mp hi
        have ha : f.a i∈Icc (0:ℝ) 1 := ⟨f.ha i hI,(f.hab i hI).trans (f.hb i hI)⟩
        have hb : f.b i∈Icc (0:ℝ) 1 := ⟨(f.ha i hI).trans (f.hab i hI),f.hb i hI⟩
        rw [mul_comm _ (w i)]
        apply mul_le_mul_of_nonneg_left _ (hw0 i)
        exact (abs_sub_le (D (f.b i)) 0 (D (f.a i))).trans (by
          rw [sub_zero,zero_sub,abs_neg]
          dsimp [D]; linarith [diff _ ha,diff _ hb])
      _ ≤ _ := by
        rw [←mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (range_mono hn) (fun i _ _=>hw0 i)) (by positivity)
  have htbound : ∀ n (f : Fam n), total (shift w m) D f≤L*(V w d+2*V (shift w m) x) := by
    intro n f
    have hX := BV_shift hm hx m
    have hY := BV_shift hm hy m
    have hxL := lip_total (w:=shift w m) (fun i=>hw0 _) lipx f
    have hyL := lip_total (w:=shift w m) (fun i=>hw0 _) lipy f
    have hXY : total (shift w m) D f≤total (shift w m) (h ∘ y) f+total (shift w m) (h ∘ x) f := by
      unfold total
      rw [←Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i hi
      rw [←mul_add]
      apply mul_le_mul_of_nonneg_left _ (hw0 _)
      dsimp [D,Function.comp_def]
      have H := abs_sub_le (h (y (f.b i))-h (y (f.a i))) 0 (h (x (f.b i))-h (x (f.a i)))
      rw [sub_zero,zero_sub,abs_neg] at H
      rw [show h (y (f.b i))-h (x (f.b i))-(h (y (f.a i))-h (x (f.a i)))=
        (h (y (f.b i))-h (y (f.a i)))-(h (x (f.b i))-h (x (f.a i))) by ring]
      exact H
    exact hXY.trans ((add_le_add (hyL.trans (mul_le_mul_of_nonneg_left (le_V hY f) hL))
      (hxL.trans (mul_le_mul_of_nonneg_left (le_V hX f) hL))).trans (by
        rw [←mul_add]; exact mul_le_mul_of_nonneg_left tail hL))
  have Vbound : V w D≤2*L*U*∑ i∈range m,w i+L*(V w d+2*V (shift w m) x) := by
    apply V_le
    intro n f
    rcases le_total n m with hn|hn
    · exact (hhead n hn f).trans (le_add_of_nonneg_right hTail)
    · rw [total_split f hn]
      exact add_le_add (hhead m le_rfl (f.cut hn)) (htbound (n-m) (f.tail (m:=m)))
  have Hd := diff 0 (by norm_num)
  change |D 0|+V w D≤_
  change |D 0|≤L*U at Hd
  nlinarith
theorem point_cont {w : ℕ→ℝ} (hw : Waterman w) {h : ℝ→ℝ} (hLip : LocLip h)
    {x : ℝ→ℝ} (hx : BV w x) (htail : Vanish w x) : PointCont w h x := by
  intro xs hxs hconv
  have hDiff (n : ℕ) : BV w (fun t=>xs n t-x t) := BV_sub (fun i=>(hw.1 i).le) (hxs n) hx
  let C:=1+(w 0)⁻¹
  have hC : 0<C := by dsimp [C]; linarith [inv_nonneg.mpr (hw.1 0).le]
  have bound : ∀ n t, t∈Icc (0:ℝ) 1 → |xs n t-x t|≤C*N w (fun t=>xs n t-x t) := by
    intro n t ht
    have H := point_bound (hw.1 0) (hDiff n) ht
    have H0 := V_nonneg (hDiff n)
    have H1 := abs_nonneg (xs n 0-x 0)
    unfold N
    dsimp [C]
    rw [div_eq_mul_inv] at H
    nlinarith [mul_nonneg H1 (inv_nonneg.mpr (hw.1 0).le)]
  let R:=1+C+|x 0|+V w x/w 0
  have hR : 0<R := by dsimp [R]; linarith [abs_nonneg (x 0),div_nonneg (V_nonneg hx) (hw.1 0).le]
  obtain ⟨L,hL,hLip'⟩:=hLip R hR
  have hAct := acts_of_locLip hw.1 hLip
  have hz : ∀ᶠ n in atTop, N w (fun t=>xs n t-x t)<1 := hconv.eventually (gt_mem_nhds zero_lt_one)
  have hxLip (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : |x t|≤R := (point_bound (hw.1 0) hx ht).trans (by dsimp [R]; linarith)
  have hyLip (n : ℕ) (hn : N w (fun t=>xs n t-x t)<1) (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : |xs n t|≤R := by
    have H := abs_add_le (xs n t-x t) (x t)
    rw [sub_add_cancel] at H
    have H' := mul_le_mul_of_nonneg_left hn.le hC.le
    linarith [bound n t ht,point_bound (hw.1 0) hx ht, H']
  unfold Conv
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have Htail : ∀ᶠ m in atTop, V (shift w m) x < ε/(4*(L+1)) :=
    htail.eventually (gt_mem_nhds (by positivity))
  obtain ⟨m,hm⟩:=Htail.exists
  let A:=L*C*(1+2*∑ i∈range m,w i)+L
  have hS : 0≤∑ i∈range m,w i := sum_nonneg (fun i _=>(hw.1 i).le)
  have hA : 0≤A := by dsimp [A]; positivity
  have hn : ∀ᶠ n in atTop, N w (fun t=>xs n t-x t)< ε/(2*(A+1)) :=
    hconv.eventually (gt_mem_nhds (by positivity))
  filter_upwards [hz,hn] with n hn1 hn2
  have hnon := N_nonneg (BV_sub (fun i=>(hw.1 i).le) (hAct _ (hxs n)) (hAct _ hx))
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hnon]
  have HH := headtail hw.1 hw.2.1 hx (hxs n) hL
    (mul_nonneg hC.le (N_nonneg (hDiff n)))
    (fun t ht=> (hLip' _ _ (hyLip n hn1 t ht) (hxLip t ht)).trans
      (mul_le_mul_of_nonneg_left (bound n t ht) hL))
    (fun a ha b hb=>hLip' _ _ (hxLip b hb) (hxLip a ha))
    (fun a ha b hb=>hLip' _ _ (hyLip n hn1 b hb) (hyLip n hn1 a ha)) m
  have hNV : V w (fun t=>xs n t-x t)≤N w (fun t=>xs n t-x t) := le_add_of_nonneg_left (abs_nonneg _)
  have hsmall := (lt_div_iff₀ (by positivity : 0<2*(A+1))).mp hn2
  have hsmall' := (lt_div_iff₀ (by positivity : 0<4*(L+1))).mp hm
  have hN0 := N_nonneg (hDiff n)
  have hV0 := V_nonneg (BV_shift hw.2.1 hx m)
  dsimp [Function.comp_def]
  dsimp [A] at hsmall
  nlinarith [mul_le_mul_of_nonneg_left hNV hL]
end Water
