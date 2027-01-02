import Positive
namespace Water
open Set Filter Finset
open scoped Topology
noncomputable def W (w : ℕ→ℝ) (n : ℕ) := ∑ i∈range n,w i
/-- Equivalent to limsup W(2n)/W(n)<2 for a Waterman sequence. -/
def BelowTwo (w : ℕ→ℝ) : Prop := ∃ c : ℝ, c<2 ∧ ∀ᶠ n in atTop,W w (2*n)≤c*W w n
/-- Acting criterion, explicitly recalled by Bugajewski et al. (2017), §1. -/
def ActingInput : Prop := ∀ w h, Waterman w→ Acts w h→LocLip h
/-- Prus--Wiśniowski (2008), as stated by Bugajewski et al. Th17. -/
def TailInput : Prop := ∀ w, Waterman w→Tendsto w atTop (𝓝 0)→BelowTwo w→
    ∀ x, BV w x→Vanish w x
/-- Classical Jordan BV automatic continuity, for the real autonomous operator. -/
def OrdinaryInput : Prop := ∀ h, Acts (fun _=>1) h→∀ x,BV (fun _=>1) x→PointCont (fun _=>1) h x
theorem proper_positive (A : ActingInput) (T : TailInput) {w : ℕ→ℝ}
    (hw : Waterman w) (hproper : Tendsto w atTop (𝓝 0)) (hbelow : BelowTwo w)
    {h : ℝ→ℝ} (hact : Acts w h) {x : ℝ→ℝ} (hx : BV w x) : PointCont w h x :=
  point_cont hw (A w h hw hact) hx (T w hw hproper hbelow x hx)
theorem compareBV {u w : ℕ→ℝ} {a : ℝ} (ha : 0≤a) (H : ∀ i,u i≤a*w i) {x : ℝ→ℝ}
    (hx : BV w x) : BV u x ∧ V u x≤a*V w x := by
  have B : ∀ n (f : Fam n),total u x f≤a*V w x := by
    intro n f
    apply le_trans _ (mul_le_mul_of_nonneg_left (le_V hx f) ha)
    unfold total; rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (H i) (abs_nonneg _)
  exact ⟨BV_of_bound B,V_le B⟩
theorem compareN {u w : ℕ→ℝ} (hw : ∀ i,0≤w i) {a : ℝ} (ha : 1≤a) (H : ∀ i,u i≤a*w i) {x : ℝ→ℝ}
    (hx : BV w x) : N u x≤a*N w x := by
  have h := (compareBV (show 0≤a by linarith) H hx).2
  unfold N
  nlinarith [abs_nonneg (x 0)]
theorem conv_compare {u w : ℕ→ℝ} (hu : ∀ i,0≤u i) (hw : ∀ i,0≤w i) {a : ℝ} (ha : 1≤a)
    (H : ∀ i,u i≤a*w i) {x : ℝ→ℝ} {xs : ℕ→ℝ→ℝ}
    (hx : BV w x) (hxs : ∀ n,BV w (xs n)) (hc : Conv w xs x) : Conv u xs x := by
  unfold Conv at hc ⊢
  have hD (n : ℕ) := BV_sub hw (hxs n) hx
  have hN : ∀ n, 0≤N u (fun t=>xs n t-x t) := fun n=>N_nonneg (compareBV (show 0≤a by linarith) H (hD n)).1
  have HH := (tendsto_const_nhds (x:=a) (f:=atTop)).mul hc
  rw [mul_zero] at HH
  exact squeeze_zero hN (fun n=>compareN hw ha H (hD n)) HH
theorem bounded_positive (O : OrdinaryInput) {w : ℕ→ℝ}
    (hw : Waterman w) (hbound : ∃ c>0,∀ i,c≤w i) {h : ℝ→ℝ} (hact : Acts w h)
    {x : ℝ→ℝ} (hx : BV w x) : PointCont w h x := by
  obtain ⟨c,hc,hc'⟩:=hbound
  let a:=max 1 c⁻¹
  let b:=max 1 (w 0)
  have ha : 1≤a:=le_max_left _ _
  have hb : 1≤b:=le_max_left _ _
  have H1 : ∀ i,(1:ℝ)≤a*w i := by
    intro i
    calc
      _ = c⁻¹*c := (inv_mul_cancel₀ hc.ne').symm
      _ ≤ c⁻¹*w i := mul_le_mul_of_nonneg_left (hc' i) (inv_nonneg.mpr hc.le)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (hw.1 i).le
  have H2 : ∀ i,w i≤b*(1:ℝ) := by
    intro i; rw [mul_one]
    exact (hw.2.1 (Nat.zero_le i)).trans (le_max_right _ _)
  have hw0 : ∀ i,0≤w i := fun i=>(hw.1 i).le
  have ha0 : 0≤a := by linarith
  have hb0 : 0≤b := by linarith
  have act1 : Acts (fun _=>1) h := by
    intro y hy
    exact (compareBV ha0 H1 (hact y (compareBV hb0 H2 hy).1)).1
  have hx1 := (compareBV ha0 H1 hx).1
  intro xs hxs hconv
  have hxs1 : ∀ n,BV (fun _=>1) (xs n) := fun n=>(compareBV ha0 H1 (hxs n)).1
  have hconv1 := conv_compare (fun _=>by norm_num) hw0 ha H1 hx hxs hconv
  have HH := O h act1 x hx1 xs hxs1 hconv1
  exact conv_compare hw0 (fun _=>by norm_num) hb H2 (act1 x hx1) (fun n=>act1 _ (hxs1 n)) HH
end Water
