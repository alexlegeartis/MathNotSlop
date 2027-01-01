import GeometryInputs
open scoped BigOperators
namespace Winter
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
variable {p : V → Pt d} {F : Finset V} {G : Bool → Finset V}

def bisectorLength (fr : RidgeFrame p F G) : ℝ :=
  Real.sqrt (r2 (fr.u false+fr.u true))
def bisector (fr : RidgeFrame p F G) : Pt d :=
  sm (1/bisectorLength fr) (fr.u false+fr.u true)
def apex (fr : RidgeFrame p F G) (s : ℝ) : Pt d := sm (-s) (bisector fr)

theorem bisectorLength_pos (fr : RidgeFrame p F G) : 0 < bisectorLength fr :=
  Real.sqrt_pos.2 fr.notOpposite
theorem bisectorLength_sq (fr : RidgeFrame p F G) :
    bisectorLength fr ^ 2 = r2 (fr.u false+fr.u true) :=
  Real.sq_sqrt fr.notOpposite.le

theorem bisector_unit (fr : RidgeFrame p F G) : r2 (bisector fr)=1 := by
  rw [bisector,r2_sm,← bisectorLength_sq]
  field_simp [(bisectorLength_pos fr).ne']

theorem apex_radius (fr : RidgeFrame p F G) (s : ℝ) : r2 (apex fr s)=s^2 := by
  rw [apex,r2_sm,bisector_unit,mul_one]
  ring

theorem ip_u_bisector (fr : RidgeFrame p F G) (b : Bool) :
    ip (fr.u b) (bisector fr)=bisectorLength fr/2 := by
  have hr := bisectorLength_sq fr
  rw [r2_add,fr.unit,fr.unit] at hr
  rw [bisector,ip_sm,ip_add]
  cases b
  · rw [show ip (fr.u false) (fr.u false)=1 from fr.unit false]
    field_simp [(bisectorLength_pos fr).ne']
    linarith
  · rw [show ip (fr.u true) (fr.u true)=1 from fr.unit true,
      ip_symm (fr.u true) (fr.u false)]
    field_simp [(bisectorLength_pos fr).ne']
    linarith

theorem ip_bisector_ridge (fr : RidgeFrame p F G) (i : V) (hi : i ∈ F) :
    ip (bisector fr) (p i)=0 := by
  rw [ip_symm,bisector,ip_sm,ip_add,ip_symm (p i) (fr.u false),ip_symm (p i) (fr.u true),
    fr.orth false i hi,fr.orth true i hi]
  ring

theorem apex_edge_square (fr : RidgeFrame p F G) (b : Bool) (i : V)
    (hi : i ∈ G b) (s : ℝ) :
    d2 (p i) (apex fr s)=r2 (p i)+s^2+s*fr.lam b i*bisectorLength fr := by
  have h₀ := ip_combo_zero (ip_bisector_ridge fr) (fr.supp b i hi)
  have h : ip (p i) (bisector fr)=fr.lam b i*bisectorLength fr/2 := by
    conv_lhs => rw [ip_symm,fr.decomp b i hi,ip_add,ip_sm,h₀,
      ip_symm (bisector fr) (fr.u b),ip_u_bisector]
    ring
  rw [d2_formula,apex_radius,apex,ip_sm,h]
  ring

theorem support_slack {H : Finset V} {a : Pt d} {c : ℝ}
    (hr : RelIntZero p F)
    (hs : ∀ i, ip a (p i) ≤ c ∧ (i ∈ H ↔ ip a (p i)=c)) :
    0 ≤ c ∧ (c=0 ↔ F ⊆ H) := by
  obtain ⟨w,hpos,hzero,hone,hcomb⟩ := hr
  have hz : ip a (combo p w)=0 := by
    rw [show combo p w=0 from funext hcomb]
    simp [ip]
  rw [ip_combo] at hz
  have hsum : ∑ i, w i*(c-ip a (p i))=c := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib,← Finset.sum_mul,hone,hz,one_mul,sub_zero]
  have hnon (i : V) : 0 ≤ w i*(c-ip a (p i)) := by
    by_cases hi : i ∈ F
    · exact mul_nonneg (hpos i hi).le (sub_nonneg.mpr (hs i).1)
    · simp [hzero i hi]
  refine ⟨hsum ▸ Finset.sum_nonneg (fun i _ => hnon i),?_⟩
  constructor
  · intro hc i hi
    have hh := Finset.single_le_sum (f:=fun i => w i*(c-ip a (p i)))
      (fun j _ => hnon j) (Finset.mem_univ i)
    rw [hsum,hc] at hh
    have ht : c-ip a (p i) ≤ 0 := by
      rw [hc]
      exact nonpos_of_mul_nonpos_right hh (hpos i hi)
    exact (hs i).2.mpr (by linarith [(hs i).1])
  · intro hsub
    rw [← hsum]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i ∈ F
    · rw [(hs i).2.mp (hsub hi),sub_self,mul_zero]
    · simp [hzero i hi]

theorem support_ridge_zero {a : Pt d} {H : Finset V} (_hr : RelIntZero p F)
    (hc : ∀ i, ip a (p i) ≤ 0 ∧ (i ∈ H ↔ ip a (p i)=0))
    (hsub : F ⊆ H) :
    ∀ i ∈ F, ip a (p i)=0 :=
  fun i hi => (hc i).2.mp (hsub hi)

theorem support_ray_own (fr : RidgeFrame p F G) (rp : RidgePair p F G)
    {a : Pt d} (b : Bool)
    (hc : ∀ i, ip a (p i) ≤ 0 ∧ (i ∈ G b ↔ ip a (p i)=0)) :
    ip a (fr.u b)=0 := by
  obtain ⟨i,hi,hnot⟩ := Finset.exists_of_ssubset (rp.2.1 b).2
  have hh := (hc i).2.mp hi
  have hc' : ∀ j ∈ F, ip a (p j)=0 :=
    fun j hj => (hc j).2.mp ((rp.2.1 b).2.le hj)
  have hz : ip a (combo p (fr.w b i))=0 := by
    rw [ip_combo]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : j ∈ F
    · simp [hc' j hj]
    · simp [fr.supp b i hi j hj]
  rw [fr.decomp b i hi,ip_add,ip_sm,hz,zero_add] at hh
  exact (mul_eq_zero.mp hh).resolve_left (fr.positive b i hi hnot).ne'

theorem support_ray_other (fr : RidgeFrame p F G) (rp : RidgePair p F G)
    {a : Pt d} (b : Bool)
    (hc : ∀ i, ip a (p i) ≤ 0 ∧ (i ∈ G b ↔ ip a (p i)=0)) :
    ip a (fr.u (!b))<0 := by
  obtain ⟨i,hi,hnot⟩ := Finset.exists_of_ssubset (rp.2.1 (!b)).2
  have hi' : i ∉ G b := by
    intro h
    apply hnot
    rw [← rp.2.2.2]
    cases b
    · exact Finset.mem_inter.mpr ⟨h,hi⟩
    · exact Finset.mem_inter.mpr ⟨hi,h⟩
  have hh : ip a (p i)<0 := lt_of_le_of_ne (hc i).1 (fun h => hi' ((hc i).2.mpr h))
  have hc' : ∀ j ∈ F, ip a (p j)=0 :=
    fun j hj => (hc j).2.mp ((rp.2.1 b).2.le hj)
  have hz : ip a (combo p (fr.w (!b) i))=0 := by
    rw [ip_combo]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : j ∈ F
    · simp [hc' j hj]
    · simp [fr.supp (!b) i hi j hj]
  rw [fr.decomp (!b) i hi,ip_add,ip_sm,hz,zero_add] at hh
  exact neg_of_mul_neg_right hh (fr.positive (!b) i hi hnot).le

theorem beyond_incident (fr : RidgeFrame p F G) (rp : RidgePair p F G)
    (hr : RelIntZero p F) (s : ℝ) (hs : 0 < s) {a : Pt d} {c : ℝ}
    (b : Bool) (hc : ∀ i, ip a (p i) ≤ c ∧ (i ∈ G b ↔ ip a (p i)=c)) :
    c < ip a (apex fr s) := by
  have hc0 := (support_slack hr hc).2.mpr (rp.2.1 b).2.le
  subst c
  have hh₁ := support_ray_own fr rp b hc
  have hh₂ := support_ray_other fr rp b hc
  have hneg : ip a (fr.u false)+ip a (fr.u true)<0 := by
    cases b <;> simp at hh₁ hh₂ <;> linarith
  rw [apex,ip_sm,bisector,ip_sm,ip_add]
  exact mul_pos_of_neg_of_neg (neg_neg_of_pos hs)
    (mul_neg_of_pos_of_neg (one_div_pos.mpr (bisectorLength_pos fr)) hneg)

theorem ray_as_combo (fr : RidgeFrame p F G) (rp : RidgePair p F G) (b : Bool) :
    ∃ w : V → ℝ, fr.u b=combo p w := by
  classical
  obtain ⟨i,hi,hni⟩ := Finset.exists_of_ssubset (rp.2.1 b).2
  let v : V → ℝ := fun j => if j=i then 1 else 0
  have hv : combo p v=p i := by
    funext k
    simp [combo,v]
  have hn := (fr.positive b i hi hni).ne'
  refine ⟨fun j => (1/fr.lam b i)*(v-fr.w b i) j,?_⟩
  rw [combo_sm,combo_sub,hv,fr.decomp b i hi]
  funext k
  simp [sm]
  field_simp [hn]

theorem apex_affine (fr : RidgeFrame p F G) (rp : RidgePair p F G)
    (hr : RelIntZero p F) (s : ℝ) : AffineMember p (apex fr s) := by
  obtain ⟨v,hv⟩ := ray_as_combo fr rp false
  obtain ⟨w,hw⟩ := ray_as_combo fr rp true
  let a : V → ℝ := fun i => (-s)*((1/bisectorLength fr)*(v+w) i)
  have ha : apex fr s=combo p a := by
    rw [apex,bisector,hv,hw,← combo_add,← combo_sm,← combo_sm]
  obtain ⟨z,hpos,hzero,hsum,hz⟩ := hr
  have hz' : combo p z=0 := funext hz
  let b := a+fun i => (1-∑ j, a j)*z i
  refine ⟨b, ?_, ?_⟩
  · simp [b,Finset.sum_add_distrib,← Finset.mul_sum,hsum]
  · calc
      apex fr s = combo p a := ha
      _ = combo p b := by
        rw [show b=a+(fun i => (1-∑ j, a j)*z i) from rfl,combo_add]
        rw [combo_sm p z (1-∑ j, a j),hz']
        funext k
        simp [sm]

end
end Winter
