import ShortArc
namespace Spiral
open Set TopologicalSpace
noncomputable section

theorem centerLift_angle (E : AngularDomain) : liftAngle (centerLift E)=E.val := lifted_angle _ _ _
theorem centerLift_width (E : AngularDomain) : width (centerLift E)≤ell+2*eta :=
  lifted_width (Classical.choose_spec E.property)

theorem center_shift {T : NonemptyCompacts ℝ} (E : AngularDomain)
    (h : liftAngle T=E.val) (hw : width T≤1/2) :
    ∃ k : ℤ, mid T=center E+(k:ℝ) := by
  have hA : liftAngle T=liftAngle (centerLift E) := h.trans (centerLift_angle E).symm
  have hsum : width T+width (centerLift E)<1 := by
    have H := centerLift_width E
    norm_num [ell,eta] at H
    linarith
  obtain ⟨k,H,H'⟩ := same_lifts_shift hA hsum
  have hExt := extrema_shift H H'
  refine ⟨k,?_⟩
  change mid T=mid (centerLift E)+(k:ℝ)
  unfold mid
  linarith [hExt.1,hExt.2]

theorem mid_in_window_shift {T : NonemptyCompacts ℝ} (E : AngularDomain)
    (h : liftAngle T=E.val) (hw : width T≤1/2) (n : ℕ)
    (hL : (n:ℝ)≤mid T) (hR : mid T≤(n:ℝ)+1) :
    mid T=(n:ℝ)+center E := by
  obtain ⟨k,hk⟩ := center_shift E h hw
  have H := center_range E
  have h0 : 0<center E := by norm_num [ell,eta] at H; linarith [H.1]
  have h1 : center E<1 := by norm_num [ell,eta] at H; linarith [H.2]
  have he : k=(n:ℤ) := by
    rcases lt_trichotomy k (n:ℤ) with hl|he|hg
    · have H : (k:ℝ)+1≤n := by exact_mod_cast (show k+1≤(n:ℤ) by omega)
      linarith
    · exact he
    · have H : (n:ℝ)+1≤k := by exact_mod_cast (show (n:ℤ)+1≤k by omega)
      linarith
  rw [he,Int.cast_natCast] at hk
  linarith

/-- The original note's winding-class inequality, in normalized turns.
tCoord is exactly t/(2pi) on J, so the original threshold pi is 1/2. -/
def SourceW (s : Bool) (n : ℕ) : Set H :=
  {A | (A:Set P)⊆J s n ∧ ∃ E : AngularDomain, E.val=angleImage A ∧
    ∀ p∈A, |tCoord s n p-(n:ℝ)-center E|<1/2}

theorem Wclosed_source {s : Bool} {n : ℕ} (hn : 2≤n) {A : H}
    (hV : A∈V s) (h : A∈Wclosed s n) : A∈SourceW s n := by
  have hfit : A∈AngularGood := by
    rcases hV with hV|hV
    · exact hV
    · obtain ⟨p,hp⟩ := A.nonempty
      have H : 1+c/2<rad s p := hV hp
      linarith [J_rad_lt (h.1 hp),c_pos]
  let E : AngularDomain := ⟨angleImage A,hfit⟩
  let T := coordImage s n A
  have hmid : mid T=(n:ℝ)+center E := mid_in_window_shift E (coord_angle hn h.1) h.2.1 n h.2.2.1 h.2.2.2
  refine ⟨h.1,E,rfl,?_⟩
  intro p hp
  have ht : tCoord s n p∈T := (coordImage_mem _ _ _ _).mpr ⟨p,hp,rfl⟩
  have H1 := low_le ht
  have H2 := le_high ht
  have Hw : width T≤1/2 := h.2.1
  have Hm : mid T=(high T+low T)/2 := rfl
  apply abs_lt.mpr
  unfold width at Hw
  constructor <;> linarith

theorem source_Wclosed {s : Bool} {n : ℕ} (hn : 2≤n) {A : H} (h : A∈SourceW s n) :
    A∈Wclosed s n := by
  obtain ⟨hJ,E,hE,Hall⟩ := h
  let T := coordImage s n A
  have hang : liftAngle T=E.val := (coord_angle hn hJ).trans hE.symm
  have H (t : ℝ) (ht : t∈T) : |t-(n:ℝ)-center E|≤(ell+2*eta)/2 := by
    obtain ⟨p,hp,rfl⟩ := (coordImage_mem _ _ _ _).mp ht
    have hh := Hall p hp
    have hz : ang (tCoord s n p)∈E.val := by
      rw [←hang]
      exact (liftAngle_mem _ _).mpr ⟨tCoord s n p,(coordImage_mem _ _ _ _).mpr ⟨p,hp,rfl⟩,rfl⟩
    have hb := center_point_bound hz
    have hangle : ang (center E+n)=ang (center E) := ang_add_nat _ _
    rw [←hangle,ang_dist_eq (by rw [show tCoord s n p-(center E+n)=tCoord s n p-(n:ℝ)-center E by ring]; exact hh.le)] at hb
    simpa only [show tCoord s n p-(center E+n)=tCoord s n p-(n:ℝ)-center E by ring] using hb
  have hLo := abs_le.mp (H (low T) (low_mem T))
  have hHi := abs_le.mp (H (high T) (high_mem T))
  have hw : width T≤ell+2*eta := by unfold width; linarith [hLo.1,hHi.2]
  have hw' : width T≤1/2 := hw.trans (by norm_num [ell,eta])
  obtain ⟨k,hk⟩ := center_shift E hang hw'
  have hM : |mid T-(n:ℝ)-center E|≤(ell+2*eta)/2 := by
    unfold mid
    exact abs_le.mpr ⟨by linarith [hLo.1,hHi.1],by linarith [hLo.2,hHi.2]⟩
  have hk' : k=(n:ℤ) := by
    rcases lt_trichotomy k (n:ℤ) with hlt|he|hgt
    · have H : (k:ℝ)+1≤n := by exact_mod_cast (show k+1≤(n:ℤ) by omega)
      have hm := (abs_le.mp hM).1
      norm_num [ell,eta] at hm
      linarith
    · exact he
    · have H : (n:ℝ)+1≤k := by exact_mod_cast (show (n:ℤ)+1≤k by omega)
      have hm := (abs_le.mp hM).2
      norm_num [ell,eta] at hm
      linarith
  rw [hk',Int.cast_natCast] at hk
  have hc := center_range E
  change (A:Set P)⊆J s n ∧ width T≤1/2 ∧ (n:ℝ)≤mid T ∧ mid T≤(n:ℝ)+1
  exact ⟨hJ,hw',by norm_num [ell,eta] at hc; linarith [hc.1],by norm_num [ell,eta] at hc; linarith [hc.2]⟩

theorem source_W_iff {s : Bool} {n : ℕ} (hn : 2≤n) {A : H} (hV : A∈V s) :
    A∈SourceW s n ↔ A∈Wclosed s n :=
  ⟨source_Wclosed hn,Wclosed_source hn hV⟩

theorem source_winding_clopen (s : Bool) (n : ℕ) (hn : 2≤n)
    (V' : Set H) (hV' : V'⊆V s) :
    IsClopen {A : {A : H // A∈V' ∧ A∈Fullset} | A.val∈SourceW s n} := by
  let W : Set {A : H // A∈V' ∧ A∈Fullset} := {A | A.val∈SourceW s n}
  have he : W=Subtype.val ⁻¹' Wclosed s n := by
    ext A
    exact source_W_iff hn (hV' A.property.1)
  have he' : W=Subtype.val ⁻¹' Wopen s n := by
    ext A
    change A.val∈SourceW s n ↔ A.val∈Wopen s n
    rw [source_W_iff hn (hV' A.property.1)]
    exact ⟨Wclosed_into_open hn (hV' A.property.1),Wopen_into_closed A.property.2⟩
  change IsClopen W
  exact ⟨he.symm ▸ (show IsClosed (Subtype.val ⁻¹' Wclosed s n : Set {A:H // A∈V' ∧ A∈Fullset}) from (Wclosed_closed s n).preimage continuous_subtype_val),
    he'.symm ▸ (show IsOpen (Subtype.val ⁻¹' Wopen s n : Set {A:H // A∈V' ∧ A∈Fullset}) from (Wopen_open s n).preimage continuous_subtype_val)⟩

def Vdelta (δ : ℝ) : Set H := {A | ∃ B∈K, dist A B<δ}

/-- Restrict the equivalent winding class to the original note's
uniform Hausdorff neighborhood of K. -/
theorem exists_source_delta : ∃ δ>0, δ<c/4 ∧ δ<eta ∧
    (∀ s : Bool, Vdelta δ⊆V s) ∧
    ∀ s : Bool, ∀ n : ℕ, 2≤n →
      IsClopen {A : {A : H // A∈Vdelta δ ∧ A∈Fullset} | A.val∈SourceW s n} := by
  have hc : ∀ _ : Unit, IsOpen (V false∩V true) := fun _ => (V_open false).inter (V_open true)
  have hcover : K⊆⋃ _ : Unit, V false∩V true := by
    intro A hA
    exact mem_iUnion.mpr ⟨(),K_into_V false hA,K_into_V true hA⟩
  obtain ⟨ε,hε,H⟩ := lebesgue_number_lemma_of_metric K_compact hc hcover
  let δ := min (ε/2) (min (c/8) (eta/2))
  have hδ : 0<δ := lt_min (by linarith) (lt_min (by linarith [c_pos]) (by norm_num [eta]))
  have hδε : δ≤ε := (min_le_left _ _).trans (by linarith)
  have hδc : δ<c/4 := (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith [c_pos]))
  have hδη : δ<eta := (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (by norm_num [eta]))
  have hV (s : Bool) : Vdelta δ⊆V s := by
    rintro A ⟨B,hB,hAB⟩
    obtain ⟨i,Hi⟩ := H B hB
    have HA := Hi (Metric.mem_ball.mpr (hAB.trans_le hδε))
    cases s
    · exact HA.1
    · exact HA.2
  exact ⟨δ,hδ,hδc,hδη,hV,fun s n hn => source_winding_clopen s n hn _ (hV s)⟩

#print axioms source_W_iff
#print axioms source_winding_clopen
#print axioms exists_source_delta
end
end Spiral
