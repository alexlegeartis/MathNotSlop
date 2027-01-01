import Lifts
namespace Spiral
open Set TopologicalSpace
open scoped Topology
noncomputable section

def J (s : Bool) (n : ℕ) : Set P :=
  inCurve s '' Icc ((n:ℝ)-1/2) ((n:ℝ)+3/2)

theorem J_compact (s : Bool) (n : ℕ) : IsCompact (J s n) :=
  isCompact_Icc.image (in_cont s)
theorem J_rad_lt {s : Bool} {n : ℕ} {p : P} (hp : p∈J s n) : rad s p<1 := by
  obtain ⟨u,hu,rfl⟩ := hp
  simp only [inCurve,rad_embed]
  linarith [offset_pos u]

/-- Continuous global extension of the unwrapped strip coordinate. -/
def tCoord (s : Bool) (n : ℕ) (p : P) : ℝ :=
  c/max (c/((n:ℝ)+2)) (1-rad s p)

theorem tCoord_cont (s : Bool) (n : ℕ) : Continuous (tCoord s n) := by
  unfold tCoord
  apply continuous_const.div (continuous_const.max (continuous_const.sub (rad_cont s)))
  intro p
  have hp : 0<c/((n:ℝ)+2) := by positivity [c_pos]
  exact ne_of_gt (hp.trans_le (le_max_left _ _))

theorem tCoord_exact (s : Bool) (n : ℕ) {u : ℝ} (hu : 1≤u) (hun : u≤(n:ℝ)+2) :
    tCoord s n (inCurve s u)=u := by
  have hu0 : 0<u := by linarith
  have hden : 0<(n:ℝ)+2 := by positivity
  have h : c/((n:ℝ)+2)≤c/u :=
    div_le_div_of_nonneg_left c_pos.le hu0 hun
  unfold tCoord inCurve
  rw [rad_embed,show 1-(1-radiusOffset u)=radiusOffset u by ring,offset_of_ge hu,max_eq_right h]
  field_simp [ne_of_gt c_pos]

theorem tCoord_plateau (s : Bool) (n : ℕ) {u : ℝ} (hu : (n:ℝ)+2<u) :
    tCoord s n (inCurve s u)=(n:ℝ)+2 := by
  have h0 : 0≤(n:ℝ) := by positivity
  have h1 : 1≤u := by linarith
  have hden : 0<(n:ℝ)+2 := by positivity
  have h : c/u≤c/((n:ℝ)+2) :=
    div_le_div_of_nonneg_left c_pos.le hden hu.le
  unfold tCoord inCurve
  rw [rad_embed,show 1-(1-radiusOffset u)=radiusOffset u by ring,offset_of_ge h1,max_eq_left h]
  field_simp [ne_of_gt c_pos]

theorem tCoord_J {s : Bool} {n : ℕ} (hn : 2≤n) {p : P} (hp : p∈J s n) :
    ∃ u∈Icc ((n:ℝ)-1/2) ((n:ℝ)+3/2), inCurve s u=p ∧ tCoord s n p=u := by
  obtain ⟨u,hu,rfl⟩ := hp
  have hn' : (2:ℝ)≤n := by exact_mod_cast hn
  exact ⟨u,hu,rfl,tCoord_exact _ _ (by linarith [hu.1]) (by linarith [hu.2])⟩

def openStrip (s : Bool) (n : ℕ) : Set P :=
  {p | rad s p<1 ∧ (n:ℝ)-1/2<tCoord s n p ∧ tCoord s n p<(n:ℝ)+3/2}

theorem openStrip_open (s : Bool) (n : ℕ) : IsOpen (openStrip s n) :=
  (isOpen_lt (rad_cont s) continuous_const).inter
    ((isOpen_lt continuous_const (tCoord_cont s n)).inter (isOpen_lt (tCoord_cont s n) continuous_const))

theorem openStrip_into_J {s : Bool} {n : ℕ} {p : P} (hp : p∈X) (h : p∈openStrip s n) : p∈J s n := by
  obtain ⟨u,hu,rfl⟩ := inner_only hp h.1
  have hun : u≤(n:ℝ)+2 := by
    by_contra H
    have H' := tCoord_plateau s n (lt_of_not_ge H)
    have hhi := h.2.2
    rw [H'] at hhi
    linarith
  have he := tCoord_exact s n hu hun
  have hlo := h.2.1
  have hhi := h.2.2
  rw [he] at hlo hhi
  exact ⟨u,⟨hlo.le,hhi.le⟩,rfl⟩

def coordImage (s : Bool) (n : ℕ) (A : H) : NonemptyCompacts ℝ :=
  A.map (tCoord s n) (tCoord_cont s n)
theorem coordImage_cont (s : Bool) (n : ℕ) : Continuous (coordImage s n) :=
  (tCoord_cont s n).nonemptyCompacts_map
theorem coordImage_mem (s : Bool) (n : ℕ) (A : H) (u : ℝ) :
    u∈coordImage s n A ↔ ∃ p∈A, tCoord s n p=u := Iff.rfl
theorem coord_angle {s : Bool} {n : ℕ} (hn : 2≤n) {A : H} (hA : (A:Set P)⊆J s n) :
    liftAngle (coordImage s n A)=angleImage A := by
  apply NonemptyCompacts.ext
  ext z
  change z∈liftAngle (coordImage s n A) ↔ z∈angleImage A
  constructor
  · rintro hz
    obtain ⟨u,hu,rfl⟩ := (liftAngle_mem _ _).mp hz
    obtain ⟨p,hp,rfl⟩ := (coordImage_mem _ _ _ _).mp hu
    obtain ⟨t,ht,he,hte⟩ := tCoord_J hn (hA hp)
    exact (angleImage_mem _ _).mpr ⟨p,hp,by rw [hte,←he]; rfl⟩
  · rintro hz
    obtain ⟨p,hp,rfl⟩ := (angleImage_mem _ _).mp hz
    obtain ⟨t,ht,he,hte⟩ := tCoord_J hn (hA hp)
    exact (liftAngle_mem _ _).mpr ⟨tCoord s n p,(coordImage_mem _ _ _ _).mpr ⟨p,hp,rfl⟩,by rw [hte,←he]; rfl⟩

def AngularGood : Set H :=
  {A | ∃ a∈Param, dist (angleImage A) (circularArc a)<eta}
theorem angular_open : IsOpen AngularGood := by
  have H : AngularGood=⋃ a∈Param,{A : H | dist (angleImage A) (circularArc a)<eta} := by
    ext A; simp [AngularGood]
  rw [H]
  exact isOpen_iUnion fun a => isOpen_iUnion fun _ =>
    isOpen_lt (angleImage_cont.dist continuous_const) continuous_const

def Far (s : Bool) : Set H := {A | (A:Set P)⊆{p | 1+c/2<rad s p}}
def V (s : Bool) : Set H := AngularGood∪Far s

theorem V_open (s : Bool) : IsOpen (V s) :=
  angular_open.union (NonemptyCompacts.isOpen_subsets_of_isOpen (isOpen_lt continuous_const (rad_cont s)))

theorem K_into_V (s : Bool) : K⊆V s := by
  intro A hA
  rcases K_split s hA with h|h|h
  · obtain ⟨a,ha,hang⟩ := (Kside_angle_rad h).1
    exact Or.inl ⟨a,ha,by rw [hang,dist_self]; norm_num [eta]⟩
  · exact Or.inr (fun p hp => by change 1+c/2<rad s p; have H := (K0_rad h s p hp).1; linarith [c_pos])
  · apply Or.inr
    intro p hp
    have H := (Kside_angle_rad h).2 p hp
    rw [rad_other] at H
    change 1+c/2<rad s p
    linarith [H.2,c_lt]

def Near (s : Bool) := {A : H | A∈V s ∧ A∈Fullset}
def Wclosed (s : Bool) (n : ℕ) : Set H :=
  {A | (A:Set P)⊆J s n ∧ width (coordImage s n A)≤1/2 ∧
    (n:ℝ)≤mid (coordImage s n A) ∧ mid (coordImage s n A)≤(n:ℝ)+1}
def Wopen (s : Bool) (n : ℕ) : Set H :=
  {A | (A:Set P)⊆openStrip s n ∧ width (coordImage s n A)<1/2 ∧
    (n:ℝ)<mid (coordImage s n A) ∧ mid (coordImage s n A)<(n:ℝ)+1}

theorem Wclosed_closed (s : Bool) (n : ℕ) : IsClosed (Wclosed s n) :=
  (NonemptyCompacts.isClosed_subsets_of_isClosed (J_compact s n).isClosed).inter
    ((isClosed_le (width_cont.comp (coordImage_cont s n)) continuous_const).inter
      ((isClosed_le continuous_const (mid_cont.comp (coordImage_cont s n))).inter
        (isClosed_le (mid_cont.comp (coordImage_cont s n)) continuous_const)))

theorem Wopen_open (s : Bool) (n : ℕ) : IsOpen (Wopen s n) :=
  (NonemptyCompacts.isOpen_subsets_of_isOpen (openStrip_open s n)).inter
    ((isOpen_lt (width_cont.comp (coordImage_cont s n)) continuous_const).inter
      ((isOpen_lt continuous_const (mid_cont.comp (coordImage_cont s n))).inter
        (isOpen_lt (mid_cont.comp (coordImage_cont s n)) continuous_const)))

theorem Wclosed_into_open {s : Bool} {n : ℕ} (hn : 2≤n) {A : H}
    (hV : A∈V s) (h : A∈Wclosed s n) : A∈Wopen s n := by
  have hfit : A∈AngularGood := by
    rcases hV with hV|hV
    · exact hV
    · obtain ⟨p,hp⟩ := A.nonempty
      have H : 1+c/2<rad s p := hV hp
      linarith [J_rad_lt (h.1 hp),c_pos]
  obtain ⟨a,ha,hfit⟩ := hfit
  rw [←coord_angle hn h.1] at hfit
  obtain ⟨hw,hm1,hm2,Hall⟩ := fit_slack ha hfit h.2.1 n h.2.2.1 h.2.2.2
  refine ⟨?_,by unfold ell eta at hw; linarith,by unfold ell eta at hm1; linarith,by unfold ell eta at hm2; linarith⟩
  intro p hp
  have H := Hall (tCoord s n p) ((coordImage_mem _ _ _ _).mpr ⟨p,hp,rfl⟩)
  refine ⟨J_rad_lt (h.1 hp),?_,?_⟩
  · have ha' := ha.1; unfold eta at H; linarith [H.1]
  · have ha' := ha.2; unfold eta ell at H ha'; linarith [H.2]

theorem Wopen_into_closed {s : Bool} {n : ℕ} {A : H}
    (hX : A∈Fullset) (h : A∈Wopen s n) : A∈Wclosed s n :=
  ⟨fun p hp => openStrip_into_J (hX hp) (h.1 hp),h.2.1.le,h.2.2.1.le,h.2.2.2.le⟩

def Wsub (s : Bool) (n : ℕ) : Set (Near s) := {A | A.val∈Wclosed s n}

theorem Wsub_clopen (s : Bool) (n : ℕ) (hn : 2≤n) : IsClopen (Wsub s n) := by
  have he : Wsub s n={A : Near s | A.val∈Wopen s n} := by
    ext A
    exact ⟨Wclosed_into_open hn A.property.1,Wopen_into_closed A.property.2⟩
  refine ⟨(Wclosed_closed s n).preimage continuous_subtype_val,?_⟩
  rw [he]
  exact (Wopen_open s n).preimage continuous_subtype_val

/-- Relative clopen trap for arbitrary connected families of compact sets. -/
theorem winding_trap {s : Bool} {n : ℕ} (hn : 2≤n) {D : Set H}
    (hD : IsConnected D) (hV : D⊆V s) (hX : D⊆Fullset)
    (hmeet : (D∩Wclosed s n).Nonempty) : D⊆Wclosed s n := by
  let D' : Set (Near s) := Subtype.val ⁻¹' D
  have he : Subtype.val '' D'=D := by
    apply image_preimage_eq_of_subset
    intro A hA
    exact ⟨⟨A,hV hA,hX hA⟩,rfl⟩
  have hD' : IsPreconnected D' := Topology.IsInducing.subtypeVal.isPreconnected_image.mp (by rw [he]; exact hD.isPreconnected)
  have hm : (D'∩Wsub s n).Nonempty := by
    obtain ⟨A,hA,hW⟩ := hmeet
    exact ⟨⟨A,hV hA,hX hA⟩,hA,hW⟩
  have H := hD'.subset_isClopen (Wsub_clopen s n hn) hm
  intro A hA
  exact H (show (⟨A,hV hA,hX hA⟩:Near s)∈D' from hA)

#print axioms winding_trap
end
end Spiral
