import Trap
namespace Spiral
open Set TopologicalSpace
noncomputable section

def Iset (s : Bool) (m : ℕ) : Set H := family (IArc s m) 0 (1-ell)
theorem Iset_compact (s : Bool) (m : ℕ) : IsCompact (Iset s m) := family_compact (I_cont _ _) _ _
theorem Iset_connected (s : Bool) (m : ℕ) : IsConnected (Iset s m) := family_connected (I_cont _ _) (by norm_num [ell])
theorem Iset_C (s : Bool) (m : ℕ) : Iset s m⊆Cset := by rintro _ ⟨a,ha,rfl⟩; exact I_in_C _ _ ha.1

theorem IArc_rad {s : Bool} {m : ℕ} {a : ℝ} (ha : a∈Param) {p : P} (hp : p∈IArc s m a) :
    |rad s p-1|≤radiusOffset (m+1) := by
  obtain ⟨u,hu,rfl⟩ := (segment_mem _ _ _ _ _).mp hp
  simp only [inTurn,inCurve,rad_embed]
  have h : (m+1:ℝ)≤a+(a+ell-a)*u+(m+1) := by
    have ha0 := ha.1
    unfold ell
    nlinarith [hu.1]
  rw [show 1-radiusOffset (a+(a+ell-a)*u+(m+1))-1= -radiusOffset (a+(a+ell-a)*u+(m+1)) by ring,
    abs_neg,abs_of_nonneg (offset_pos _).le]
  exact offset_mono h

theorem IArc_near (s : Bool) (m : ℕ) {a : ℝ} (ha : a∈Param) :
    dist (IArc s m a) (MArc s a)≤radiusOffset (m+1) :=
  sameAngle_near_M (offset_pos _).le (I_angle _ _ _) (fun _ hp => IArc_rad ha hp)

theorem IArc_strip (s : Bool) (m : ℕ) {a : ℝ} (ha : a∈Param) :
    (IArc s m a : Set P)⊆J s (m+1) := by
  intro p hp
  obtain ⟨u,hu,rfl⟩ := (segment_mem_interval (show a≤a+ell by norm_num [ell])).mp hp
  refine ⟨u+(m+1),⟨?_,?_⟩,rfl⟩
  · push_cast
    have h := ha.1
    linarith [hu.1]
  · push_cast
    have h := ha.2
    linarith [hu.2]

theorem IArc_coord (s : Bool) (m : ℕ) {a : ℝ} (ha : a∈Param) :
    (coordImage s (m+1) (IArc s m a):Set ℝ)=Icc ((m:ℝ)+1+a) ((m:ℝ)+1+a+ell) := by
  ext t
  change t∈coordImage s (m+1) (IArc s m a) ↔ _
  rw [coordImage_mem]
  constructor
  · rintro ⟨p,hp,rfl⟩
    obtain ⟨u,hu,rfl⟩ := (segment_mem_interval (show a≤a+ell by norm_num [ell])).mp hp
    have hm : 0≤(m:ℝ) := by positivity
    have h0 : 1≤u+(m+1:ℝ) := by linarith [ha.1,hu.1]
    have h1 : u+(m+1:ℝ)≤(m+1:ℕ)+2 := by push_cast; linarith [ha.2,hu.2]
    rw [inTurn,tCoord_exact _ _ h0 h1]
    exact ⟨by linarith [hu.1],by linarith [hu.2]⟩
  · intro ht
    let u := t-((m:ℝ)+1)
    have hu : u∈Icc a (a+ell) := ⟨by dsimp [u]; linarith [ht.1],by dsimp [u]; linarith [ht.2]⟩
    have hm : 0≤(m:ℝ) := by positivity
    have h0 : 1≤u+(m+1:ℝ) := by linarith [ha.1,hu.1]
    have h1 : u+(m+1:ℝ)≤(m+1:ℕ)+2 := by push_cast; linarith [ha.2,hu.2]
    refine ⟨inTurn s m u,(segment_mem_interval (show a≤a+ell by norm_num [ell])).mpr ⟨u,hu,rfl⟩,?_⟩
    rw [inTurn,tCoord_exact _ _ h0 h1]
    dsimp [u]
    ring

theorem IArc_low (s : Bool) (m : ℕ) {a : ℝ} (ha : a∈Param) :
    low (coordImage s (m+1) (IArc s m a))=(m:ℝ)+1+a := by
  have h := IArc_coord s m ha
  rw [low,h,csInf_Icc (by norm_num [ell])]
theorem IArc_high (s : Bool) (m : ℕ) {a : ℝ} (ha : a∈Param) :
    high (coordImage s (m+1) (IArc s m a))=(m:ℝ)+1+a+ell := by
  have h := IArc_coord s m ha
  rw [high,h,csSup_Icc (by norm_num [ell])]

theorem Iset_V (s : Bool) (m : ℕ) : Iset s m⊆V s := by
  rintro A ⟨a,ha,rfl⟩
  exact Or.inl ⟨a,ha,by rw [I_angle,dist_self]; norm_num [eta]⟩

theorem Iset_winding (s : Bool) (m : ℕ) : Iset s m⊆Wclosed s (m+1) := by
  rintro A ⟨a,ha,rfl⟩
  refine ⟨IArc_strip s m ha,?_⟩
  unfold width mid
  rw [IArc_low s m ha,IArc_high s m ha]
  push_cast
  have h1 := ha.1
  have h2 := ha.2
  unfold ell at *
  constructor
  · linarith
  · constructor <;> linarith

def MM (s : Bool) : H2 := ⟨⟨Mset s,Mset_compact s⟩,(Mset_connected s).nonempty⟩
def II (s : Bool) (m : ℕ) : H2 := ⟨⟨Iset s m,Iset_compact s m⟩,(Iset_connected s m).nonempty⟩
def KK : H2 := ⟨⟨K,K_compact⟩,K_connected.nonempty⟩

theorem II_MM_near (s : Bool) (m : ℕ) : dist (II s m) (MM s)≤radiusOffset (m+1) := by
  apply nc_dist_le (offset_pos _).le
  · rintro A ⟨a,ha,rfl⟩
    exact ⟨MArc s a,⟨a,ha,rfl⟩,IArc_near s m ha⟩
  · rintro A ⟨a,ha,rfl⟩
    exact ⟨IArc s m a,⟨a,ha,rfl⟩,by rw [dist_comm]; exact IArc_near s m ha⟩

theorem disjoint_Msets : Disjoint (Mset false) (Mset true) := by
  apply Set.disjoint_left.mpr
  intro A h1 h2
  obtain ⟨a,ha,rfl⟩ := h1
  obtain ⟨b,hb,he⟩ := h2
  obtain ⟨p,hp⟩ := (MArc false a).nonempty
  have hp2 : p∈MArc true b := by rwa [he]
  have h1 := M_rad hp
  have h2 := M_rad hp2
  change p.1=1 at h1
  change 4-p.1=1 at h2
  linarith

theorem trapped_rad {s : Bool} {n : ℕ} {A : H} (hA : A∈Wclosed s n) {p : P} (hp : p∈A) :
    |rad s p-1|≤radiusOffset ((n:ℝ)-1/2) := by
  obtain ⟨u,hu,rfl⟩ := hA.1 hp
  simp only [inCurve,rad_embed]
  rw [show 1-radiusOffset u-1= -radiusOffset u by ring,abs_neg,abs_of_nonneg (offset_pos _).le]
  exact offset_mono hu.1

#print axioms II_MM_near
#print axioms Iset_winding
end
end Spiral
