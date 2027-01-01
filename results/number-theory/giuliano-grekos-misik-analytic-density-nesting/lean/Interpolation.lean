import Reflection

open Filter Set Finset Real
open scoped Topology
namespace Density

noncomputable section

theorem crossing_exists (C : Clock) (y : ℝ) : ∃ n, y<C.H n :=
  (C.top.eventually (eventually_gt_atTop y)).exists

def nextClock (C : Clock) (y : ℝ) : ℕ := Nat.find (crossing_exists C y)
def floorClock (C : Clock) (y : ℝ) : ℕ := nextClock C y-1

theorem floor_bracket (C : Clock) (h0 : C.H 0=0) {y : ℝ} (hy : 0≤y) :
    C.H (floorClock C y)≤y ∧ y<C.H (floorClock C y+1) := by
  have hn := Nat.find_spec (crossing_exists C y)
  have hn' : 0<nextClock C y := by
    by_contra! h
    have hz : nextClock C y=0 := by omega
    change y<C.H (nextClock C y) at hn
    rw [hz,h0] at hn
    linarith
  have he : floorClock C y+1=nextClock C y := by unfold floorClock; omega
  refine ⟨?_,?_⟩
  · have hh : floorClock C y<nextClock C y := by omega
    exact not_lt.mp (Nat.find_min (crossing_exists C y) hh)
  · rw [he]; exact hn

theorem floor_at_clock (C : Clock) (h0 : C.H 0=0) (n : ℕ) :
    floorClock C (C.H n)=n := by
  obtain ⟨h1,h2⟩ := floor_bracket C h0 (C.nonneg n)
  apply le_antisymm
  · by_contra! h
    exact (not_le_of_gt (C.mono h)) h1
  · by_contra! h
    have hh := C.mono.monotone (show floorClock C (C.H n)+1≤n by omega)
    exact (not_le_of_gt h2) hh

theorem floor_ge (C : Clock) (h0 : C.H 0=0) {y : ℝ} {N : ℕ} (hy : C.H N≤y) :
    N≤floorClock C y := by
  have hy0 := (C.nonneg N).trans hy
  have hh := (floor_bracket C h0 hy0).2
  by_contra! h
  have hm := C.mono.monotone (show floorClock C y+1≤N by omega)
  linarith

theorem floor_tendsto (C : Clock) (h0 : C.H 0=0) :
    Tendsto (floorClock C) atTop atTop := by
  apply tendsto_atTop.mpr
  intro N
  exact (eventually_ge_atTop (C.H N)).mono fun _ hy => floor_ge C h0 hy

/-- U(y) is the cumulative selected clock length, linearly interpolated
    within the current cell, divided by y. For y>0 this is exactly the
    integral of the cell indicator over [0,y] divided by y. -/
def interp (C : Clock) (a : ℕ→ℝ) (y : ℝ) :=
  (cum C a (floorClock C y)+(y-C.H (floorClock C y))*a (floorClock C y))/y

theorem interp_at_clock (C : Clock) (h0 : C.H 0=0) (a : ℕ→ℝ) (n : ℕ) :
    interp C a (C.H n)=ordinary C a n := by
  unfold interp ordinary
  rw [floor_at_clock C h0 n,sub_self,zero_mul,add_zero]

theorem interp_bounds (C : Clock) (h0 : C.H 0=0) (a : ℕ→ℝ) (ha : UnitSeq a) {y : ℝ}
    (hy : 0<y) : 0 ≤ interp C a y ∧ interp C a y≤1 := by
  let n := floorClock C y
  have hn : C.H n≤y := (floor_bracket C h0 hy.le).1
  change 0≤(cum C a n+(y-C.H n)*a n)/y ∧ (cum C a n+(y-C.H n)*a n)/y≤1
  refine ⟨div_nonneg (add_nonneg (cum_nonneg C a ha n)
    (mul_nonneg (sub_nonneg.mpr hn) (ha n).1)) hy.le,?_⟩
  apply (div_le_iff₀ hy).mpr
  linarith [cum_le C a ha n,mul_le_of_le_one_right (sub_nonneg.mpr hn) (ha n).2]

theorem interp_gap (C : Clock) (h0 : C.H 0=0) (a : ℕ→ℝ) (ha : UnitSeq a) {y : ℝ}
    (hy : 0<y) (hn : 0<floorClock C y) :
    |interp C a y-ordinary C a (floorClock C y)|≤1-C.H (floorClock C y)/y := by
  let n := floorClock C y
  have hn' : 0<C.H n := clock_pos_ne_zero C hn
  have hny : C.H n≤y := (floor_bracket C h0 hy.le).1
  let p := C.H n/y
  have hp0 : 0≤p := div_nonneg hn'.le hy.le
  have hp1 : p≤1 := (div_le_one hy).mpr hny
  let v := (y-C.H n)*a n/y
  have hv0 : 0≤v := div_nonneg (mul_nonneg (sub_nonneg.mpr hny) (ha n).1) hy.le
  have hv1 : v≤1-p := by
    dsimp [v,p]
    rw [← div_self hy.ne',← sub_div]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (sub_nonneg.mpr hny) (ha n).2) hy.le
  have he : interp C a y=p*ordinary C a n+v := by
    have hn0 : C.H (floorClock C y) ≠ 0 := hn'.ne'
    unfold interp ordinary p v n
    field_simp [hy.ne',hn0]
    <;> ring
  have hb := ordinary_bounds C a ha n
  change |interp C a y-ordinary C a n|≤1-p
  rw [he,abs_le]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hb.2 (sub_nonneg.mpr hp1)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hp1) hb.1]

theorem floor_compare (C : Clock) (h0 : C.H 0=0) (hf : FineClock C) {e : ℝ} (he : 0<e) :
    ∀ᶠ y in (atTop : Filter ℝ), (1-e)*y≤C.H (floorClock C y) := by
  obtain ⟨N,hN⟩ := hf e he
  filter_upwards [eventually_gt_atTop (0:ℝ),(floor_tendsto C h0).eventually (eventually_ge_atTop N)] with y hy hn
  by_cases hh : e≤1
  · have hb := floor_bracket C h0 hy.le
    exact (mul_le_mul_of_nonneg_left hb.2.le (sub_nonneg.mpr hh)).trans (hN _ hn)
  · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) hy.le).trans (C.nonneg _)

theorem interp_eventually_close (C : Clock) (h0 : C.H 0=0) (hf : FineClock C)
    (a : ℕ→ℝ) (ha : UnitSeq a) {e : ℝ} (he : 0<e) :
    ∀ᶠ y in (atTop : Filter ℝ), |interp C a y-ordinary C a (floorClock C y)|≤e := by
  filter_upwards [eventually_gt_atTop (0:ℝ),(floor_tendsto C h0).eventually (eventually_gt_atTop (0:ℕ)),
    floor_compare C h0 hf he] with y hy hn hh
  have hgap := interp_gap C h0 a ha hy hn
  apply hgap.trans
  rw [← div_self hy.ne',← sub_div]
  exact (div_le_iff₀ hy).mpr (by linarith)

theorem interp_upper_iff (C : Clock) (h0 : C.H 0=0) (hf : FineClock C)
    (a : ℕ→ℝ) (ha : UnitSeq a) {d : ℝ} :
    Upper atTop (interp C a) d ↔ Upper atTop (ordinary C a) d := by
  constructor
  · intro hu e he
    have hh := C.top.eventually (hu e he)
    exact hh.mono fun n hn => by simpa [interp_at_clock C h0 a n] using hn
  · intro hu e he
    filter_upwards [(floor_tendsto C h0).eventually (hu (e/2) (by positivity)),
      interp_eventually_close C h0 hf a ha (show 0<e/2 by positivity)] with y hy hclose
    have hh := abs_le.mp hclose
    linarith [hh.2]

theorem interp_lower_iff (C : Clock) (h0 : C.H 0=0) (hf : FineClock C)
    (a : ℕ→ℝ) (ha : UnitSeq a) {d : ℝ} :
    Lower atTop (interp C a) d ↔ Lower atTop (ordinary C a) d := by
  constructor
  · intro hu e he
    have hh := C.top.eventually (hu e he)
    exact hh.mono fun n hn => by simpa [interp_at_clock C h0 a n] using hn
  · intro hu e he
    filter_upwards [(floor_tendsto C h0).eventually (hu (e/2) (by positivity)),
      interp_eventually_close C h0 hf a ha (show 0<e/2 by positivity)] with y hy hclose
    have hh := abs_le.mp hclose
    linarith [hh.1]

theorem interp_endpoints (C : Clock) (h0 : C.H 0=0) (hf : FineClock C) (a : ℕ→ℝ) (ha : UnitSeq a) :
    liminf (interp C a) atTop=liminf (ordinary C a) atTop ∧
    limsup (interp C a) atTop=limsup (ordinary C a) atTop := by
  have hi : ∀ᶠ y in atTop, 0 ≤ interp C a y ∧ interp C a y≤1 :=
    (eventually_gt_atTop (0:ℝ)).mono fun y hy => interp_bounds C h0 a ha hy
  have ho : ∀ᶠ n in atTop, 0≤ordinary C a n ∧ ordinary C a n≤1 :=
    Eventually.of_forall (ordinary_bounds C a ha)
  constructor
  · apply le_antisymm
    · exact (lower_iff ho).mp ((interp_lower_iff C h0 hf a ha).mp ((lower_iff hi).mpr le_rfl))
    · exact (lower_iff hi).mp ((interp_lower_iff C h0 hf a ha).mpr ((lower_iff ho).mpr le_rfl))
  · apply le_antisymm
    · exact (upper_iff hi).mp ((interp_upper_iff C h0 hf a ha).mpr ((upper_iff ho).mpr le_rfl))
    · exact (upper_iff ho).mp ((interp_upper_iff C h0 hf a ha).mp ((upper_iff hi).mpr le_rfl))

def ContinuousPlateau (C : Clock) (a : ℕ→ℝ) (d : ℝ) : Prop :=
  ∀ l>0, ∀ u>l, ∀ e>0, ∀ M>0, ∃ y>M, ∀ z : ℝ,
    l*y≤z → z≤u*y → |interp C a z-d|≤e

theorem continuous_plateau_iff (C : Clock) (h0 : C.H 0=0) (hf : FineClock C) (a : ℕ→ℝ) (ha : UnitSeq a) (d : ℝ) :
    ContinuousPlateau C a d ↔ Plateau C a d := by
  constructor
  · intro hp l hl u hul e he M hM
    obtain ⟨y,hy,hwin⟩ := hp l hl u hul e he M hM
    exact ⟨y,hy,fun n hnl hnu => by simpa [interp_at_clock C h0 a n] using hwin (C.H n) hnl hnu⟩
  · intro hp l hl u hul e he M hM
    obtain ⟨Z,hZ⟩ := eventually_atTop.mp ((interp_eventually_close C h0 hf a ha (show 0<e/2 by positivity)).and
      (floor_compare C h0 hf (show 0<(1/2:ℝ) by norm_num)))
    let M' := max M (Z/l)
    have hM' : 0<M' := hM.trans_le (le_max_left _ _)
    obtain ⟨y,hy,hwin⟩ := hp (l/2) (by positivity) u (by linarith) (e/2) (by positivity) M' hM'
    have hyM : M<y := (le_max_left _ _).trans_lt hy
    refine ⟨y,hyM,fun z hz1 hz2 => ?_⟩
    have hy0 := hM.trans hyM
    have hz0 : 0<z := (mul_pos hl hy0).trans_le hz1
    have hyZ : Z/l<y := (le_max_right _ _).trans_lt hy
    have hZz : Z≤z := by
      have hh := (div_lt_iff₀ hl).mp hyZ
      linarith
    have hh := hZ z hZz
    have hbn := floor_bracket C h0 hz0.le
    have hlow : (l/2)*y≤C.H (floorClock C z) := by linarith [hh.2]
    have hhi : C.H (floorClock C z)≤u*y := hbn.1.trans hz2
    have hc := hwin (floorClock C z) hlow hhi
    have hsplit : interp C a z-d =
        (interp C a z-ordinary C a (floorClock C z))+(ordinary C a (floorClock C z)-d) := by ring
    rw [hsplit]
    linarith [abs_add_le (interp C a z-ordinary C a (floorClock C z)) (ordinary C a (floorClock C z)-d),hh.1]

/-- Exactly the sequential, locally uniform plateau criterion of the note. -/
def UniformPlateau (C : Clock) (a : ℕ→ℝ) (d : ℝ) : Prop :=
  ∃ y : ℕ→ℝ, Tendsto y atTop atTop ∧ ∀ l : ℝ, 0<l → ∀ u : ℝ, l<u → ∀ e : ℝ, 0<e →
    ∀ᶠ j : ℕ in atTop, ∀ v∈Set.Icc l u, |interp C a (v*y j)-d|≤e

theorem uniform_plateau_iff (C : Clock) (a : ℕ→ℝ) (d : ℝ) :
    UniformPlateau C a d ↔ ContinuousPlateau C a d := by
  constructor
  · rintro ⟨y,hy,hwin⟩ l hl u hul e he M hM
    obtain ⟨j,hj,hjwin⟩ := ((hy.eventually (eventually_gt_atTop M)).and (hwin l hl u hul e he)).exists
    have hy0 := hM.trans hj
    refine ⟨y j,hj,fun z hz1 hz2 => ?_⟩
    have hv : z/y j∈Set.Icc l u := ⟨(le_div_iff₀ hy0).mpr hz1,(div_le_iff₀ hy0).mpr hz2⟩
    have hh := hjwin (z/y j) hv
    rwa [div_mul_cancel₀ _ hy0.ne'] at hh
  · intro hp
    have hh : ∀ j : ℕ, ∃ y>(j:ℝ)+1, ∀ z : ℝ,
        (1/((j:ℝ)+1))*y≤z → z≤((j:ℝ)+2)*y → |interp C a z-d|≤1/((j:ℝ)+1) := by
      intro j
      have h1 : 0<1/((j:ℝ)+1) := by positivity
      have h2 : 1/((j:ℝ)+1)≤1 := (div_le_iff₀ (by positivity)).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) j])
      exact hp _ h1 _ (by linarith [Nat.cast_nonneg (α:=ℝ) j]) _ h1 _ (by positivity)
    choose y hy hwin using hh
    refine ⟨y,tendsto_atTop_mono (fun j => (hy j).le) natPlus_top,?_⟩
    intro l hl u hul e he
    have h1 : ∀ᶠ j : ℕ in atTop, 1/((j:ℝ)+1)<l := one_div_nat_tendsto.eventually (Iio_mem_nhds hl)
    have h2 : ∀ᶠ j : ℕ in atTop, u<((j:ℝ)+1) := natPlus_top.eventually (eventually_gt_atTop u)
    have h3 : ∀ᶠ j : ℕ in atTop, 1/((j:ℝ)+1)<e := one_div_nat_tendsto.eventually (Iio_mem_nhds he)
    filter_upwards [h1,h2,h3] with j hj1 hj2 hj3
    intro v hv
    have hy0 : 0≤y j := (show 0<((j:ℝ)+1) by positivity).le.trans (hy j).le
    exact (hwin j (v*y j) (mul_le_mul_of_nonneg_right (hj1.le.trans hv.1) hy0)
      (mul_le_mul_of_nonneg_right (hv.2.trans (by linarith)) hy0)).trans hj3.le

theorem upper_uniform_iff (C : Clock) (h0 : C.H 0=0) (hf : FineClock C) (a : ℕ→ℝ) (ha : UnitSeq a) :
    limsup (Delta C a) posZero=limsup (interp C a) atTop ↔
      UniformPlateau C a (limsup (interp C a) atTop) := by
  rw [(interp_endpoints C h0 hf a ha).2,uniform_plateau_iff,continuous_plateau_iff C h0 hf a ha]
  exact upper_plateau_iff C h0 hf a ha

theorem lower_uniform_iff (C : Clock) (h0 : C.H 0=0) (hf : FineClock C) (a : ℕ→ℝ) (ha : UnitSeq a) :
    liminf (Delta C a) posZero=liminf (interp C a) atTop ↔
      UniformPlateau C a (liminf (interp C a) atTop) := by
  rw [(interp_endpoints C h0 hf a ha).1,uniform_plateau_iff,continuous_plateau_iff C h0 hf a ha]
  exact lower_plateau_iff C h0 hf a ha

end
end Density
