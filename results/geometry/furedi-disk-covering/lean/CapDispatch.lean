import StageSound
import RemoveZeros
import Mathlib.Data.List.Perm.Basic

namespace OSP.Furedi

def dcPair (l m : ℤ) := cdiv (ucos l*ucos m-l*m) N

def caps5 (l m n p a b c d : ℤ) : Bool :=
  let v := dcPair l m
  let w := dcPair n p
  capStage N N a b l 0 true ||
  capStage (ucos l) N b c m (a^2) true ||
  capStage v N c d n (a^2+b^2) true ||
  capStage v (ucos n) d d p (a^2+b^2+c^2) true ||
  capStage v w d d 0 (a^2+b^2+c^2+d^2) false

def Bounded (x : ℤ) (rs : List ℝ) : Prop :=
  ∀ s ∈ rs, 0≤s ∧ (N:ℝ)*s≤(x:ℝ)

theorem weighted_sq_grid {r : ℝ} {a : ℤ} (h0 : 0≤r) (ha : (N:ℝ)*r≤(a:ℝ)) :
    (N:ℝ)^2*r^2 ≤ (a:ℝ)^2 := by
  have t := mul_self_le_mul_self (mul_nonneg gridNpos.le h0) ha
  nlinarith only [t]

theorem Coverable.permute {rs ts : List ℝ} {S : XY → Prop}
    (h : Coverable rs S) (p : rs.Perm ts) : Coverable ts S := by
  obtain ⟨ds,heq,hC⟩ := h
  have hp : ts.Perm (ds.map Disk.radius) := heq ▸ p.symm
  have hh : Relation.Comp (fun a b => a = b.map Disk.radius) List.Perm ts ds := by
    rw [List.eq_map_comp_perm]
    exact hp
  obtain ⟨es,he,hep⟩ := hh
  exact ⟨es, he.symm, fun x hx => by
    obtain ⟨d,hd,hq⟩ := hC x hx
    exact ⟨d,hep.symm.subset hd,hq⟩⟩

theorem cover_pad_zeros {rs : List ℝ} (h : Coverable ((0:ℝ)::rs) unitDisk) :
    Coverable rs unitDisk := by
  have h' := cover_filter_nonzero h
  have h0 : Coverable (rs.filter (·≠0)) unitDisk := by simpa using h'
  have perm : (rs.filter (·≠0) ++ rs.filter (·=0)).Perm rs := by
    simpa [List.filter] using
      (List.filter_append_perm (p := fun r : ℝ => decide (r≠0)) (l := rs))
  exact Coverable.permute (h0.add_unused _) perm

set_option maxHeartbeats 1000000 in
theorem caps5_sound (rects : RectangleSources) (two : TwoCapSource)
    (l m n p a b c d : ℤ) (r s t u : ℝ) (rs : List ℝ)
    (L0 : 0≤l) (L1 : 0≤m) (L2 : 0≤n) (L3 : 0≤p)
    (H0 : (l:ℝ)≤(N:ℝ)*r) (H1 : (m:ℝ)≤(N:ℝ)*s)
    (H2 : (n:ℝ)≤(N:ℝ)*t) (H3 : (p:ℝ)≤(N:ℝ)*u)
    (R : r≤1) (S : s≤1) (T : t≤1) (U : u≤1)
    (B0 : Bounded a (r::s::t::u::rs)) (B1 : Bounded b (s::t::u::rs))
    (B2 : Bounded c (t::u::rs)) (B3 : Bounded d (u::rs))
    (total : certifiedMass≤weights (r::s::t::u::rs))
    (hit : caps5 l m n p a b c d = true) :
    Coverable (r::s::t::u::rs) unitDisk := by
  have rr := B0 r (by simp)
  have ss := B1 s (by simp)
  have tt := B2 t (by simp)
  have uu := B3 u (by simp)
  have B4 : Bounded d rs := fun x hx => B3 x (List.mem_cons_of_mem _ hx)
  have a0 : 0≤a := by exact_mod_cast (mul_nonneg gridNpos.le rr.1).trans rr.2
  have b0 : 0≤b := by exact_mod_cast (mul_nonneg gridNpos.le ss.1).trans ss.2
  have c0 : 0≤c := by exact_mod_cast (mul_nonneg gridNpos.le tt.1).trans tt.2
  have d0 : 0≤d := by exact_mod_cast (mul_nonneg gridNpos.le uu.1).trans uu.2
  have lN : l≤N := by
    have e : (l:ℝ)≤(N:ℝ) := H0.trans (by simpa using mul_le_mul_of_nonneg_left R gridNpos.le)
    exact_mod_cast e
  have mN : m≤N := by
    have e : (m:ℝ)≤(N:ℝ) := H1.trans (by simpa using mul_le_mul_of_nonneg_left S gridNpos.le)
    exact_mod_cast e
  have nN : n≤N := by
    have e : (n:ℝ)≤(N:ℝ) := H2.trans (by simpa using mul_le_mul_of_nonneg_left T gridNpos.le)
    exact_mod_cast e
  have pN : p≤N := by
    have e : (p:ℝ)≤(N:ℝ) := H3.trans (by simpa using mul_le_mul_of_nonneg_left U gridNpos.le)
    exact_mod_cast e
  have h00 := cap_at_one
  have h01 := cap_reflect h00
  have h10 := single_grid_cap L0 rr.1 R H0
  have h20 := double_grid_cap two L0 L1 rr.1 R ss.1 S H0 H1
  have h31 := cap_reflect (single_grid_cap L2 tt.1 T H2)
  have h41 := cap_reflect (double_grid_cap two L2 L3 tt.1 T uu.1 U H2 H3)
  have p0 := weighted_sq_grid rr.1 rr.2
  have p1 := weighted_sq_grid ss.1 ss.2
  have p2 := weighted_sq_grid tt.1 tt.2
  have p3 := weighted_sq_grid uu.1 uu.2
  simp only [caps5, Bool.or_eq_true] at hit
  rcases hit with (((h|h)|h)|h)|h
  · have h' := capStage_next_sound rects N N a b l 0 le_rfl le_rfl L0 a0 b0
      h00 h01 rr.1 H0 rr.2 B0 B1 (by simp [weights]) (by simpa [weights] using total) h
    exact cover_pad_zeros (cover_pad_zeros h')
  · have h' := capStage_next_sound rects (ucos l) N b c m (a^2)
      (ucos_int_range L0 lN).2 le_rfl L1 b0 c0 h10 h01 ss.1 H1 ss.2 B1 B2
      (by push_cast; simpa [weights] using p0) (by simpa [weights] using total) h
    have e : ([r]++[0]++s::t::u::rs : List ℝ).Perm (0::r::s::t::u::rs) :=
      List.Perm.swap _ _ _
    exact cover_pad_zeros (Coverable.permute h' (by simpa using e))
  · have h' := capStage_next_sound rects (dcPair l m) N c d n (a^2+b^2)
      (pair_int_upper L0 lN L1 mN) le_rfl L2 c0 d0 h20 h01 tt.1 H2 tt.2 B2 B3
      (by push_cast; simp [weights]; nlinarith only [p0,p1]) (by simpa [weights] using total) h
    have e : ([r,s]++[0]++t::u::rs : List ℝ).Perm (0::r::s::t::u::rs) :=
      (List.Perm.cons _ (List.Perm.swap _ _ _)).trans (List.Perm.swap _ _ _)
    exact cover_pad_zeros (Coverable.permute h' (by simpa using e))
  · exact capStage_next_sound rects (dcPair l m) (ucos n) d d p (a^2+b^2+c^2)
      (pair_int_upper L0 lN L1 mN) (ucos_int_range L2 nN).2 L3 d0 d0 h20 h31 uu.1 H3 uu.2 B3 B4
      (by push_cast; simp [weights]; nlinarith only [p0,p1,p2]) (by simpa [weights] using total) h
  · exact capStage_final_sound rects (dcPair l m) (dcPair n p) d d 0 (a^2+b^2+c^2+d^2)
      (pair_int_upper L0 lN L1 mN) (pair_int_upper L2 nN L3 pN) d0 h20 h41 B4
      (by push_cast; simp [weights]; nlinarith only [p0,p1,p2,p3]) (by simpa [weights] using total) h

#print axioms caps5_sound
end OSP.Furedi
