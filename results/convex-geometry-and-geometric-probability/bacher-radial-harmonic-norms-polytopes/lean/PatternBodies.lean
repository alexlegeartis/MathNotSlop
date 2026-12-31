import BodyWitness
import RadialSuperposition
open scoped BigOperators Real InnerProductSpace
open Set Function Bornology
namespace Bacher
noncomputable section

theorem N_gt_two (k : ℕ) : 2<N (k+1) := by simp [N,N0,maxEnc]
theorem N_even (k : ℕ) : Even (N k) := ⟨N0 k,by simp [N,two_mul]⟩
theorem N_half (k : ℕ) : N k/2=N0 k := by unfold N; omega

def patternIndex {k : ℕ} (b : Mask k) (p : FullWord k) : Fin (N k) := ⟨fcode b p,fcode_lt b p⟩
def selected {k : ℕ} (b : Mask k) : Set (Fin (N k)) := range (patternIndex b)
theorem patternIndex_injective {k : ℕ} (b : Mask k) : Injective (patternIndex b) :=
  fun x y h=>fcode_injective b (congrArg Fin.val h)
theorem selected_F {k : ℕ} (b : Mask k) (i : Fin (N k)) : i∈selected b↔(i.val:ℤ)∈F b := by
  constructor
  · rintro ⟨p,hp⟩; exact ⟨p,congrArg (fun x : Fin (N k)=>(x.val:ℤ)) hp⟩
  · rintro ⟨p,hp⟩; exact ⟨p,Fin.ext (by exact_mod_cast hp)⟩

def patternThreshold (k : ℕ) : Threshold (N (k+1)) := threshold (N_gt_two k) (N_even (k+1))
def patternNormals (m k : ℕ) (b : Mask (k+1)) : Set (Space m) := allNormals (patternThreshold k) (selected b)
def patternBody (m k : ℕ) (b : Mask (k+1)) : Set (Space m) := halfBody (patternNormals m k b)

theorem pattern_polytope (m k : ℕ) (b : Mask (k+1)) : Polytope (patternBody m k b) :=
  actual_polytope (N_gt_two k) (N_even (k+1)) (patternThreshold k) (selected b)
theorem pattern_irredundant (m k : ℕ) (b : Mask (k+1)) : Irredundant (patternNormals m k b) :=
  bodyNormals_irredundant (N_gt_two k) (patternThreshold k) (selected b)

theorem middle_half {n : ℕ} (hn : 0<n) (he : Even n) (i : ℤ) : middle n (i+(n/2:ℕ))= -middle n i := by
  rw [add_comm,← normal_mul_middle]
  have H := normal_half n hn he 0
  rw [zero_add,normal_zero] at H
  rw [H,neg_one_mul]

/-- Central symmetry of the actual finite normal system. -/
theorem pattern_normals_neg (m k : ℕ) (b : Mask (k+1)) {a : Space m} (ha : a∈patternNormals m k b) : -a∈patternNormals m k b := by
  let n := N (k+1)
  have hn : 0<n := by dsimp [n]; have H:=N_gt_two k; omega
  change a∈allNormals (patternThreshold k) (selected b) at ha
  change -a∈allNormals (patternThreshold k) (selected b)
  rcases ha with (⟨i,rfl⟩|⟨i,rfl⟩|⟨i,rfl⟩)|⟨i,hi,rfl⟩
  · obtain ⟨j,hj⟩ := normal_index_reduce hn ((i.val:ℤ)+(n/2:ℕ))
    rw [normal_half n hn (N_even _) _] at hj
    exact Or.inl (Or.inl ⟨j,by change plane (normal n (j.val:ℤ))= -plane (normal n (i.val:ℤ)); rw [← hj,plane_neg]⟩)
  · exact Or.inl (Or.inr (Or.inr ⟨i,by change -(2:ℝ)•axes i= -((2:ℝ)•axes i); rw [neg_smul]⟩))
  · exact Or.inl (Or.inr (Or.inl ⟨i,by change (2:ℝ)•axes i= -(-(2:ℝ)•axes i); rw [neg_smul,neg_neg]⟩))
  · let r := ((i.val:ℤ)+(N0 (k+1):ℤ))%(n:ℤ)
    have hp : (0:ℤ)<n := by exact_mod_cast hn
    have hr0 : 0≤r := Int.emod_nonneg _ hp.ne'
    have hrn : r<n := Int.emod_lt_of_pos _ hp
    let j : Fin n := ⟨r.toNat,(Int.toNat_lt hr0).mpr hrn⟩
    have hj : (j.val:ℤ)=r := Int.toNat_of_nonneg hr0
    have hF : r∈F b := F_antipodal b ((selected_F b i).mp hi)
    have hjs : j∈selected b := (selected_F b j).mpr (by rw [hj]; exact hF)
    have hm : middle n (j.val:ℤ)= -middle n (i.val:ℤ) := by
      rw [hj]; change middle n (((i.val:ℤ)+(N0 (k+1):ℤ))%(n:ℤ))=_
      rw [middle_mod hn,← N_half (k+1)]
      exact middle_half hn (N_even _) _
    apply Or.inr
    refine ⟨j,hjs,?_⟩
    rw [cutNormal,cutNormal,hm,plane_neg,smul_neg]

theorem pattern_symmetric (m k : ℕ) (b : Mask (k+1)) {x : Space m} (hx : x∈patternBody m k b) : -x∈patternBody m k b := by
  intro a ha
  rw [inner_neg_right,← inner_neg_left]
  exact hx (-a) (pattern_normals_neg m k b ha)

theorem pattern_zero (m k : ℕ) (b : Mask (k+1)) : 0∈patternBody m k b := by
  intro a ha; simp

/-- A Euclidean rigid motion between bounded centrally symmetric bodies
containing the origin has zero translation. We prove it by iterating the
composition of two central symmetries, not by an implicit barycenter assumption. -/
theorem rigid_shift_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {A B : Set H} (hB : IsBounded B) (h0 : 0∈B) (hAs : ∀x∈A,-x∈A) (hBs : ∀x∈B,-x∈B)
    (L : H≃ₗᵢ[ℝ]H) (a : H) (h : (fun x=>L x+a) '' A=B) : a=0 := by
  have tstep (y : H) (hy : y∈B) : y+(2:ℝ)•a∈B := by
    have hy' := hBs y hy
    rw [← h] at hy'
    obtain ⟨x,hx,hxe⟩ := hy'
    change L x+a= -y at hxe
    have H : L (-x)+a∈B := by rw [← h]; exact ⟨-x,hAs x hx,rfl⟩
    rw [map_neg] at H
    have hL : -L x=y+a := by
      calc
        _= -(L x+a)+a := by abel
        _=_ := by rw [hxe,neg_neg]
    have he : -L x+a=y+(2:ℝ)•a := by rw [hL,two_smul]; abel
    exact he ▸ H
  have hall (n : ℕ) : ((2*(n:ℝ)):ℝ)•a∈B := by
    induction n with
    | zero=>simpa using h0
    | succ n ih=>
      have H:=tstep _ ih
      simpa only [Nat.cast_succ,mul_add,mul_one,add_smul] using H
  by_contra hn
  have ha := norm_pos_iff.mpr hn
  obtain ⟨R,hR⟩ := hB.subset_closedBall (0:H)
  obtain ⟨n,hn⟩ := exists_nat_gt (|R|/(2*‖a‖))
  have H := hR (hall n)
  change dist (((2*(n:ℝ)):ℝ)•a) 0≤R at H
  rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)] at H
  have H' := (div_lt_iff₀ (by positivity : 0<2*‖a‖)).mp hn
  nlinarith [le_abs_self R]
end
end Bacher
