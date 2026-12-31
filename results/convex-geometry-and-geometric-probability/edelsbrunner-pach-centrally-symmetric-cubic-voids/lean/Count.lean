import Nerve
namespace Void
variable {N t h : ℕ} {F : Fin N → Set P}
lemma count (H : Rainbow F t) (ht : 3*t ≤ N)
    (code : Co N → Fin h → Bit)
    (sound : ∀ c d, closed2 F c → closed2 F d → (code c = code d ↔ sameClass F c d)) :
    t^3 ≤ h+N^2 := by
  classical
  let L : Co t → Fin h → Bit := fun f => code (paint f)
  let R := Function.invFun L
  have e : ∀ f : Co t, sameClass F (paint f) (paint (R (L f))) := by
    intro f
    apply (sound _ _ (cocycle H _) (cocycle H _)).mp
    exact (Function.invFun_eq (f:=L) (b:=L f) ⟨f,rfl⟩).symm
  unfold sameClass at e
  choose b hb using e
  have inj : Function.Injective (fun f => (L f,b f)) := by
    intro f g Hfg
    obtain ⟨u,v⟩ := Prod.mk.inj Hfg
    apply recover H ht
    intro i j k ij jk hit
    have eq := hb f i j k ij jk hit
    rw [u,v] at eq
    exact sub_left_inj.mp (eq.trans (hb g i j k ij jk hit).symm)
  have hc := Fintype.card_le_of_injective _ inj
  simp only [Co,Trip,Pair,Bit,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,ZMod.card] at hc
  rw [← pow_add] at hc
  have h' := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hc
  simpa only [pow_succ,pow_zero,one_mul,mul_assoc] using h'
lemma cubic (hn : 128 ≤ N) (hc : (N/3)^3 ≤ h+N^2) : N^3 ≤ 128*h := by
  have h1 := Nat.pow_le_pow_left (show N ≤ 4*(N/3) by omega) 3
  have h2 := Nat.mul_le_mul_right (N^2) hn
  linarith
lemma translateC (x : P) : IsCompact (Cells K x) := by
  rw [show Cells K x = (fun y => y+x) '' K by
    ext p
    simp only [Cells,Set.mem_ofPred_eq,Set.mem_image]
    exact ⟨fun h => ⟨p-x,h,sub_add_cancel _ _⟩,by rintro ⟨y,hy,rfl⟩; simpa using hy⟩]
  exact kc.image (by fun_prop)
lemma translateV (x : P) : Convex ℝ (Cells K x) := by
  intro p hp q hq a b ha hb hab
  change a • p + b • q - x ∈ K
  rw [show a • p + b • q - x = a • (p-x) + b • (q-x) by
        rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,hab,one_smul]]
  exact kv hp hq ha hb hab
lemma translateN (x : P) : (Cells K x).Nonempty := by
  obtain ⟨y,hy⟩ := ki
  exact ⟨y+x,show y+x-x ∈ K by simpa using (interior_subset hy : y ∈ K)⟩
lemma upper (code : Co N → Fin h → Bit)
    (onto : ∀ y, ∃ c, closed2 F c ∧ code c = y) : h ≤ N^3 := by
  have sur : Function.Surjective code := fun y => by
    obtain ⟨c,_,hy⟩ := onto y
    exact ⟨c,hy⟩
  have hc := Fintype.card_le_of_surjective code sur
  simp only [Co,Trip,Bit,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,ZMod.card] at hc
  have h' := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hc
  simpa only [pow_succ,pow_zero,one_mul,mul_assoc] using h'
