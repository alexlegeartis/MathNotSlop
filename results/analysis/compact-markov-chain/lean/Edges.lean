import Forest
import Dot
namespace CompactChain
open scoped BigOperators
noncomputable section

lemma vert_same {g h:Bit} {l:ℕ} {u v:Layer l} : vert g l u=vert h l v ↔ g=h ∧ u=v := by simp [vert]
lemma vert_neDepth {g h:Bit} {l k:ℕ} {u:Layer l} {v:Layer k} (hn:l≠k) : vert g l u≠vert h k v := fun h=>hn (congrArg (fun z:Vertex=>z.2.1) h)
lemma vert_neGroup {g h:Bit} {l k:ℕ} {u:Layer l} {v:Layer k} (hn:g≠h) : vert g l u≠vert h k v := fun h=>hn (congrArg Prod.fst h)
lemma child_eq {l:ℕ} {u v:Layer l} {a b:Block} : child u a=child v b ↔ u=v ∧ a=b := by
  constructor
  · intro h
    have H := Fin.snoc_injective2 h
    exact ⟨H.1,H.2⟩
  · rintro ⟨rfl,rfl⟩;rfl
lemma other_eq {i j:Color} : other i=other j ↔ group i=group j := by simp [other]
lemma group_ne_other (i:Color) : group i≠other i := by
  have H : ∀ a:Bit,a≠a+1 := by decide +kernel
  exact H (group i)

lemma dot_root_root (i j:Color) : dot (rootVec i) (rootVec j)=
  if group i=group j ∧ root i=root j then sign (pol i)*sign (pol j) else 0 := by
  simp [rootVec,dot_single_single,vert_same]
lemma dot_root_same (i:Color) : dot (rootVec i) (rootVec i)=1 := by rw [dot_root_root,if_pos ⟨rfl,rfl⟩,sign_sq]
lemma dot_root_i (i j:Color) (l:ℕ) (u:Layer l) (h:group i≠other j) :
  dot (rootVec i) (U j l u)=0 ∧ dot (rootVec i) (V j l u)=0 := by
  have p := vert_neGroup (l:=0) (k:=l) (u:=root i) (v:=u) h
  have c := vert_neGroup (l:=0) (k:=l+1) (u:=root i) (v:=child u (branch j)) h
  simp [U,V,dot_add_right,dot_sub_right,rootVec,parentVec,childVec,dot_single_single,p,c]
lemma dot_root_layer0 (i j:Color) (u:Layer 0) :
  dot (rootVec i) (U j 0 u)=(if group i=other j ∧ root i=u then sign (pol i) else 0) ∧
  dot (rootVec i) (V j 0 u)=(if group i=other j ∧ root i=u then sign (pol i) else 0) := by
  have c : vert (group i) 0 (root i)≠vert (other j) 1 (child u (branch j)) := vert_neDepth (by decide)
  simp [U,V,dot_add_right,dot_sub_right,rootVec,parentVec,childVec,dot_single_single,c,vert_same]
lemma dot_root_higher (i j:Color) (l:ℕ) (u:Layer (l+1)) :
  dot (rootVec i) (U j (l+1) u)=0 ∧ dot (rootVec i) (V j (l+1) u)=0 := by
  have p : vert (group i) 0 (root i)≠vert (other j) (l+1) u := vert_neDepth (by omega)
  have c : vert (group i) 0 (root i)≠vert (other j) (l+1+1) (child u (branch j)) := vert_neDepth (by omega)
  simp [U,V,dot_add_right,dot_sub_right,rootVec,parentVec,childVec,dot_single_single,p,c]

lemma dotUV_group (i j:Color) (l k:ℕ) (u:Layer l) (v:Layer k) (h:group i≠group j) : dot (U i l u) (V j k v)=0 := by
  have hn : other i≠other j := fun he=>h (other_eq.mp he)
  simp [U,V,dot_add_left,dot_sub_right,parentVec,childVec,dot_single_single,vert_neGroup hn]
lemma dotUV_same (i j:Color) (l:ℕ) (u v:Layer l) (h:group i=group j) :
    dot (U i l u) (V j l v)=
      (if u=v then 1 else 0)-(if u=v ∧ branch i=branch j then sign (pol i)*sign (pol j) else 0) := by
  have hn : other i=other j := other_eq.mpr h
  have pc := vert_neDepth (g:=other i) (h:=other j) (u:=u) (v:=child v (branch j)) (show l≠l+1 by omega)
  have cp := vert_neDepth (g:=other i) (h:=other j) (u:=child u (branch i)) (v:=v) (show l+1≠l by omega)
  rw [hn] at pc cp
  simp [U,V,dot_add_left,dot_sub_right,parentVec,childVec,dot_single_single,pc,cp,vert_same,hn,child_eq]
lemma dotUV_up (i j:Color) (l:ℕ) (u:Layer l) (v:Layer (l+1)) (h:group i=group j) :
    dot (U i l u) (V j (l+1) v)=(if child u (branch i)=v then sign (pol i) else 0) := by
  have hn : other i=other j := other_eq.mpr h
  have pp := vert_neDepth (g:=other i) (h:=other j) (u:=u) (v:=v) (show l≠l+1 by omega)
  have pc := vert_neDepth (g:=other i) (h:=other j) (u:=u) (v:=child v (branch j)) (show l≠l+1+1 by omega)
  have cc := vert_neDepth (g:=other i) (h:=other j) (u:=child u (branch i)) (v:=child v (branch j)) (show l+1≠l+1+1 by omega)
  rw [hn] at pp pc cc
  simp [U,V,dot_add_left,dot_sub_right,parentVec,childVec,dot_single_single,pp,pc,cc,vert_same,hn]
lemma dotUV_down (i j:Color) (l:ℕ) (u:Layer (l+1)) (v:Layer l) (h:group i=group j) :
    dot (U i (l+1) u) (V j l v)=-(if u=child v (branch j) then sign (pol j) else 0) := by
  have hn : other i=other j := other_eq.mpr h
  have pp := vert_neDepth (g:=other i) (h:=other j) (u:=u) (v:=v) (show l+1≠l by omega)
  have cp := vert_neDepth (g:=other i) (h:=other j) (u:=child u (branch i)) (v:=v) (show l+1+1≠l by omega)
  have cc := vert_neDepth (g:=other i) (h:=other j) (u:=child u (branch i)) (v:=child v (branch j)) (show l+1+1≠l+1 by omega)
  rw [hn] at pp cp cc
  simp [U,V,dot_add_left,dot_sub_right,parentVec,childVec,dot_single_single,pp,cp,cc,vert_same,hn]
lemma dotUV_far (i j:Color) (l k:ℕ) (u:Layer l) (v:Layer k) (h₁:l≠k) (h₂:l+1≠k) (h₃:l≠k+1) : dot (U i l u) (V j k v)=0 := by
  have h₄ : l+1≠k+1 := by omega
  simp [U,V,dot_add_left,dot_sub_right,parentVec,childVec,dot_single_single,vert_neDepth h₁,vert_neDepth h₂,vert_neDepth h₃,vert_neDepth h₄]

lemma dot_noise_eval (i j:Color) (l k:ℕ) (x:Point l) (y:Point k) (hi:active i l) (hj:active j k) :
    dot (noise U i (some ⟨l,x⟩)) (noise V j (some ⟨k,y⟩)) =
      ∑ u:Layer l, ∑ v:Layer k, (amp l*wordSign i u*char u x)*(amp k*wordSign j v*char v y)* dot (U i l u) (V j k v) := by
  simp only [noise,if_pos hi,if_pos hj,dot_sum_left,dot_sum_right,dot_smul_left,dot_smul_right,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro u _;apply Finset.sum_congr rfl;intro v _;ring

lemma dot_noise_group (i j:Color) (l k:ℕ) (x:Point l) (y:Point k) (h:group i≠group j) :
    dot (noise U i (some ⟨l,x⟩)) (noise V j (some ⟨k,y⟩))=0 := by
  by_cases hi:active i l <;> by_cases hj:active j k
  · rw [dot_noise_eval _ _ _ _ _ _ hi hj];simp [dotUV_group _ _ _ _ _ _ h]
  all_goals simp [noise,hi,hj]
lemma dot_noise_same (i j:Color) (l:ℕ) (x y:Point l) (h:group i=group j) (hi:active i l) (hj:active j l) :
    dot (noise U i (some ⟨l,x⟩)) (noise V j (some ⟨l,y⟩))=
      (amp l)^2*(1-(if branch i=branch j then sign (pol i)*sign (pol j) else 0))*
       ∑ u:Layer l,wordSign i u*wordSign j u*char u x*char u y := by
  classical
  rw [dot_noise_eval _ _ _ _ _ _ hi hj]
  calc
    _ = ∑ u:Layer l, (amp l)^2*(1-(if branch i=branch j then sign (pol i)*sign (pol j) else 0))*(wordSign i u*wordSign j u*char u x*char u y) := by
      apply Finset.sum_congr rfl;intro u _
      rw [Finset.sum_eq_single u]
      · rw [dotUV_same _ _ _ _ _ h];simp;ring
      · intro v _ hv;rw [dotUV_same _ _ _ _ _ h];simp [Ne.symm hv]
      · simp
    _ = _ := by rw [Finset.mul_sum]
lemma dot_noise_up (i j:Color) (l:ℕ) (x:Point l) (y:Point (l+1)) (h:group i=group j) (hi:active i l) (hj:active j (l+1)) :
    dot (noise U i (some ⟨l,x⟩)) (noise V j (some ⟨l+1,y⟩))=
      amp l*amp (l+1)*sign (pol i)*
       ∑ u:Layer l,wordSign i u*wordSign j (child u (branch i))*char u x*char (child u (branch i)) y := by
  classical
  rw [dot_noise_eval _ _ _ _ _ _ hi hj]
  calc
    _ = ∑ u:Layer l, amp l*amp (l+1)*sign (pol i)*(wordSign i u*wordSign j (child u (branch i))*char u x*char (child u (branch i)) y) := by
      apply Finset.sum_congr rfl;intro u _
      rw [Finset.sum_eq_single (child u (branch i))]
      · rw [dotUV_up _ _ _ _ _ h];simp;ring
      · intro v _ hv;rw [dotUV_up _ _ _ _ _ h];simp [Ne.symm hv]
      · simp
    _ = _ := by rw [Finset.mul_sum]
lemma dot_noise_down (i j:Color) (l:ℕ) (x:Point (l+1)) (y:Point l) (h:group i=group j) (hi:active i (l+1)) (hj:active j l) :
    dot (noise U i (some ⟨l+1,x⟩)) (noise V j (some ⟨l,y⟩))=
      -(amp (l+1)*amp l*sign (pol j))*
       ∑ v:Layer l,wordSign i (child v (branch j))*wordSign j v*char (child v (branch j)) x*char v y := by
  classical
  rw [dot_noise_eval _ _ _ _ _ _ hi hj,Finset.sum_comm]
  calc
    _ = ∑ v:Layer l, -(amp (l+1)*amp l*sign (pol j))*(wordSign i (child v (branch j))*wordSign j v*char (child v (branch j)) x*char v y) := by
      apply Finset.sum_congr rfl;intro v _
      rw [Finset.sum_eq_single (child v (branch j))]
      · rw [dotUV_down _ _ _ _ _ h];simp;ring
      · intro u _ hu;rw [dotUV_down _ _ _ _ _ h];simp [hu]
      · simp
    _ = _ := by rw [Finset.mul_sum]
lemma dot_noise_far (i j:Color) (l k:ℕ) (x:Point l) (y:Point k) (h₁:l≠k) (h₂:l+1≠k) (h₃:l≠k+1) : dot (noise U i (some ⟨l,x⟩)) (noise V j (some ⟨k,y⟩))=0 := by
  by_cases hi:active i l <;> by_cases hj:active j k
  · rw [dot_noise_eval _ _ _ _ _ _ hi hj];simp [dotUV_far _ _ _ _ _ _ h₁ h₂ h₃]
  all_goals simp [noise,hi,hj]
end
end CompactChain
