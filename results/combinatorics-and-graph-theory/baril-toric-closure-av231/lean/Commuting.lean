import Closure
open Set
namespace Toric
noncomputable section

theorem inactive_eq {α : Type*} (o : SO α) (b : α → Bool) (h : Allowed false b) :
    o.cut b=o := by
  rw [show b=(fun _ => false) by funext a; exact h rfl a,cut_false]

theorem cyclic_lift_torus (C : Set Perm) : Cyclic (Lift C)=Torus C := by
  ext Q
  constructor
  · intro h
    obtain ⟨U,hU,bx,byy,hx,hy,hcx,hcy,hQ⟩ := h
    obtain ⟨P,hP,cx,cy,hpx,hpy,hcx',hcy',hPU⟩ := hU
    have hu : U=⟨P.x,P.y.cut cy⟩ := by
      change U=P.cut cx cy at hPU
      rw [hPU]
      exact Two.ext_rel (by simp [Two.cut,inactive_eq _ _ hcx']) (by simp [Two.cut])
    refine ⟨P,?_,bx,cy,?_,hpy,by simp [Allowed],by simp [Allowed],?_⟩
    · exact hP
    · rw [hu] at hx; exact hx
    · rw [hQ,hu]
      exact Two.ext_rel (by simp [Two.cut])
        (by simp [Two.cut,inactive_eq _ _ hcy])
  · rintro ⟨P,hP,bx,byy,hx,hy,_,_,hQ⟩
    let U : Two (Fin Q.1) := ⟨P.x,P.y.cut byy⟩
    have hU : (⟨Q.1,U⟩ : Perm)∈Lift C := by
      refine ⟨P,hP,fun _ => false,byy,initial_false _,hy,by simp [Allowed],by simp [Allowed],?_⟩
      exact Two.ext_rel (by simp [U,Two.cut,cut_false]) (by simp [U,Two.cut])
    refine ⟨U,hU,bx,fun _ => false,hx,initial_false _,by simp [Allowed],by simp [Allowed],?_⟩
    rw [hQ]
    exact Two.ext_rel (by simp [U,Two.cut]) (by simp [U,Two.cut,cut_false])

theorem lift_cyclic_torus (C : Set Perm) : Lift (Cyclic C)=Torus C := by
  ext Q
  constructor
  · intro h
    obtain ⟨U,hU,bx,byy,hx,hy,hcx,hcy,hQ⟩ := h
    obtain ⟨P,hP,cx,cy,hpx,hpy,hcx',hcy',hPU⟩ := hU
    have hu : U=⟨P.x.cut cx,P.y⟩ := by
      change U=P.cut cx cy at hPU
      rw [hPU]
      exact Two.ext_rel (by simp [Two.cut]) (by simp [Two.cut,inactive_eq _ _ hcy'])
    refine ⟨P,hP,cx,byy,hpx,?_,by simp [Allowed],by simp [Allowed],?_⟩
    · rw [hu] at hy; exact hy
    · rw [hQ,hu]
      exact Two.ext_rel (by simp [Two.cut,inactive_eq _ _ hcx]) (by simp [Two.cut])
  · rintro ⟨P,hP,bx,byy,hx,hy,_,_,hQ⟩
    let U : Two (Fin Q.1) := ⟨P.x.cut bx,P.y⟩
    have hU : (⟨Q.1,U⟩ : Perm)∈Cyclic C := by
      refine ⟨P,hP,bx,fun _ => false,hx,initial_false _,by simp [Allowed],by simp [Allowed],?_⟩
      exact Two.ext_rel (by simp [U,Two.cut]) (by simp [U,Two.cut,cut_false])
    refine ⟨U,hU,fun _ => false,byy,initial_false _,hy,by simp [Allowed],by simp [Allowed],?_⟩
    rw [hQ]
    exact Two.ext_rel (by simp [U,Two.cut,cut_false]) (by simp [U,Two.cut])

end
end Toric
