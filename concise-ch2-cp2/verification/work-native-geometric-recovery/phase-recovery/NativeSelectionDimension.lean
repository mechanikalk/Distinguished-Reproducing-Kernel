import NativeSelectionReturn

/-! Three input directions always admit a nonzero linear combination annihilated
by two functionals. Balance makes that combination invisible to the generator.
Exact kernel return forbids it. The anchor and balance also exclude 0 and 1. -/
noncomputable section
set_option genInjectivity false
set_option maxHeartbeats 2000000
namespace Concise.NativeSelection
open NativeCompletedScalarAlgebra

theorem null_triple (a b c d e f : Scalar) :
    ∃ x y z : Scalar, (x=0 → y=0 → z=0 → False) ∧
      x*a+y*b+z*c=0 ∧ x*d+y*e+z*f=0 := by
  classical
  by_cases h : b*f-c*e=0 ∧ c*d-a*f=0 ∧ a*e-b*d=0
  · obtain ⟨_,_,hab⟩ := h
    by_cases h1 : a=0 ∧ b=0
    · by_cases h2 : d=0 ∧ e=0
      · exact ⟨1,0,0,fun h _ _ => zero_ne_one h.symm,by grind,by grind⟩
      · exact ⟨e,-d,0,by grind,by grind,by grind⟩
    · exact ⟨b,-a,0,by grind,by grind,by grind⟩
  · exact ⟨b*f-c*e,c*d-a*f,a*e-b*d,fun hx hy hz => h ⟨hx,hy,hz⟩,by grind,by grind⟩

def triple (n : Nat) (x y z : Scalar) : Vec (n+3) :=
  Fin.cases x (Fin.cases y (Fin.cases z (zeroVec n)))

theorem triple_overlap (n : Nat) (x y z : Scalar) (w : Vec (n+3)) :
    overlap (triple n x y z) w =
      x*star (w 0)+y*star (w (Fin.succ 0))+z*star (w (Fin.succ (Fin.succ 0))) := by
  change x*star (w 0)+(y*star (w (Fin.succ 0))+(z*star (w (Fin.succ (Fin.succ 0)))+
    overlap (zeroVec n) (fun i => w i.succ.succ.succ)))=_
  rw [overlap_zero]
  grind

theorem null_above_two (n : Nat) (u v : Vec (n+3)) (ht : generatorTrace u v=0) :
    ∃ w, w ≠ zeroVec (n+3) ∧ generator u v w=zeroVec (n+3) := by
  obtain ⟨x,y,z,hne,hu,hv⟩ := null_triple
    (star (u 0)) (star (u (Fin.succ 0))) (star (u (Fin.succ (Fin.succ 0))))
    (star (v 0)) (star (v (Fin.succ 0))) (star (v (Fin.succ (Fin.succ 0))))
  refine ⟨triple n x y z,fun he => hne (congrFun he 0)
    (congrFun he (Fin.succ 0)) (congrFun he (Fin.succ (Fin.succ 0))),?_⟩
  funext i
  unfold generator zeroVec
  rw [triple_overlap,triple_overlap,hu,hv,balanced u v ht]
  grind

theorem null_in_one (u v : Vec 1) (ht : generatorTrace u v=0) :
    generator u v u=zeroVec 1 := by
  have hp := balanced u v ht
  funext i
  have hi : i=0 := by omega
  subst i
  unfold generator zeroVec
  rw [hp]
  simp only [pairTrace,overlap,sum] at hp ⊢
  grind

/-- The unit anchor, trace constraint, and return all refer to the same pair.
The dimension is variable and the sign can be either member of the dual. -/
theorem dimension_of_return {m : Nat} (face : Bool) (u v : Vec m)
    (hu : overlap u u=1) (ht : generatorTrace u v=0) (hr : Returns face u v) :
    m=2 := by
  match m with
  | 0 => exact False.elim (zero_ne_one hu)
  | 1 =>
    have hh := no_null_vector face u v hr u (null_in_one u v ht)
    rw [hh,overlap_zero] at hu
    exact False.elim (zero_ne_one hu)
  | 2 => rfl
  | n+3 =>
    obtain ⟨w,hw,h⟩ := null_above_two n u v ht
    exact False.elim (hw (no_null_vector face u v hr w h))

end Concise.NativeSelection
