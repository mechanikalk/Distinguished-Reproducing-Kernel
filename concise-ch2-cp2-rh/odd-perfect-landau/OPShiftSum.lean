import OPShiftPeak

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f f' a b c d g h i j k l m n p q r s t u v x y z : X}


/-- At a fixed positive x, one sum x + (a + Fk) carries every
    power of p occurring among these sums through index m. -/
theorem op_shift_sum {F : X} (w : rw_marked Q e o f M D P)
    (hF : rc_count Q e o F) (ha : rc_count Q e o a) (hm : rc_count Q e o m)
    (hp : CountPrime Q e o p) (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o) :
    ∃ k v y z, rc_count Q e o k ∧ Within Q e o k m ∧ am_mul Q e o F k v ∧
      IntrinsicSum Q a v y ∧ IntrinsicSum Q x y z ∧
      ∀ j d u s, rc_count Q e o j → Within Q e o j m → am_mul Q e o F j d →
        IntrinsicSum Q a d u → IntrinsicSum Q x u s → OPPrimePart Q e o p s z := by
  let G : X → X → Prop := fun j s => ∃ d u, am_mul Q e o F j d ∧
    IntrinsicSum Q a d u ∧ IntrinsicSum Q x u s
  have all : ∀ j, rc_count Q e o j → ∃ s, G j s := by
    intro j hj
    obtain ⟨d,_,fj⟩ := cd_mul w hF hj
    obtain ⟨u,ad⟩ := (an_group w).reversible.toProbeSum.total a d
    obtain ⟨s,xu⟩ := (an_group w).reversible.toProbeSum.total x u
    exact ⟨s,d,u,fj,ad,xu⟩
  have live : ∀ j s, rc_count Q e o j → G j s → rc_count Q e o s ∧ ¬ SameRow Q s o := by
    rintro j s hj ⟨d,u,fj,ad,xu⟩
    have hu := count_add w ha (count_mul w hF hj fj) ad
    refine ⟨count_add w hx hu xu,fun so => nx ?_⟩
    exact (ro_proper w (roc_nonnegative w hx) (roc_nonnegative w hu)
      ((ag_rows w am_refl am_refl so).mp xu)).1
  have single : ∀ j k s z, SameRow Q j k → G j s → G k z → SameRow Q s z := by
    rintro j k s z jk ⟨d,u,fj,ad,xu⟩ ⟨v,y,fk,av,xy⟩
    have dv := am_congr w fj fk am_refl jk
    have uy := (an_group w).single ((ag_rows w am_refl dv am_refl).mp ad) av
    exact (an_group w).single ((ag_rows w am_refl uy am_refl).mp xu) xy
  obtain ⟨k,z,hk,km,⟨v,y,fk,av,xy⟩,top⟩ := op_shift_peak_part w hm hp G all live single
  exact ⟨k,v,y,z,hk,km,fk,av,xy,fun j d u s hj jm fj ad xu =>
    top j s hj jm ⟨d,u,fj,ad,xu⟩⟩

#print axioms op_shift_sum
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
