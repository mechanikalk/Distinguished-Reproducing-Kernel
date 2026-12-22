import OPGridLabels

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Retain the comparisons with every future point, even if the
    names of its two labels differ from those in the load tables. -/
def OPGridCarry (Q : X → X → Prop) (e o m p r : X)
    (G H J : X → X → Prop) : Prop :=
  ∀ j x y u v a b t, G j t → OPGridLabels Q e o m p r j x y →
    SameRow Q u x → SameRow Q v y → H u a → J v b → OPGridPower Q e o p a b t

theorem op_grid_carry {G H J : X → X → Prop} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hm : rc_count Q e o m)
    (hp : CountPrime Q e o p) (odd : ¬ CountDvd Q e o p d) (pp : am_mul Q e o p p q)
    (hr : rc_count Q e o r) (rr : am_mul Q e o r r g)
    (ge : IntrinsicSum Q g e n) (root : CountDvd Q e o p n)
    (old : OPGridCarry Q e o m p r G H J) (first : OPGridLabels Q e o m p r i s t) :
    OPGridCarry Q e o m p r (OPGridNext Q e o (OPGridDist Q e o m) G i)
      (OPGridInc Q e H s) (OPGridInc Q e J t) := by
  rintro j x y u v a b z ⟨l,k,jl,dist,lk⟩ last ux vy ua vb
  obtain ⟨hk,one,both⟩ := op_grid_collide w two hm hp odd pp hr rr ge root first last dist
  refine op_grid_join w two hp.1 pp hk lk (fun a b => old j x y u v a b l jl last ux vy)
    ua vb ?_ ?_
  · rintro (us|vt)
    · exact one (.inl (am_trans (am_rev ux) us))
    exact one (.inr (am_trans (am_rev vy) vt))
  exact fun us vt => both (am_trans (am_rev ux) us) (am_trans (am_rev vy) vt)

#print axioms OPGridCarry
#print axioms op_grid_carry
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
