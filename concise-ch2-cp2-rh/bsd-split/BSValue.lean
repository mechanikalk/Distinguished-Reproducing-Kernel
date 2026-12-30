import BSResidual

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}


variable {g h A B C D' E F G H J R S T U V W Y Z : X}

/-- Evaluate the cut, before its zero test, at an arbitrary displacement
    f' with blank trace. The three differences use that same f'. -/
theorem bs_value (w : rw_marked Q e o f M D P)
    {f' X' : X}
    (rv : Aligned Q e v) (rd : Aligned Q e d)
    (left : BPColumn Q e o q u j b r A)
    (trial : BPColumn Q e o q u j f' v B)
    (ff : am_mul Q e o f' f' S) (zero : IntrinsicSum Q q S o)
    (qb : IntrinsicSum Q q b r) (qc : IntrinsicSum Q q c s)
    (qg : IntrinsicSum Q q g t)
    (bc : IntrinsicSum Q b c h) (ht : IntrinsicSum Q h t u)
    (st : am_mul Q e o s t A) (hit : am_mul Q e o r A k)
    (mm : am_mul Q e o m m u) (md : am_mul Q e o m d p) (pp : IntrinsicSum Q p p j)
    (dd : am_mul Q e o d d k)
    (fx : IntrinsicSum Q f' X' b) (fy : IntrinsicSum Q f' Y c) (fz : IntrinsicSum Q f' Z g)
    (rx : Aligned Q e X')
    (mv : am_mul Q e o m v l) (ld : IntrinsicSum Q l d W)
    (yz : am_mul Q e o Y Z C) (xc : am_mul Q e o X' C R) :
    am_mul Q e o W W R := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  obtain ⟨_,_,_,_,qf,ff',add,uv,uj,last⟩ := id trial
  have blank := grp.single ((ag_rows w am_refl (am_congr w ff' ff am_refl am_refl)
    am_refl).mp add) zero
  have vX := bp_sum w qf qb fx
  have vY := bp_sum w qf qc fy
  have vZ := bp_sum w qf qg fz
  obtain ⟨L,tY⟩ := plus t Y
  obtain ⟨U,fb⟩ := plus f' b
  have relation := defect_assoc w (an_swap w fb) fy bc
  have next := az_rotate w relation (an_swap w tY) ht
  obtain ⟨G,xl,_⟩ := am_total w rx L
  have gap := bp_gap w trial left fb next fx xl
  obtain ⟨E,vB,_⟩ := am_total w rv B
  have residual := bs_residual w rv vX vY vZ tY st hit xl gap vB yz xc
  obtain ⟨_,sq,_⟩ := am_total w (an_sum_axis w (am_closed w mv rv) rd ld) W
  have val := bs_line w rv rd mv ld mm md pp dd uv uj
    ((ag_rows w am_refl am_refl blank).mp last) vB sq
  exact am_move w sq am_refl am_refl (grp.cancel val residual am_refl)

#print axioms bs_value
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
