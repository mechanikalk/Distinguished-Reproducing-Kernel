import RHScaledPair
import RHMatrixConverse

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f r u h v g d m a b x y p q i j : X}

/-- Two consecutive applications of the scaled action negate both inputs. -/
def SquareMinusOne (Q : X → X → Prop) (e o r u h v g : X) : Prop :=
  ∀ a b x y p q, ScaledPair Q e o r u h v g a b x y →
    ScaledPair Q e o r u h v g x y p q → IntrinsicSum Q a p o ∧ IntrinsicSum Q b q o

/-- Move the first scale through the second action. Multiplying by d
    then cancels the two scales on each output. -/
theorem unscale_square (w : rw_marked Q e o f M D P)
    (rr : am_mul Q e o r r m) (md : am_mul Q e o m d e)
    (law : SquareMinusOne Q e o r u h v g)
    (first : MatrixPair Q e o u h v g a b x y)
    (second : MatrixPair Q e o u h v g x y p q)
    (da : am_mul Q e o d a i) (db : am_mul Q e o d b j) :
    IntrinsicSum Q i p o ∧ IntrinsicSum Q j q o := by
  have rt := ad_axis w rr
  obtain ⟨s,rx,_⟩ := am_total w rt x
  obtain ⟨t,ry,_⟩ := am_total w rt y
  obtain ⟨k,rp,_⟩ := am_total w rt p
  obtain ⟨l,rq,_⟩ := am_total w rt q
  obtain ⟨A,rk,_⟩ := am_total w rt k
  obtain ⟨B,rl,_⟩ := am_total w rt l
  have moved : MatrixPair Q e o u h v g s t k l :=
    ⟨combine_scale w second.1 rx ry rp,combine_scale w second.2 rx ry rq⟩
  obtain ⟨left,right⟩ := law a b s t A B ⟨x,y,first,rx,ry⟩ ⟨k,l,moved,rk,rl⟩
  have rd := ad_axis w da
  have undo : ∀ {c z : X}, am_mul Q e o m c z → am_mul Q e o d z c := by
    intro c z mc
    obtain ⟨_,dz,_⟩ := am_total w rd z
    exact am_move w dz am_refl am_refl
      (am_rev (am_assoc w (am_reverse w md) mc am_one_left dz))
  exact ⟨ag_distrib w left da (undo (am_compose w rr rp rk)) (am_zero_right w rd),
    ag_distrib w right db (undo (am_compose w rr rq rl)) (am_zero_right w rd)⟩

/-- Test the normalized square on both coordinate vectors. The unscaled
    square has diagonal entries -d and zero off the diagonal. -/
theorem scaled_converse (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (ru : Aligned Q e u) (rh : Aligned Q e h) (rv : Aligned Q e v) (rg : Aligned Q e g)
    (live : ¬ SameRow Q d o) (area : Area Q e o u h v g d)
    (rr : am_mul Q e o r r m) (md : am_mul Q e o m d e)
    (law : SquareMinusOne Q e o r u h v g) : IntrinsicSum Q u g o := by
  have group := an_group w
  have zero := group.reversible.toProbeSum.zero (ra_origin w)
  have left : MatrixPair Q e o u h v g e o u h :=
    ⟨⟨u,o,am_one_left,am_zero_left,(zero u).2⟩,⟨h,o,am_one_left,am_zero_left,(zero h).2⟩⟩
  have right : MatrixPair Q e o u h v g o e v g :=
    ⟨⟨o,v,am_zero_left,am_one_left,(zero v).1⟩,⟨o,g,am_zero_left,am_one_left,(zero g).1⟩⟩
  obtain ⟨x,y,first⟩ := matrix_total w ru rh u h v g
  obtain ⟨p,q,second⟩ := matrix_total w rv rg u h v g
  have rd := ad_axis w (am_reverse w md)
  have de := am_one_right w rd
  have dz := am_zero_right w rd
  obtain ⟨dx,oy⟩ := unscale_square w rr md law left first de dz
  obtain ⟨op,dq⟩ := unscale_square w rr md law right second dz de
  have yo : y = o := pin (rw_exact pin (am_null w)) (group.cancel oy (zero o).1 am_refl)
  have po : p = o := pin (rw_exact pin (am_null w)) (group.cancel op (zero o).1 am_refl)
  have qx : q = x := pin (rw_exact pin (az_diff_axis w rd (am_null w) dx))
    (group.cancel dq dx am_refl)
  subst y p q
  exact matrix_converse w ru rh rv rg live area dx first second

#print axioms SquareMinusOne
#print axioms unscale_square
#print axioms scaled_converse
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
