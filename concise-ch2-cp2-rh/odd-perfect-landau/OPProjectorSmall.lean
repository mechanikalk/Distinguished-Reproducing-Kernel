import OPProjectorTransfer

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

/-- Only the unit can occur as a positive projector remainder inside
    the band. Every other positive remainder lies above its endpoint. -/
theorem op_projector_small (w : rw_marked Q e o f M D P)
    (proj : OPBandProjector Q e o m v)
    (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o) (xm : Within Q e o x m)
    (xx : am_mul Q e o x x c) (ce : IntrinsicSum Q c e n)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) (tn : Smaller Q e o t n)
    (vt : CongruentCount Q e o n v t) : SameRow Q t e ∨ Smaller Q e o m t := by
  rcases op_bound w ht (op_projector_live w proj).1 with tm|mt
  · have hn := rc_succ (count_mul w hx hx xx) ce
    have miss : ¬ CountDvd Q e o n v := fun nv =>
      read_no_back w tn (divisor_within w hn nt (residue_dvd_transport w hn vt nv))
    obtain ⟨p,hp,mp,pn⟩ := (op_projector_nonzero w proj hx nx xm xx ce).mp miss
    have ve := op_projector_high w proj hx xm xx ce hp mp pn
    have te := residue_trans w hp.1 (residue_symm (crt_restrict w hp.1 hp.2.1 pn vt)) ve
    have tp := (op_bound w hp.1 ht).resolve_left
      (fun pt => read_no_back w mp (within_trans w pt tm))
    obtain ⟨d,hd,de⟩ := (rc_cases hp.1).resolve_left hp.2.1
    have nd : ¬ SameRow Q d o := fun h =>
      hp.2.2.1 (am_rev ((rc_add_zero w h).mp (an_swap w de)))
    exact .inl (residue_small_eq w hp.1 ht (count_one w) tp ⟨d,hd,nd,an_swap w de⟩ te)
  exact .inr mt

#print axioms op_projector_small
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
