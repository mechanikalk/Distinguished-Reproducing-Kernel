import OPClassPair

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

/-- If both sides reach k, scaling the excess of j over k by i
    gives at least its product with k. This leaves no room for s. -/
theorem op_class_sides (w : rw_marked Q e o f M D P)
    (hi : rc_count Q e o i) (hj : rc_count Q e o j)
    (hs : rc_count Q e o s) (ns : ¬ SameRow Q s o)
    (sum : IntrinsicSum Q i j c) (sd : am_mul Q e o s d c)
    (ij : am_mul Q e o i j v) (vs : IntrinsicSum Q v s u)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (hk : rc_count Q e o k) (kk : am_mul Q e o k k h)
    (kd : am_mul Q e o k d l) (uh : IntrinsicSum Q u h m)
    (ml : Within Q e o m l) : Smaller Q e o i k ∨ Smaller Q e o j k := by
  rcases op_bound w hk hi with ki|ik
  · rcases op_bound w hk hj with ⟨b,hb,kb⟩|jk
    · obtain ⟨p,_,kp⟩ := cd_mul w hk hi
      obtain ⟨q,_,kq⟩ := cd_mul w hk hj
      obtain ⟨r,_,kc⟩ := cd_mul w hk (count_add w hi hj sum)
      obtain ⟨x,_,kx⟩ := cd_mul w hk hb
      obtain ⟨y,_,iy⟩ := cd_mul w hi hb
      obtain ⟨z,px⟩ := (an_group w).reversible.toProbeSum.total p x
      have py := ag_distrib w kb (aq_comm w kp (cd_axis w hi)) iy ij
      have xy := op_within_mul w hb ki (aq_comm w kx (cd_axis w hb)) (aq_comm w iy (cd_axis w hb))
      have zv := (op_shift w px py).mpr xy
      have xh := an_swap w (ag_distrib w kb kk kx kq)
      have zh := bezout_translate w xh px (ag_distrib w sum kp kq kc)
      have dc := divisor_within w hd (aq_live w sd ns nd) ⟨s,hs,aq_comm w sd (cd_axis w hd)⟩
      have uz := (op_shift w (an_swap w uh) (an_swap w zh)).mp
        (within_trans w ml (op_within_mul w hk dc kd kc))
      exact (read_no_back w (show Smaller Q e o v u from ⟨s,hs,ns,vs⟩) (within_trans w uz zv)).elim
    exact .inr jk
  exact .inl ik

#print axioms op_class_sides
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
