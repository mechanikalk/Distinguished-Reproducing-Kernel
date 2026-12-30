import BNBounds
import BNLift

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
variable {g h A B E F G H J N R S T U V W Y Z : X}

/-- The two square classes already allowed by the anchor. -/
def BNBase (Q : X → X → Prop) (e o q : X) : X → Prop :=
  BNLift Q e o (BPSquare Q e o) q

theorem bn_exclude (w : rw_marked Q e o f M D P)
    (prime : CountPrime Q e o q) (hx : rc_count Q e o x)
    (ns : ¬ BPSquare Q e o x) (no : ¬ CountDvd Q e o q x) :
    ¬ BNBase Q e o q x := by
  rintro (sq|⟨k,qx,sq⟩)
  · exact ns sq
  obtain ⟨a,ha,aa⟩ := bh_root w (count_mul w prime.1 hx qx) sq
  have qa := (bhc_square w prime ha aa).mp ⟨x,hx,qx⟩
  obtain ⟨_,_,qq⟩ := cd_mul w prime.1 prime.1
  exact no (bhc_unscale w prime.2.1 prime.1 qq qx (bhc_lift w qq aa (bhc_signed qa)))

theorem bn_three (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (nn : am_mul Q e o n n j) (qq : IntrinsicSum Q q q l)
    (hm : rc_count Q e o m) (me : IntrinsicSum Q m e l) (le : IntrinsicSum Q l e g)
    (ml : am_mul Q e o m l b) (be : IntrinsicSum Q b e h)
    (gh : am_mul Q e o g h d) :
    ¬ BNBase Q e o q g ∧ ¬ BNBase Q e o q h ∧ ¬ BNBase Q e o q d := by
  have prime := count_prime_three w two (an_swap w en)
  have hl := rc_succ hm me
  have hg := rc_succ hl le
  have hh := rc_succ (count_mul w hm hl ml) be
  have ql : CountDvd Q e o q l :=
    ⟨n,rc_succ (count_one w) two,aq_comm w ((ri_double w two).mpr qq) (cd_axis w prime.1)⟩
  have qb := cd_trans w ql ⟨m,hm,aq_comm w ml (cd_axis w hl)⟩
  have ng : ¬ CountDvd Q e o q g := fun yes =>
    bp_odd_one w prime (bhc_signed (cd_diff w prime.1 (count_one w) ql yes le))
  have nh : ¬ CountDvd Q e o q h := fun yes =>
    bp_odd_one w prime (bhc_signed (cd_diff w prime.1 (count_one w) qb yes be))
  have nd : ¬ CountDvd Q e o q d := fun yes => (count_euclid w prime hg hh gh yes).elim ng nh
  obtain ⟨g0,h0,d0⟩ := bn_bounds w two en nn qq me le ml be gh
  exact ⟨bn_exclude w prime hg g0 ng,bn_exclude w prime hh h0 nh,
    bn_exclude w prime (count_mul w hg hh gh) d0 nd⟩

#print axioms BNBase
#print axioms bn_exclude
#print axioms bn_three
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
