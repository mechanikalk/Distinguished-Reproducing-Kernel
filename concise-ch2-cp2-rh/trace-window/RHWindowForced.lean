import RHWindowRoots

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d h i j k m n p q r u v x y z : X}

variable {S : X → Prop} {K L : X → X → X → Prop} {g l : X}
variable {A B C E F G H I J N R T U V W Y Z : X}

variable {α β γ δ μ ν ξ η ρ σ : X}

/-- For real roots the discriminant equals (β−α)². Inside the
    interval its negative is (2b−t)(2b+t), also a real square.
    Hence the roots agree, even when one of those factors vanishes. -/
theorem window_forced (w : rw_marked Q e o f M D P)
    (pb : ro_positive Q e o b) (bb : am_mul Q e o b b n)
    (sum : IntrinsicSum Q α β t) (prod : am_mul Q e o α β n)
    (dbl : IntrinsicSum Q b b l) (st : am_star Q e o t t)
    (upper : WindowLe Q e o t l)
    (lower : ∃ B, ro_real_square Q e o B ∧ IntrinsicSum Q l t B) :
    am_star Q e o α β := by
  have group := an_group w
  have sn := ro_self w (ro_product w pb.1 pb.1 bb)
  rcases window_split w st sn sum prod with ⟨aa,bb'⟩|ab
  · obtain ⟨A,pA,tA⟩ := upper
    obtain ⟨B,pB,lt⟩ := lower
    obtain ⟨u,au⟩ := group.reversible.onto α β
    have su := ro_difference w aa bb' au
    obtain ⟨U,uu,_⟩ := am_total w (am_star_axis w su) u
    obtain ⟨T,tt,_⟩ := am_total w (am_star_axis w st) t
    have rl := am_star_axis w (ro_self w (ro_add w pb.1 pb.1 dbl))
    obtain ⟨_,lb,_⟩ := am_total w rl b
    obtain ⟨_,ll,_⟩ := am_total w rl l
    have disc := root_discriminant w prod au sum (ad_right w group dbl bb bb lb)
      (ag_distrib w dbl lb lb ll) tt uu
    obtain ⟨_,inv,_⟩ := group.inverse U
    have mul := powers_difference w ll tt tA lt (ro_back w disc inv)
    have zero := (ro_proper w (rr_norm w su uu) (ro_product w pA pB mul) inv).1
    have uo := ((am_zero w uu).mp zero).elim id id
    exact am_star_move w aa am_refl ((rc_add_zero w uo).mp au)
  exact ab

/-- At any point of the critical line, the shared shift is
    exactly the negative squared radius. -/
theorem window_shift (w : rw_marked Q e o f M D P)
    (onLine : Critical Q e o s) (sa : IntrinsicSum Q s a e) (ad : IntrinsicSum Q a d s)
    (dn : NormAt Q e o d m) (cs : Casimir Q e o s c) (shift : IntrinsicSum Q c e z) :
    IntrinsicSum Q z m o := by
  have group := an_group w
  obtain ⟨_,_,_,_,sa',prod,neg,twice,four⟩ := cs
  have dd := shift_square w sa' prod neg twice four shift
    ((ag_rows w (group.cancel sa sa' am_refl) am_refl am_refl).mp ad)
  obtain ⟨y,dy,py⟩ := dn
  obtain ⟨_,xy⟩ := group.reversible.toProbeSum.total d y
  have xo := (residual_line w (ad_axis w prod) sa ad dy xy).mpr onLine
  exact ag_distrib w ((ag_rows w am_refl am_refl xo).mp xy) dd py
    (am_zero_right w (ad_axis w dd))

/-- For a critical parameter, t + N(2s−1) = n + 1.
    Only row equivalence is used to compare intermediate names. -/
theorem window_center (w : rw_marked Q e o f M D P)
    (onLine : Critical Q e o s) (sa : IntrinsicSum Q s a e) (ad : IntrinsicSum Q a d s)
    (dn : NormAt Q e o d m) (cs : Casimir Q e o s c) (shift : IntrinsicSum Q c e z)
    (nz : IntrinsicSum Q n z j) (je : IntrinsicSum Q j e t) (ne : IntrinsicSum Q n e v) :
    IntrinsicSum Q t m v := by
  have zm := window_shift w onLine sa ad dn cs shift
  exact ro_back w (an_swap w (az_rotate w (an_swap w nz) ne je)) zm

#print axioms window_forced
#print axioms window_shift
#print axioms window_center
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
