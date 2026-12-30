import RHSphereFixed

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

/-- For top row (n,q,0) with n=p+q and middle row (h,s), d is
    determined by their totals. Recover k+s=h and d+a=s. -/
theorem sphere_interlace (w : rw_marked Q e o f M D P)
    (hr : rc_count Q e o r) (hs : rc_count Q e o s)
    (hu : rc_count Q e o u) (hv : rc_count Q e o v)
    (pq : IntrinsicSum Q p q n) (nq : IntrinsicSum Q n q t)
    (qr : IntrinsicSum Q q r h) (hi : IntrinsicSum Q h u n)
    (sv : IntrinsicSum Q s v q) (middle : IntrinsicSum Q h s m)
    (rest : IntrinsicSum Q m d t) :
    BranchCell Q e o p q r s u v a k ↔ IntrinsicSum Q s k h ∧ IntrinsicSum Q d a s := by
  have g := an_group w
  have add := g.reversible.toProbeSum.total
  obtain ⟨p',ru⟩ := add r u
  have pp := g.cancel (az_rotate w qr ru hi) (an_swap w pq) am_refl
  obtain ⟨b,uv⟩ := add u v
  have bd := g.cancel (raq_medial w hi sv middle uv nq) rest am_refl
  constructor
  · rintro ⟨_,_,_,_,_,_,rv,c,uv',ca⟩
    exact ⟨az_rotate w sv (an_swap w rv) qr,
      (ag_rows w (am_trans (g.single uv' uv) bd) am_refl am_refl).mp ca⟩
  rintro ⟨sk,da⟩
  obtain ⟨l,vr⟩ := add v r
  have lk := g.cancel (az_rotate w sv vr qr) sk am_refl
  exact ⟨hr,hs,hu,hv,(ag_rows w am_refl am_refl pp).mp ru,sv,
    (ag_rows w am_refl am_refl lk).mp (an_swap w vr),d,(ag_rows w am_refl am_refl bd).mp uv,da⟩

#print axioms sphere_interlace
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
