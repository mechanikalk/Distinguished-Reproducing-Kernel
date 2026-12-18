import RHOrthogonal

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
variable {sign : Bool} {A B C E F G U V W Z : X × X}
variable {R : (X × X) → (X × X) → Prop}

/-- Graph of the signed rank-one projector onto Z. The input may be
    isotropic and the numerator may vanish. Only the pole has to be live. -/
def Projector (Q : X → X → Prop) (e o : X) (sign : Bool) (Z A B : X × X) :=
  ∃ d a i, hs_form Q e o sign Z Z d ∧ ¬ SameRow Q d o ∧ hs_form Q e o sign A Z a ∧
    am_mul Q e o i d a ∧ hs_smul Q e o i Z B

theorem projector_at (w : rw_marked Q e o f M D P)
    (zz : hs_form Q e o sign Z Z d) (az : hs_form Q e o sign A Z a) :
    Projector Q e o sign Z A B ↔
      ¬ SameRow Q d o ∧ ∃ i, am_mul Q e o i d a ∧ hs_smul Q e o i Z B := by
  constructor
  · rintro ⟨_,_,i,hh,nh,other,mul,scale⟩
    have eq := hs_unique w hh zz
    exact ⟨fun z => nh (am_trans eq z),i,am_move w mul am_refl eq (hs_unique w other az),scale⟩
  rintro ⟨nd,i,mul,scale⟩
  exact ⟨d,a,i,zz,nd,az,mul,scale⟩

/-- The projector recovers precisely the removed component of a signed
    orthogonal decomposition. -/
theorem projector_drop (w : rw_marked Q e o f M D P)
    (zz : hs_form Q e o sign Z Z d) (nd : ¬ SameRow Q d o)
    (ra : Aligned Q e A.1) :
    Projector Q e o sign Z A B ↔
      ∃ i u v, hs_drop Q e o sign A.1 A.2 Z.1 Z.2 i B.1 B.2 u v := by
  obtain ⟨a,az⟩ := hs_total w sign ra (hs_args w zz).1 A.2 Z.2
  have reading := projector_at (B:=B) w zz (show hs_form Q e o sign A Z a from az)
  constructor
  · intro one
    obtain ⟨_,i,id',iz⟩ := reading.mp one
    obtain ⟨j,b,c,u,v,drop⟩ := hs_drop_total w ra A.2 zz nd
    have ij := hs_div_unique w ((hs_div_exact w (hs_axis w zz) nd).mpr id')
      (hs_drop_value w az zz nd drop) am_refl am_refl
    obtain ⟨jz,jy,bu,cv,rest⟩ := drop
    exact ⟨i,u,v,iz.1,iz.2,
      (ag_rows w (am_congr w jz iz.1 (am_rev ij) am_refl) am_refl am_refl).mp bu,
      (ag_rows w (am_congr w jy iz.2 (am_rev ij) am_refl) am_refl am_refl).mp cv,rest⟩
  rintro ⟨i,u,v,drop⟩
  exact reading.mpr ⟨nd,i,(hs_div_exact w (hs_axis w zz) nd).mp (hs_drop_value w az zz nd drop),
    drop.1,drop.2.1⟩

theorem projector_total (w : rw_marked Q e o f M D P)
    (zz : hs_form Q e o sign Z Z d) (nd : ¬ SameRow Q d o) (ra : Aligned Q e A.1) :
    ∃ B, Projector Q e o sign Z A B := by
  obtain ⟨i,b,c,u,v,drop⟩ := hs_drop_total w ra A.2 zz nd
  exact ⟨(b,c),(projector_drop (A:=A) (B:=(b,c)) w zz nd ra).mpr ⟨i,u,v,drop⟩⟩

theorem projector_single (w : rw_marked Q e o f M D P)
    (one : Projector Q e o sign Z A B) (two : Projector Q e o sign Z A C) :
    SameRow Q B.1 C.1 ∧ SameRow Q B.2 C.2 := by
  obtain ⟨d,a,i,zz,nd,az,id',iz⟩ := one
  obtain ⟨_,j,jd,jz⟩ := (projector_at w zz az).mp two
  have div := hs_div_unique w ((hs_div_exact w (hs_axis w zz) nd).mpr id')
    ((hs_div_exact w (hs_axis w zz) nd).mpr jd) am_refl am_refl
  exact ⟨am_congr w iz.1 jz.1 div am_refl,am_congr w iz.2 jz.2 div am_refl⟩

/-- A multiple of the pole is the projection iff it reproduces the
    input's comparison with that pole. -/
theorem projector_of_pair (w : rw_marked Q e o f M D P)
    (zz : hs_form Q e o sign Z Z d) (nd : ¬ SameRow Q d o)
    (az : hs_form Q e o sign A Z a) (bz : hs_form Q e o sign B Z a)
    (iz : hs_smul Q e o i Z B) : Projector Q e o sign Z A B := by
  obtain ⟨_,id',_⟩ := am_total w (ad_axis w iz.1) d
  exact ⟨d,a,i,zz,nd,az,am_move w id' am_refl am_refl
    (hs_unique w (hs_first w zz iz.1 iz.2 id') bz),iz⟩

theorem projector_fixed (w : rw_marked Q e o f M D P)
    (zz : hs_form Q e o sign Z Z d) (nd : ¬ SameRow Q d o) :
    Projector Q e o sign Z B B ↔ ∃ i, hs_smul Q e o i Z B := by
  constructor
  · rintro ⟨_,_,i,_,_,_,_,iz⟩
    exact ⟨i,iz⟩
  rintro ⟨i,iz⟩
  obtain ⟨a,id',_⟩ := am_total w (ad_axis w iz.1) d
  exact ⟨d,a,i,zz,nd,hs_first w zz iz.1 iz.2 id',id',iz⟩

theorem projector_idempotent (w : rw_marked Q e o f M D P)
    (one : Projector Q e o sign Z A B) : Projector Q e o sign Z B B := by
  obtain ⟨_,_,i,zz,nd,_,_,iz⟩ := one
  exact (projector_fixed w zz nd).mpr ⟨i,iz⟩

#print axioms Projector
#print axioms projector_at
#print axioms projector_drop
#print axioms projector_total
#print axioms projector_single
#print axioms projector_of_pair
#print axioms projector_fixed
#print axioms projector_idempotent
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
