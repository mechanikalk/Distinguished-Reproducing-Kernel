import BRootReturn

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
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

/-- For the quotient q at rs − 1, the positive remainder u at rs
    is at most d. Since d ≤ r, at least r multiples have been read. -/
theorem bob_weight_quotient (w : rw_marked Q e o f M D P)
    (hr : rc_count Q e o r) (rs : IntrinsicSum Q r e s) (rS : am_mul Q e o r s N)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (dr : Within Q e o d r) (hq : rc_count Q e o q)
    (dq : am_mul Q e o d q a) (au : IntrinsicSum Q a u N)
    (ud : Within Q e o u d) : Within Q e o r q := by
  have hs := rc_succ hr rs
  obtain ⟨t,qt⟩ := (an_group w).reversible.toProbeSum.total q e
  have ht := rc_succ hq qt
  obtain ⟨x,_,ds⟩ := cd_mul w hd hs
  obtain ⟨y,_,dt⟩ := cd_mul w hd ht
  have xN := be_mono w hs dr (aq_comm w ds (cd_axis w hs)) (aq_comm w rS (cd_axis w hs))
  have Ny := bds_harmonic_add w (bo_inside w) ud au
    (ag_distrib w qt dq (am_one_right w (cd_axis w hd)) dt)
  exact be_skip w rs qt (be_order w hd nd hs ht ds dt (within_trans w xN Ny))

/-- With z = q − r and l + u = d, the two factors r(i+1)
    and si split as dz + u and dz − l. Their product is N i(i+1). -/
theorem bob_weight_split (w : rw_marked Q e o f M D P)
    (hr : rc_count Q e o r) (rs : IntrinsicSum Q r e s) (rS : am_mul Q e o r s N)
    (hd : rc_count Q e o d) (hi : rc_count Q e o i)
    (di : IntrinsicSum Q d i r) (ij : IntrinsicSum Q i e j)
    (ij' : am_mul Q e o i j x) (Nx : am_mul Q e o N x b)
    (dq : am_mul Q e o d q a) (au : IntrinsicSum Q a u N)
    (lu : IntrinsicSum Q l u d) (rz : IntrinsicSum Q r z q)
    (dz : am_mul Q e o d z p) :
    ∃ m y, IntrinsicSum Q p u m ∧ IntrinsicSum Q y l p ∧ am_mul Q e o m y b := by
  have grp := an_group w
  have hs := rc_succ hr rs
  have hj := rc_succ hi ij
  obtain ⟨m,_,rj⟩ := cd_mul w hr hj
  obtain ⟨y,_,si⟩ := cd_mul w hs hi
  obtain ⟨c,_,dr⟩ := cd_mul w hd hr
  obtain ⟨f',_,ds⟩ := cd_mul w hd hs
  have cm := ag_distrib w (az_rotate w di ij rs) (aq_comm w dr (cd_axis w hr)) rj rS
  have cp := ag_distrib w rz dr dz dq
  have pu := an_swap w (az_difference w au cm cp)
  have fy := ad_right w grp di ds (aq_comm w si (cd_axis w hi)) rS
  have cd := ag_distrib w rs dr (am_one_right w (cd_axis w hd)) ds
  have yd := az_difference w fy cm cd
  obtain ⟨h,yl⟩ := grp.reversible.toProbeSum.total y l
  have hu := defect_assoc w yl lu yd
  have eq := grp.cancel (an_swap w hu) (an_swap w pu) am_refl
  exact ⟨m,y,pu,(ag_rows w am_refl am_refl eq).mp yl,
    aq_quad w rS (aq_comm w ij' (cd_axis w hj)) rj si Nx⟩

#print axioms bob_weight_quotient
#print axioms bob_weight_split
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
