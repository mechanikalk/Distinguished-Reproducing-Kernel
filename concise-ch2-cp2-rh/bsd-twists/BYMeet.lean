import BYChord

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f c d i m n p q r u v x R T : X}
variable {K L : X → X → X → Prop}

/-- The line of slope m gives the ordinate m(ur). Its square is
    (ur)²(uv) = u³rT, exactly the scaled point test. -/
theorem by_meet (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (cube : hs_cube Q e o d c) (hu : ZRational Q e o u)
    (un : am_mul Q e o u n d)
    (rx : ZRational Q e o x) (xr : IntrinsicSum Q x n r) (nr : ¬ SameRow Q r o)
    (read : BPTrace Q e o K L i p x T) (rv : am_mul Q e o r v T)
    (hm : ZRational Q e o m) (mm : am_mul Q e o m m R) (uv : am_mul Q e o u v R) :
    ∃ U, BYChord Q e o n c u x U r m := by
  have ru := zr_axis w hu
  obtain ⟨a,ux,_⟩ := am_total w ru x
  obtain ⟨t,ur,_⟩ := am_total w ru r
  obtain ⟨U,mt,_⟩ := am_total w (zr_axis w hm) t
  obtain ⟨l,h,b,⟨j,uu,uj⟩,rT,lh,law⟩ :=
    by_scale w kc lc hi hp pn two en cube hu un rx ux xr read
  have ar := ad_axis w rv
  have at' := am_closed w ur ar
  obtain ⟨g,tt,_⟩ := am_total w at' t
  obtain ⟨s,rr,_⟩ := am_total w ar r
  have js := aq_quad w ur ur uu rr tt
  have sv := am_compose w rr rv rT
  have gR := aq_quad w (aq_comm w uj (am_closed w uu ru)) sv js uv lh
  have tm := aq_comm w mt at'
  have UU := aq_quad w tt mm tm tm gR
  have hn := zr_whole w (.inl (rc_succ (count_one w) two))
  have ht := zr_mul w hu (zr_add w rx hn xr) ur
  have pt : BJPoint Q e o c a U := ⟨zr_mul w hu rx ux,zr_mul w hm ht mt,(law U).mpr UU⟩
  exact ⟨U,rx,xr,nr,a,t,ux,pt,ur,mt⟩

#print axioms by_meet
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
