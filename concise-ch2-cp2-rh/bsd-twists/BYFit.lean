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
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}


variable {g h A B C D' E F G H J N R S T U V W Y Z : X}

variable {C : X → X → X → X → X → X → X → X → X → X → Prop}

/-- Both sides of the product at the actual abscissa have a
    common cube factor. Cancel it and one live anchor distance. -/
theorem by_slope (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (cube : hs_cube Q e o d c) (hu : ZRational Q e o u)
    (nu : ¬ SameRow Q u o) (un : am_mul Q e o u n d)
    (chord : BYChord Q e o n c u x U r m) (mm : am_mul Q e o m m R)
    (uv : am_mul Q e o u v R) (read : BPTrace Q e o K L i p x T) :
    am_mul Q e o r v T := by
  obtain ⟨rx,xr,nr,a,t,ux,pt,ur,mt⟩ := chord
  obtain ⟨l,h,b,ul,rT,lh,law⟩ :=
    by_scale w kc lc hi hp pn two en cube hu un rx ux xr read
  have yy := (law U).mp pt.2.2
  have nl : ¬ SameRow Q l o := fun lo => nu ((hs_cube_zero w ul).mp lo)
  obtain ⟨j,uu,uj⟩ := ul
  have ar := ad_axis w rT
  have at' := am_closed w ur ar
  obtain ⟨g,tt,_⟩ := am_total w at' t
  obtain ⟨i,rr,_⟩ := am_total w ar r
  obtain ⟨s,rv,_⟩ := am_total w ar v
  obtain ⟨k,rs,_⟩ := am_total w ar s
  have tm := aq_comm w mt at'
  have gR := aq_quad w tm tm tt mm yy
  have ji := aq_quad w ur ur uu rr tt
  have iv := am_compose w rr rv rs
  have lk := aq_quad w ji uv (aq_comm w uj (am_closed w uu (zr_axis w hu))) iv gR
  have hk := (am_cancel w nl lh lk).mpr am_refl
  exact am_move w rv am_refl am_refl (am_rev ((am_cancel w nr rT rs).mpr hk))

/-- Two distinct normalized abscissas on one physical chord
    force the zero and fix the measured common ratio. -/
theorem by_fit (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (seq : HVSequence Q e o i p C)
    (cube : hs_cube Q e o d c) (hu : ZRational Q e o u)
    (nu : ¬ SameRow Q u o) (un : am_mul Q e o u n d)
    (left : BYChord Q e o n c u x U r m) (right : BYChord Q e o n c u y V t m)
    (ne : ¬ SameRow Q x y) (mm : am_mul Q e o m m R)
    (rs : Aligned Q e s) (ra : Aligned Q e a) (na : ¬ SameRow Q a o)
    (rb : Aligned Q e b) (nb : ¬ SameRow Q b o) :
    BMFit Q e o C s a b x y r t v ↔ BSDOrderOne Q o C s ∧ am_mul Q e o u v R := by
  have grp := an_group w
  have zero := bm_zero w hi hp pn seq en rs
  obtain ⟨l,ul⟩ := by_div w (zr_axis w hu) nu R
  have one := fun T => by_slope (T:=T) w kc lc hi hp pn two en cube hu nu un left mm ul
  have other := fun T => by_slope (T:=T) w kc lc hi hp pn two en cube hu nu un right mm ul
  constructor
  · rintro ⟨A,B,first,second,rv,tv⟩
    obtain ⟨h,qh⟩ := grp.reversible.toProbeSum.total q s
    obtain ⟨E,ah,read⟩ := bm_shift w kc lc hi hp pn seq en rs ra na qh first
    obtain ⟨F,bh,read'⟩ := bm_shift w kc lc hi hp pn seq en rs rb nb qh second
    have diff := fun eq => ne (grp.cancel (an_swap w left.2.1) (an_swap w right.2.1) eq)
    obtain ⟨ho,vl⟩ := bm_cancel w diff rv tv (one E read) (other F read') ah bh
    exact ⟨zero.mpr ((ag_rows w am_refl am_refl ho).mp qh),
      am_move w ul am_refl (am_rev vl) am_refl⟩
  rintro ⟨order,uv⟩
  have qs := zero.mp order
  have lv := (am_cancel w nu ul uv).mpr am_refl
  obtain ⟨A,read,_⟩ := bp_read w kc lc hi hp pn two en left.1
  obtain ⟨B,read',_⟩ := bp_read w kc lc hi hp pn two en right.1
  exact ⟨A,B,(bj_change w kc lc hi hp pn seq en qs ra na (zr_axis w left.1)).mpr read,
    (bj_change w kc lc hi hp pn seq en qs rb nb (zr_axis w right.1)).mpr read',
    am_move w (one A read) am_refl lv am_refl,
    am_move w (other B read') am_refl lv am_refl⟩

#print axioms by_slope
#print axioms by_fit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
