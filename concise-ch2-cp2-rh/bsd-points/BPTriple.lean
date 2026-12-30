import BPZero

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


variable {g h A B C R S U V W Y Z : X}

/-- The three trace readings on a rational secant or tangent multiply
    to a square. None of the three is adjusted at the anchor. -/
theorem bp_triple (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (curve : BSDCubic Q e o K L i p n c)
    (nn : am_mul Q e o n n j) (qj : am_mul Q e o q j k)
    (rx : ZRational Q e o x) (rU : ZRational Q e o U) (pt : FibrePoint Q e o c x U)
    (ry : ZRational Q e o y) (rV : ZRational Q e o V) (other : FibrePoint Q e o c y V)
    (rd : ZRational Q e o d) (line : BPLineAt Q e o n m d x U)
    (second : BPLineAt Q e o n m d y V)
    (test : ¬ SameRow Q x y ∨ BPContact Q e o m x U)
    (rz : ZRational Q e o z) (third : BPThird Q e o n c m d x y z)
    (tx : BPTrace Q e o K L i p x A) (ty : BPTrace Q e o K L i p y B)
    (tz : BPTrace Q e o K L i p z C) (ab : am_mul Q e o A B h) (hc : am_mul Q e o h C u) :
    BPSquare Q e o u := by
  have grp := an_group w
  obtain ⟨W,rW,_,last⟩ := third.2.2.1
  obtain ⟨r,xr⟩ := grp.reversible.toProbeSum.total x n
  obtain ⟨s,ys⟩ := grp.reversible.toProbeSum.total y n
  obtain ⟨t,zt⟩ := grp.reversible.toProbeSum.total z n
  obtain ⟨_,ra,xx⟩ := bp_weight w kc lc hi hp pn en curve rx pt xr tx
  obtain ⟨_,sb,yy⟩ := bp_weight w kc lc hi hp pn en curve ry other ys ty
  obtain ⟨_,tc,zz⟩ := bp_weight w kc lc hi hp pn en curve rz last zt tz
  obtain ⟨l,rs,_⟩ := am_total w (ad_axis w ra) s
  obtain ⟨g,dd,_⟩ := am_total w (zr_axis w rd) d
  have prod := (third.2.1 r s t l g xr ys zt rs).mpr dd
  rcases hs_row_cases w d o with blank|live
  · have root := (am_zero w prod).mp ((am_zero w dd).mpr (.inl blank))
    obtain ⟨_,_,xy,lz,mm⟩ := third.1
    have through {x A} (rx : ZRational Q e o x) (tr : BPTrace Q e o K L i p x A) :
        Aligned Q e A := by
      obtain ⟨_,_,all⟩ := bp_read w kc lc hi hp pn two en rx
      exact zr_axis w (all A tr).2.1
    have apart : SameRow Q r o → SameRow Q s o → False := by
      intro ro so
      have eq := grp.cancel (an_swap w xr) (an_swap w ys) (am_trans ro (am_rev so))
      rcases test with ne|contact
      · exact ne eq
      exact bp_contact_live w curve.1 pt contact ((bp_blank w curve rx pt xr).mpr ro)
    rcases hs_row_cases w r o with ro|nr
    · have xn := (ag_rows w am_refl am_refl ro).mp xr
      have ns := apart ro
      have st := bp_zero w kc lc hi hp pn two en curve nn qj xn tx ry rV other second blank
        ys ns zt xy lz mm
      obtain ⟨_,bc,fa⟩ := bp_roll w ab hc (through ry ty) (through rz tz)
      exact bp_anchor_product w rV rW yy zz sb tc st bc fa
    rcases hs_row_cases w s o with so|ns
    · have yn := (ag_rows w am_refl am_refl so).mp ys
      have rt := bp_zero w kc lc hi hp pn two en curve nn qj yn ty rx rU pt line blank
        xr nr zt (an_swap w xy) lz mm
      obtain ⟨_,ac,fb⟩ := bp_roll w (aq_comm w ab (through ry ty)) hc (ad_axis w ab) (through rz tz)
      exact bp_anchor_product w rU rW xx zz ra tc rt ac fb
    have to' := root.resolve_left (aq_live w rs nr ns)
    have zn := (ag_rows w am_refl am_refl to').mp zt
    obtain ⟨_,zx⟩ := grp.reversible.toProbeSum.total z x
    have zy := bp_swap w xy lz (an_swap w zx)
    have rs' := bp_zero w kc lc hi hp pn two en curve nn qj zn tz rx rU pt line blank
      xr nr ys zx zy mm
    exact bp_anchor_product w rU rV xx yy ra sb rs' ab hc
  exact bp_product w rU rV rW rd live xx yy zz ra sb tc rs prod dd ab hc

#print axioms bp_triple
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
