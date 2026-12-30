import BPReading
import BPProduct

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

/-- On a line whose intercept is blank, recover the missing factor
    from its anchor reading. Only the other distance s is cancelled. -/
theorem bp_zero (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (curve : BSDCubic Q e o K L i p n c)
    (nn : am_mul Q e o n n j) (qj : am_mul Q e o q j k)
    (Wn : IntrinsicSum Q W n o) (read : BPTrace Q e o K L i p W A)
    (rx : ZRational Q e o x) (ry : ZRational Q e o y) (pt : FibrePoint Q e o c x y)
    (line : BPLineAt Q e o n m d x y) (blank : SameRow Q d o)
    (xs : IntrinsicSum Q x n s) (ns : ¬ SameRow Q s o) (zt : IntrinsicSum Q z n t)
    (Wx : IntrinsicSum Q W x l) (lz : IntrinsicSum Q l z u) (mm : am_mul Q e o m m u) :
    am_mul Q e o s t A := by
  have grp := an_group w
  obtain ⟨m',z',t',_,_,other,third,zt',st⟩ := bp_anchor w kc lc hi hp pn two en curve nn qj Wn rx ry pt xs ns
  obtain ⟨_,_,xs',ms,add⟩ := line
  have same := am_move w ms am_refl (grp.single xs' xs) ((rc_add_zero w blank).mp add)
  have eq := ho_cancel w ns (bp_through w other xs) same
  obtain ⟨_,_,left,right,sq⟩ := third.1
  have zz := grp.cancel ((ag_rows w (grp.single left Wx) am_refl am_refl).mp right)
    lz (am_congr w sq mm eq eq)
  have tt := grp.single ((ag_rows w zz am_refl am_refl).mp zt') zt
  exact am_move w st am_refl tt (bp_anchor_value w kc lc hi hp pn two en nn qj Wn read)

theorem bp_roll (w : rw_marked Q e o f M D P)
    (ab : am_mul Q e o A B h) (hc : am_mul Q e o h C u)
    (rb : Aligned Q e B) (rc : Aligned Q e C) : ∃ g, am_mul Q e o B C g ∧ am_mul Q e o g A u := by
  obtain ⟨g,bc,_⟩ := am_total w rb C
  obtain ⟨_,ga,_⟩ := am_total w (am_closed w bc rc) A
  exact ⟨g,bc,am_move w ga am_refl am_refl
    (am_rev (bp_square_swap w ab hc bc ga (ad_axis w ab)))⟩

#print axioms bp_zero
#print axioms bp_roll
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
