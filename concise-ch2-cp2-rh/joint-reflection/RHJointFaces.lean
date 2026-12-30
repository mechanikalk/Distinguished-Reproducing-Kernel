import RHJointParts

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

/-- An adjoint-fixed pairing gives common outputs on both faces.
    This also covers the reciprocal extended by zero. -/
theorem joint_fixed (w : rw_marked Q e o f M D P) (kval : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lval : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (xy : ap_value Q e o x y z) (self : am_star Q e o z z) :
    hs_match K L x y y x := by
  have yx := ap_swap w xy self
  apply hs_match_of_cells w kval lval
  · intro r read
    obtain ⟨a,xa,ar⟩ := (kval _ _ _).mp read
    exact (kval _ _ _).mpr ⟨a,ap_compat w yx am_refl am_refl (ap_unique w xy xa),ar⟩
  intro t read
  obtain ⟨a,i,r,xa,rest⟩ := (lval _ _ _).mp read
  exact (lval _ _ _).mpr ⟨a,i,r,ap_compat w yx am_refl am_refl (ap_unique w xy xa),rest⟩

/-- A single reversal on the ordered pair (d,d*) determines
    the square d² up to the exceptional product 3. -/
theorem joint_reversal (w : rw_marked Q e o f M D P) (kval : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lval : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e t) (three : IntrinsicSum Q t e n)
    (db : am_star Q e o d b) (dm : am_mul Q e o d b m)
    (dz : am_mul Q e o d d z) (zy : am_star Q e o z y)
    (both : hs_match K L d b b d) :
    am_star Q e o z z ∨ (IntrinsicSum Q z y o ∧ am_mul Q e o m m n) := by
  have pair := hs_pair_product w db dz
  rcases hs_match_ambiguity w two three pair (ap_swap w pair zy)
      (hs_match_tables kval lval both) with same | ⟨neg,prod⟩
  · exact .inl (am_star_move w zy am_refl (am_rev same))
  have dn : NormAt Q e o d m := ⟨b,db,dm⟩
  exact .inr ⟨neg,norm_mul w dn dn dz ⟨y,zy,prod⟩⟩

/-- For m ≥ 2, m² exceeds 3. Expand m² as 4 + (m−2)(m+2). -/
theorem joint_exclude (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e t) (three : IntrinsicSum Q t e n)
    (four : IntrinsicSum Q t t k) (low : WindowLe Q e o t m) :
    ¬ am_mul Q e o m m n := by
  intro mn
  have group := an_group w
  obtain ⟨a,pa,ta⟩ := low
  have pt := ro_rise w (ro_unit w).1 (ro_unit w) two
  have pm := ro_add w pt.1 pa ta
  obtain ⟨_,mt⟩ := group.reversible.toProbeSum.total m t
  obtain ⟨_,kp⟩ := group.reversible.onto k n
  have tt : am_mul Q e o t t k := by
    obtain ⟨_,mul,_⟩ := am_total w (am_star_axis w (ro_self w pt.1)) t
    have eq := group.single (ad_right w group two am_one_left am_one_left mul) four
    exact am_move w mul am_refl am_refl eq
  have pos := ro_product w pa (ro_add w pm pt.1 mt) (powers_difference w mn tt ta mt kp)
  have nk := defect_assoc w three two four
  exact ro_strict w (gap_raise w pos kp ⟨e,ro_unit w,nk⟩) am_refl

#print axioms joint_fixed
#print axioms joint_reversal
#print axioms joint_exclude
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
