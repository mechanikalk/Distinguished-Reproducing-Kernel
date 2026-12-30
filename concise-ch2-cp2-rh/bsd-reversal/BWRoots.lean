import BNReturn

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

/-- Different roots with the same sum and product must be partners. -/
theorem bw_roots (w : rw_marked Q e o f M D P)
    (ne : ¬ SameRow Q V Z) (vr : am_mul Q e o V R F) (zs : am_mul Q e o Z S F)
    (left : IntrinsicSum Q V R T) (right : IntrinsicSum Q Z S T) :
    am_mul Q e o V Z F ∧ IntrinsicSum Q V Z T := by
  have grp := an_group w
  obtain ⟨b,zb⟩ := grp.reversible.onto Z R
  have vb := az_difference w (an_swap w left) right zb
  obtain ⟨u,vz,_⟩ := am_total w (ad_axis w vr) Z
  obtain ⟨_,vp,_⟩ := am_total w (ad_axis w vr) b
  obtain ⟨_,zp,_⟩ := am_total w (ad_axis w zs) b
  have eq := grp.cancel (ag_distrib w vb (aq_comm w vz (ad_axis w zs)) zp zs)
    (ag_distrib w zb vz vp vr) am_refl
  have bo : SameRow Q b o := by
    rcases ro_cases w b with h|h
    · exact h
    exact (ne (ho_cancel w h vp (am_move w zp am_refl am_refl eq))).elim
  have zr := (rc_add_zero w bo).mp zb
  exact ⟨am_move w vr am_refl (am_rev zr) am_refl,
    (ag_rows w am_refl (am_rev zr) am_refl).mp left⟩

theorem bw_distances (w : rw_marked Q e o f M D P)
    (hJ : rc_count Q e o J) (nJ : ¬ SameRow Q J o) (jf : IntrinsicSum Q J F o)
    (hv : ZRational Q e o V) (vz : am_mul Q e o V Z F) :
    ¬ SameRow Q V o ∧ ¬ SameRow Q Z o ∧ ¬ SameRow Q V Z := by
  have nf := fun fo => nJ ((rc_add_zero w fo).mp jf)
  refine ⟨fun vo => nf ((am_zero w vz).mpr (.inl vo)),
    fun zo => nf ((am_zero w vz).mpr (.inr zo)),?_⟩
  intro eq
  exact nJ (ro_proper w (roc_nonnegative w hJ)
    ⟨V,zr_real w hv,am_move w vz am_refl (am_rev eq) am_refl⟩ jf).1

#print axioms bw_roots
#print axioms bw_distances
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
