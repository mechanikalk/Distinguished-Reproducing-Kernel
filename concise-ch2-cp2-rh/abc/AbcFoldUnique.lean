import AbcFoldRecord

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f H d x y z m t v a U V A W : X}

/-- Equal positive powers fix both endpoint roots. Their gap fixes E
    through y = (g·d)E. The unique radical b of E can then be cancelled
    in both t = ab and E = bU. -/
theorem abc_fold_unique (w : rw_marked Q e o f M D P)
    (hH : rc_count Q e o H) (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (rec1 : AbcFoldRecord Q e o H d x y z m t v a U)
    (rec2 : AbcFoldRecord Q e o H d x y z m t V A W) :
    SameRow Q v V ∧ SameRow Q a A ∧ SameRow Q U W := by
  have root {i j k : X} (hi : rc_count Q e o i) (ni : ¬ SameRow Q i o)
      (hj : rc_count Q e o j) (nj : ¬ SameRow Q j o)
      (ik : rpow_at Q e o i d k) (jk : rpow_at Q e o j d k) : SameRow Q i j :=
    count_bound_antisymm w
      ((abc_order w hi hj).resolve_right fun ji =>
        read_no_back w (abc_power_strict w hj nj hi ni ji nd jk ik) (abc_within_self w k))
      ((abc_order w hj hi).resolve_right fun ij =>
        read_no_back w (abc_power_strict w hi ni hj nj ij nd ik jk) (abc_within_self w k))
  obtain ⟨_,_,_,_,hv,nv,_⟩ := abc_fold_counts w hH rec1
  obtain ⟨_,_,_,_,hV,nV,_⟩ := abc_fold_counts w hH rec2
  obtain ⟨u,g,_,_,_,_,E,b,base,_,ux,vz,_,hE,nE,dE,gq,_,_,_,rb,ab,_,bU⟩ := rec1
  obtain ⟨i,G,_,_,_,_,F,B,other,_,ix,Vz,_,_,_,dF,GQ,_,_,_,rB,AB,_,BW⟩ := rec2
  have ui := root base.1 base.2.2.1 other.1 other.2.2.1 ux ix
  have vV := root hv nv hV nV vz Vz
  have gG := (an_group w).cancel ((ag_rows w ui am_refl am_refl).mp base.2.2.2.2.2.1)
    other.2.2.2.2.2.1 vV
  obtain ⟨p,_,gd⟩ := cd_mul w base.2.1 hd
  have np := aq_live w gd base.2.2.2.1 nd
  have pE := am_compose w gd dE gq
  have pF := am_compose w gd dF (am_move w GQ (am_rev gG) am_refl am_refl)
  have EF := (am_cancel w np pE pF).mpr am_refl
  have bB := abc_radical_unique w rb rB EF
  have nb := ((abc_radical_iff w hE nE).mp rb).2.1
  have ba := aq_comm w ab (cd_axis w rb.1)
  have bA := am_move w (aq_comm w AB (cd_axis w rB.1)) (am_rev bB) am_refl am_refl
  have bW := am_move w BW (am_rev bB) am_refl am_refl
  exact ⟨vV,(am_cancel w nb ba bA).mpr am_refl,(am_cancel w nb bU bW).mpr EF⟩

#print axioms abc_fold_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
