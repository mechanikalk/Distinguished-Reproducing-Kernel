import BPAnchor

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


variable {g h A B R S U V W Y Z : X}

/-- Compare the two ordinate readings through the anchor with one
    common slope. No product condition is part of the comparison. -/
def BPMatch (Q : X → X → Prop) (e o n x y z v : X) : Prop :=
  ¬ SameRow Q x z ∧ ∃ m, BPLineAt Q e o n m o x y ∧ BPLineAt Q e o n m o z v

theorem bp_reverse (hit : BPMatch Q e o n x y z v) : BPMatch Q e o n z v x y := by
  obtain ⟨ne,m,left,right⟩ := hit
  exact ⟨fun eq => ne (am_rev eq),m,right,left⟩

/-- A nonblank distance fixes the slope from the ordinate, independently
    of whether its input was supplied by a point of the curve. -/
theorem bp_through (w : rw_marked Q e o f M D P)
    (line : BPLineAt Q e o n m o x y) (xs : IntrinsicSum Q x n s) :
    am_mul Q e o m s y := by
  obtain ⟨_,_,xr,mr,uy⟩ := line
  exact am_move w mr am_refl ((an_group w).single xr xs) ((rc_add_zero w am_refl).mp uy)

/-- Each rational point with live ordinate has just one other live
    intersection through the anchor. The reverse comparison fixes the
    original point. Uniqueness below even covers nonrational candidates. -/
def BPPartner (Q : X → X → Prop) (e o n c k x y : X) : Prop :=
  ∃ z v, ZRational Q e o z ∧ ZRational Q e o v ∧ FibrePoint Q e o c z v ∧
    ¬ SameRow Q v o ∧ BPMatch Q e o n x y z v ∧ BPMatch Q e o n z v x y ∧
    (∀ s t, IntrinsicSum Q x n s → IntrinsicSum Q z n t →
      am_mul Q e o s t k ∧ ¬ SameRow Q s t ∧
      ¬ ∃ a b, ZRational Q e o a ∧ ZRational Q e o b ∧
        am_mul Q e o a a s ∧ am_mul Q e o b b t) ∧
    ∀ U V, FibrePoint Q e o c U V → ¬ SameRow Q V o → BPMatch Q e o n x y U V →
      SameRow Q U z ∧ SameRow Q V v

theorem bp_partner (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (curve : BSDCubic Q e o K L i p n c)
    (nn : am_mul Q e o n n j) (qj : am_mul Q e o q j k)
    (Wn : IntrinsicSum Q W n o) (rx : ZRational Q e o x) (ry : ZRational Q e o y)
    (pt : FibrePoint Q e o c x y) (ny : ¬ SameRow Q y o) :
    BPPartner Q e o n c k x y := by
  have grp := an_group w
  have one := zr_whole w (.inl (count_one w))
  have rn := zr_add w one one two
  obtain ⟨s,xs⟩ := grp.reversible.toProbeSum.total x n
  have ns := fun so => ny ((bp_blank w curve rx pt xs).mpr so)
  obtain ⟨m,z,t,rm,rz,line,third,zt,st⟩ := bp_anchor w kc lc hi hp pn two en curve
    nn qj Wn rx ry pt xs ns
  obtain ⟨v,rv,right,onZ⟩ := third.2.2.1
  have apart := bp_separate w two (an_swap w en) nn qj st (zr_add w rx rn xs)
  have ne := fun xz => apart.1 (grp.single ((ag_rows w xz am_refl am_refl).mp xs) zt)
  have both : BPMatch Q e o n x y z v := ⟨ne,m,line,right⟩
  have nq := (ro_rise w (ro_add w (ro_unit w).1 (ro_unit w).1 two)
    (ro_unit w) (an_swap w en)).2
  have nk := aq_live w qj nq (aq_live w nn (ri_two_live w two) (ri_two_live w two))
  have nt := fun to' => nk ((am_zero w st).mpr (.inr to'))
  have nv := fun vo => nt ((bp_blank w curve rz onZ zt).mp vo)
  refine ⟨z,v,rz,rv,onZ,nv,both,bp_reverse both,?_,?_⟩
  · intro S T xS zT
    have ST := am_move w st (grp.single xs xS) (grp.single zt zT) am_refl
    exact ⟨ST,bp_separate w two (an_swap w en) nn qj ST (zr_add w rx rn xS)⟩
  rintro U V other live ⟨diff,p',left',right'⟩
  have pm := ho_cancel w ns (bp_through w left' xs) (bp_through w line xs)
  obtain ⟨R,g,uR,pg,gv⟩ := id right'
  have same : BPLineAt Q e o n m o U V := ⟨R,g,uR,am_move w pg pm am_refl am_refl,gv⟩
  obtain ⟨_,_,⟨_,uu,_⟩,_⟩ := id other
  have cases' := (third.2.2.2 U (ad_axis w uu)).mp ⟨V,same,other⟩
  have prod := bp_through w same uR
  have nz : ¬ SameRow Q U W := fun eq => live ((am_zero w prod).mpr (.inr
    (grp.single ((ag_rows w eq am_refl am_refl).mp uR) Wn)))
  have uz := (cases'.resolve_left nz).resolve_left (fun eq => diff (am_rev eq))
  have rt := grp.single ((ag_rows w uz am_refl am_refl).mp uR) zt
  exact ⟨uz,am_congr w prod (bp_through w right zt) am_refl rt⟩

#print axioms BPMatch
#print axioms bp_reverse
#print axioms bp_through
#print axioms BPPartner
#print axioms bp_partner
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
