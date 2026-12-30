import BIEuler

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


variable {C : X → X → X → X → X → X → X → X → X → X → Prop}

/-- The local polynomial evaluated at the norm, with denominators
    cleared. In particular the trace zero and this determinant zero
    never coincide, even on the very same prime and order. -/
def BILocal (Q : X → X → Prop) (e o n : X)
    (C : X → X → X → X → X → X → X → X → X → X → Prop) : Prop :=
  ∀ z, Aligned Q e z →
    (∃ m, BIShift Q e o C z n m) ∧
    (BIShift Q e o C z n o ↔ SameRow Q z o) ∧
    ∀ c t m, HVAt Q C z z c t → BIShift Q e o C z n m →
      (∀ r, BIShift Q e o C z n r ↔ SameRow Q r m) ∧
      (∃ a, am_mul Q e o n z a ∧ IntrinsicSum Q a m o) ∧
      ∀ q, IntrinsicSum Q e n q →
        (∃ y r, am_mul Q e o n c y ∧ am_mul Q e o n q r ∧ IntrinsicSum Q m y r) ∧
        (SameRow Q c o → am_mul Q e o n q m ∧ ¬ SameRow Q m o)

theorem bi_local (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (seq : HVSequence Q e o i p C) : BILocal Q e o n C := by
  intro z rz
  have rn := (norm_pair_axis w pn).1
  have nn := fun no => hp.2.1 ((norm_zero w pn).mp no)
  obtain ⟨m,read⟩ := bi_shift_total w hi seq rz rn
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨x,sq,_⟩ := am_total w rn n
  have calc' : ∀ {c t m}, HVAt Q C z z c t → BIShift Q e o C z n m →
      ∀ q, IntrinsicSum Q e n q →
        (∃ y r, am_mul Q e o n c y ∧ am_mul Q e o n q r ∧ IntrinsicSum Q m y r) ∧
        (SameRow Q c o → am_mul Q e o n q m ∧ ¬ SameRow Q m o) := by
    intro c t b val det q en
    obtain ⟨y,nc,_⟩ := am_total w rn c
    obtain ⟨r,nq,_⟩ := am_total w rn q
    have nx := ag_distrib w en (am_one_right w rn) sq nq
    have sum := bi_shift w hi seq pn rn val sq nc nx det
    refine ⟨⟨y,r,nc,nq,sum⟩,?_⟩
    intro co
    have br := (rc_add_zero w ((am_zero w nc).mpr (.inr co))).mp sum
    have nb := am_move w nq am_refl am_refl (am_rev br)
    have pos := ro_rise w (ro_diag w (norm_pair_axis w pn)) (ro_unit w) (an_swap w en)
    exact ⟨nb,aq_live w nb nn pos.2⟩
  obtain ⟨q,en⟩ := plus e n
  obtain ⟨c,t,val⟩ := hv_values w seq rz rz
  obtain ⟨a,nz,_⟩ := am_total w rn z
  have neg : ∀ {b}, BIShift Q e o C z n b → IntrinsicSum Q a b o := by
    intro b det
    obtain ⟨_,r,nc,nq,sum⟩ := (calc' val det q en).1
    have add := ((bsd_coefficient w hi hp pn en rz).mp (hv_at seq val)).1
    have both := ag_distrib w add nq nz nc
    obtain ⟨_,ab⟩ := plus a b
    have zero := ((an_group w).reversible.toProbeSum.zero (ra_origin w) r).2
    have blank := (an_group w).cancel (az_rotate w both ab (an_swap w sum)) zero am_refl
    exact (ag_rows w am_refl am_refl blank).mp ab
  have unique : ∀ {b r}, BIShift Q e o C z n b → (BIShift Q e o C z n r ↔ SameRow Q r b) := by
    intro b r det
    constructor
    · exact fun other => an_unique w (neg other) (neg det)
    intro rb
    obtain ⟨_,_,_,_,_,_,_,_,_,_,path,first,last,area⟩ := det
    exact ⟨_,_,_,_,_,_,_,_,_,_,path,first,last,bi_area_row w area (am_rev rb)⟩
  refine ⟨⟨m,read⟩,⟨?_,?_⟩,fun _ _ _ v det =>
    ⟨fun _ => unique det,⟨a,nz,neg det⟩,calc' v det⟩⟩
  · intro det
    exact ((am_zero w nz).mp ((rc_add_zero w am_refl).mp (neg det))).resolve_left nn
  intro zo
  exact (unique read).mpr (am_rev ((rc_add_zero w ((am_zero w nz).mpr (.inr zo))).mp
    (an_swap w (neg read))))

#print axioms BILocal
#print axioms bi_local
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
