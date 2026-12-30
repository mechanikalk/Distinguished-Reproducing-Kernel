import BDRead
import BDKeep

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


variable {g h A B C' D' E F G H J R S T U V W Y Z : X}

variable {C : X → X → X → X → X → X → X → X → X → X → Prop}

/-- The selected prime gives 4(1−u), where u is the product of
    the complementary rows. This covers every parameter, even
    the midpoint and the real axis. -/
theorem bd_trace (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (seq : HVSequence Q e o i p C) (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (nn : am_mul Q e o n n j)
    (read : BDRead Q e o x y u z) (ur : IntrinsicSum Q u r e) :
    HVAt Q C z z t a ↔ am_mul Q e o j r t ∧ SameRow Q a e := by
  have grp := an_group w
  have rj := am_closed w nn (ad_axis w nn)
  obtain ⟨U,ju,_⟩ := am_total w rj u
  obtain ⟨c,_,ce,uc⟩ := bd_casimir w two nn read ju
  obtain ⟨T,jr,_⟩ := am_total w rj r
  have uj := ag_distrib w ur ju jr (am_one_right w rj)
  have zero := grp.reversible.toProbeSum.zero (ra_origin w)
  have ct := az_rotate w (an_swap w uc) uj (zero T).1
  have qe := defect_assoc w (an_swap w en) two ((ri_double w two).mp nn)
  have zq := defect_assoc w ce (an_swap w qe) ct
  have trial := bsd_prime_trial w hi hp pn en (bd_axis w read).2.2.2 (an_swap w zq) seq
  exact (hv_unique w seq trial).trans
    ⟨fun h => ⟨am_move w jr am_refl am_refl (am_rev h.1),h.2⟩,
     fun h => ⟨am_congr w h.1 jr am_refl am_refl,h.2⟩⟩

theorem bd_order (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (seq : HVSequence Q e o i p C) (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (nn : am_mul Q e o n n j)
    (read : BDRead Q e o x y u z) :
    BSDOrderOne Q o C z ↔ SameRow Q u e := by
  obtain ⟨r,ur⟩ := (an_group w).reversible.onto u e
  have live := aq_live w nn (ri_two_live w two) (ri_two_live w two)
  constructor
  · rintro ⟨a,val,_⟩
    have mul := ((bd_trace w hi hp pn seq two en nn read ur).mp val).1
    exact (rc_add_zero w (((am_zero w mul).mp am_refl).resolve_left live)).mp ur
  intro same
  have ro := (an_group w).cancel ur
    ((ag_rows w (am_rev same) am_refl am_refl).mp
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).2) am_refl
  exact ⟨e,(bd_trace w hi hp pn seq two en nn read ur).mpr
    ⟨am_move w (am_zero_right w (am_closed w nn (ad_axis w nn))) am_refl (am_rev ro) am_refl,
     am_refl⟩,am_one_live w⟩

theorem bd_six (w : rw_marked Q e o f M D P) (read : BDRead Q e o x y u z) :
    SameRow Q u e ↔ SixthPair Q e o x y :=
  ⟨fun h => ⟨(bd_axis w read).2.1,read.1,am_move w read.2.1 am_refl am_refl h⟩,
    fun h => am_congr w read.2.1 h.2.2 am_refl am_refl⟩

#print axioms bd_trace
#print axioms bd_order
#print axioms bd_six
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
