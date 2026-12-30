import BPPartner
import BPTraceSquare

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

/-- Look up an abscissa by its actual compact shift. -/
def BPTrace (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (i p x t : X) : Prop :=
  ∃ a, IntrinsicSum Q e a x ∧ ProbeTrace Q e o K L i a p t

/-- Rationality and positivity of this reading precede any point
    membership, including the choice of ordinate. -/
theorem bp_read (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (rx : ZRational Q e o x) :
    ∃ t, BPTrace Q e o K L i p x t ∧
      ∀ T, BPTrace Q e o K L i p x T →
        SameRow Q T t ∧ ZRational Q e o T ∧ ro_positive Q e o T := by
  have grp := an_group w
  have one := zr_whole w (.inl (count_one w))
  obtain ⟨a,ea⟩ := grp.reversible.onto e x
  have ra := zr_sub w rx one ea
  obtain ⟨z,aa,_⟩ := am_total w (zr_axis w ra) a
  obtain ⟨t,qt⟩ := grp.reversible.toProbeSum.total q z
  have rq := zr_add w one (zr_add w one one two) en
  refine ⟨t,⟨a,ea,(hj_trace w kc lc hi hp pn aa en).mpr qt⟩,?_⟩
  rintro T ⟨b,eb,read⟩
  have eq := grp.cancel ea eb am_refl
  have bb := am_move w aa eq eq am_refl
  have qT := (hj_trace w kc lc hi hp pn bb en).mp read
  exact ⟨grp.single qT qt,zr_add w rq (zr_mul w ra ra aa) qT,
    bsd_rational w kc lc hi (zr_sub w rx one eb) read⟩

theorem bp_weight (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (en : IntrinsicSum Q e n q)
    (curve : BSDCubic Q e o K L i p n c)
    (rx : ZRational Q e o x) (pt : FibrePoint Q e o c x y)
    (xr : IntrinsicSum Q x n r) (read : BPTrace Q e o K L i p x t) :
    ∃ k, am_mul Q e o r t k ∧ am_mul Q e o y y k := by
  obtain ⟨a,ea,trace⟩ := read
  have ra := az_diff_axis w am_unit (zr_axis w rx) ea
  obtain ⟨_,s,k,_,probe,rs,_,points,_⟩ := curve.2 a e a x r (ap_scalar w ra) ea xr
  obtain ⟨_,aa,_⟩ := am_total w ra a
  have law := fun v => hj_trace (t:=v) w kc lc hi hp pn aa en
  have eq := (an_group w).single ((law s).mp probe) ((law t).mp trace)
  exact ⟨k,am_move w rs am_refl eq am_refl,(points y).mp pt⟩

/-- The trace at the anchor is nonzero even though its measured
    distance is zero. -/
theorem bp_anchor_value (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (nn : am_mul Q e o n n j) (qj : am_mul Q e o q j k)
    (xn : IntrinsicSum Q x n o) (read : BPTrace Q e o K L i p x A) :
    SameRow Q k A := by
  obtain ⟨a,ea,trace⟩ := read
  have qa := defect_assoc w (an_swap w en) ea (an_swap w xn)
  obtain ⟨_,_,_,_,_,aa,qt,oh,hb,bt⟩ := bp_anchor_column w two en nn qj qa am_unit
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have ho := (am_zero w oh).mpr (.inr am_refl)
  have bo := (an_group w).single ((ag_rows w ho am_refl am_refl).mp hb) (zero o).1
  have tk := (an_group w).single ((ag_rows w bo am_refl am_refl).mp bt) (zero k).1
  exact am_trans (am_rev tk) ((an_group w).single qt ((hj_trace w kc lc hi hp pn aa en).mp trace))

#print axioms BPTrace
#print axioms bp_read
#print axioms bp_weight
#print axioms bp_anchor_value
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
