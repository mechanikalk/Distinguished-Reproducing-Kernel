import RHCenterAction
import RHProjectorPair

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

variable {K L : X → X → X → Prop} {g h : X}
variable {sign : Bool} {A B C E F G U V W Z : X × X}
variable {R S : (X × X) → (X × X) → Prop} {T : X → X → Prop}


/-- Scalar identity on the homogeneous carrier. -/
def CarrierScalar (Q : X → X → Prop) (e o j : X) (U V : X × X) :=
  Aligned Q e U.1 ∧ hs_smul Q e o j U V

theorem scalar_output (w : rw_marked Q e o f M D P)
    (h : CarrierScalar Q e o j U V) : Aligned Q e V.1 := am_closed w h.2.1 h.1

theorem centered_split (w : rw_marked Q e o f M D P)
    (h : CenteredProjection Q e o sign j Z U V) :
    CarrierDiff Q (Projector Q e o sign Z) (CarrierScalar Q e o j) U V := by
  have ra := (centered_axes w h).1
  obtain ⟨B,C,p,jc,cv,cv'⟩ := h
  exact ⟨B,C,p,⟨ra,jc⟩,cv,cv'⟩

theorem carrier_scalar_trace (w : rw_marked Q e o f M D P) (rj : Aligned Q e j)
    (tr : CarrierTrace Q e o f (CarrierScalar Q e o j) t) :
    ∃ b, IntrinsicSum Q j j b ∧ IntrinsicSum Q b j t := by
  obtain ⟨U,V,W,p,q,b,hu,hv,hw,_,ve,wf,pq,ub⟩ := tr
  have je := am_one_right w rj
  have eq := am_congr w hu.2.1 je am_refl am_refl
  have vj := ap_unique w ve (ap_linear w (ap_scalar w am_unit) hv.2.2 je)
  have wj := ap_unique w wf (ap_linear w (trace_basis w) hw.2.2 je)
  exact ⟨b,(ag_rows w vj wj am_refl).mp pq,an_swap w ((ag_rows w eq am_refl am_refl).mp ub)⟩

theorem three_positive (w : rw_marked Q e o f M D P)
    (ee : IntrinsicSum Q e e a) (ae : IntrinsicSum Q a e b) :
    ro_positive Q e o b :=
  ro_rise w (ro_rise w (ro_unit w).1 (ro_unit w) ee).1 (ro_unit w) ae

theorem scalar_triple (w : rw_marked Q e o f M D P) (rj : Aligned Q e j)
    (ee : IntrinsicSum Q e e a) (ae : IntrinsicSum Q a e b)
    (tr : CarrierTrace Q e o f (CarrierScalar Q e o j) t) :
    am_mul Q e o j b t := by
  obtain ⟨_,jj,s⟩ := carrier_scalar_trace w rj tr
  obtain ⟨_,ja,_⟩ := am_total w rj a
  obtain ⟨_,jb,_⟩ := am_total w rj b
  have je := am_one_right w rj
  have k := am_move w ja am_refl am_refl ((an_group w).single (ag_distrib w ee je je ja) jj)
  exact am_move w jb am_refl am_refl ((an_group w).single (ag_distrib w ae k je jb) s)

/-- The actual trace vanishes iff the subtracted scalar times the
    recovered three is one. No tracelessness assumption is used. -/
theorem center_test (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (zz : hs_form Q e o sign Z Z d) (nd : ¬ SameRow Q d o) (rj : Aligned Q e j)
    (ee : IntrinsicSum Q e e a) (ae : IntrinsicSum Q a e b) :
    CarrierTrace Q e o f (CenteredProjection Q e o sign j Z) o ↔ am_mul Q e o j b e := by
  have law {t : X} (tr : CarrierTrace Q e o f (CenteredProjection Q e o sign j Z) t) :
      ∃ c, am_mul Q e o j b c ∧ IntrinsicSum Q c t e := by
    obtain ⟨_,c,p,s,ct⟩ := carrier_diff_trace w (fun _ _ => centered_split w)
      (fun _ _ => scalar_output w) tr
    have eq := (projector_trace w pin zz nd).mp p
    cases eq
    exact ⟨c,scalar_triple w rj ee ae s,ct⟩
  have g := an_group w
  constructor
  · intro tr
    obtain ⟨c,jb,co⟩ := law tr
    exact am_move w jb am_refl am_refl (am_rev (g.single co (g.reversible.toProbeSum.zero g.origin c).2))
  intro prod
  obtain ⟨t,tr⟩ := carrier_trace_total w (centered_total w zz nd rj)
    (fun _ _ h => (centered_axes w h).2)
  obtain ⟨_,jb,ct⟩ := law tr
  have eq := g.cancel ((ag_rows w (am_congr w jb prod am_refl am_refl) am_refl am_refl).mp ct)
    (g.reversible.toProbeSum.zero g.origin e).2 am_refl
  have z : t = o := pin (rw_exact pin (am_null w)) eq
  exact z ▸ tr

theorem centered_trace (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (zz : hs_form Q e o sign Z Z d) (nd : ¬ SameRow Q d o)
    (ee : IntrinsicSum Q e e a) (ae : IntrinsicSum Q a e b) (jb : am_mul Q e o j b e) :
    CarrierTrace Q e o f (CenteredProjection Q e o sign j Z) t ↔ t = o := by
  have rj := ad_axis w jb
  constructor
  · intro tr
    obtain ⟨_,_,p,s,ct⟩ := carrier_diff_trace w (fun _ _ => centered_split w)
      (fun _ _ => scalar_output w) tr
    have eq := (projector_trace w pin zz nd).mp p
    cases eq
    have ce := am_congr w (scalar_triple w rj ee ae s) jb am_refl am_refl
    have g := an_group w
    exact pin (rw_exact pin (am_null w)) (g.cancel ((ag_rows w ce am_refl am_refl).mp ct)
      (g.reversible.toProbeSum.zero g.origin e).2 am_refl)
  intro eq
  subst t
  exact (center_test w pin zz nd rj ee ae).mpr jb

theorem turned_trace (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (zz : hs_form Q e o sign Z Z d) (nd : ¬ SameRow Q d o)
    (ee : IntrinsicSum Q e e a) (ae : IntrinsicSum Q a e b) (jb : am_mul Q e o j b e)
    (ri : Aligned Q e i) :
    CarrierTrace Q e o f (TurnProjection Q e o sign j i Z) t ↔ t = o := by
  have van {u : X} (tr : CarrierTrace Q e o f (TurnProjection Q e o sign j i Z) u) :
      u = o := by
    obtain ⟨c,h,p⟩ := carrier_scaled_trace (S:=CenteredProjection Q e o sign j Z) (i:=i)
      w (fun _ _ h => h) (fun _ _ h => (centered_axes w h).2) tr
    have eq := (centered_trace w pin zz nd ee ae jb).mp h
    subst c
    exact pin (rw_exact pin (am_null w)) ((am_zero w p).mpr (.inr am_refl))
  refine ⟨van,?_⟩
  intro eq
  subst t
  obtain ⟨u,tr⟩ := carrier_trace_total w (turned_total w zz nd (ad_axis w jb) ri)
    (fun _ _ h => (turned_axes w h).2)
  exact van tr ▸ tr

#print axioms CarrierScalar
#print axioms scalar_output
#print axioms centered_split
#print axioms carrier_scalar_trace
#print axioms three_positive
#print axioms scalar_triple
#print axioms center_test
#print axioms centered_trace
#print axioms turned_trace
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
