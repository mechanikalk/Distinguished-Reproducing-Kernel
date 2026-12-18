import RHBasisEntry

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
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W : X → X → Prop} {I J N : X → Prop}
variable {F G H : (X → X → Prop) → X → Prop}

/-- Row j of the band scaled by the size of its count interval.
    In scalar coordinates this is (n+1) times the original coefficient. -/
def BasisScaled (Q : X → X → Prop) (e o n j r : X) :=
  ∃ m a, IntrinsicSum Q n e m ∧ BasisEntry Q e o n j a ∧ am_mul Q e o m a r

theorem basis_scaled_total (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hn : rc_count Q e o n) (hj : rc_count Q e o j) :
    ∃ r, BasisScaled Q e o n j r := by
  obtain ⟨a,entry⟩ := basis_entry_total w pin hn hj
  obtain ⟨m,nm⟩ := (an_group w).reversible.toProbeSum.total n e
  obtain ⟨r,ma,_⟩ := am_total w (am_star_axis w (rc_self w (rc_succ hn nm))) a
  exact ⟨r,m,a,nm,entry,ma⟩

theorem basis_scaled_axis (w : rw_marked Q e o f M D P)
    (hn : rc_count Q e o n) (first : BasisScaled Q e o n j a) : Aligned Q e a := by
  obtain ⟨_,_,_,entry,prod⟩ := first
  exact am_closed w prod (zr_axis w (basis_entry_rational w hn entry))

theorem basis_scaled_unique (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hn : rc_count Q e o n) (first : BasisScaled Q e o n j a)
    (second : BasisScaled Q e o n j b) : a = b := by
  have rb := basis_scaled_axis w hn second
  obtain ⟨m,x,nm,entry,mx⟩ := first
  obtain ⟨k,y,nk,other,ky⟩ := second
  have eq := basis_entry_unique w pin hn entry other
  subst y
  exact pin (rw_exact pin rb) (am_congr w mx ky ((an_group w).single nm nk) am_refl)

theorem basis_scaled_zero (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hn : rc_count Q e o n) (nm : IntrinsicSum Q n e m)
    (first : BasisScaled Q e o n o a) : a = m := by
  obtain ⟨l,label⟩ := zlabel_total w hn
  exact basis_scaled_unique w pin hn first
    ⟨m,e,nm,⟨l,label,zcoeff_first⟩,am_one_right w (am_star_axis w (rc_self w (rc_succ hn nm)))⟩

/-- Difference of labels via the two completed squares.
    The factor d = (n+1) − j can be negative or zero. -/
theorem basis_adjacent_gap (w : rw_marked Q e o f M D P)
    (first : ZLabel Q e o i t) (second : ZLabel Q e o n l)
    (ij : IntrinsicSum Q i e j) (nm : IntrinsicSum Q n e m)
    (jd : IntrinsicSum Q j d m) (js : IntrinsicSum Q j m s)
    (ds : am_mul Q e o d s g) : IntrinsicSum Q t g l := by
  have group := an_group w
  have add := group.reversible.toProbeSum.total
  obtain ⟨p,tp⟩ := add t e
  obtain ⟨q,lq⟩ := add l e
  have jj := zlabel_square w first ij tp
  have mm := zlabel_square w second nm lq
  obtain ⟨a,dj,_⟩ := am_total w (ad_axis w ds) j
  obtain ⟨b,dm,_⟩ := am_total w (ad_axis w ds) m
  obtain ⟨c,jm,_⟩ := am_total w (ad_axis w jj) m
  have pa := ag_distrib w jd jj (aq_comm w dj (ad_axis w jj)) jm
  have cb := ad_right w group jd jm dm mm
  have pg := az_rotate w pa (ag_distrib w js dj dm ds) cb
  obtain ⟨h,th⟩ := add t g
  have hq := (rc_add_step w tp (an_swap w th)).mp (an_swap w pg)
  exact (ag_rows w am_refl am_refl (rc_injective w hq lq am_refl)).mp th

#print axioms BasisScaled
#print axioms basis_scaled_total
#print axioms basis_scaled_axis
#print axioms basis_scaled_unique
#print axioms basis_scaled_zero
#print axioms basis_adjacent_gap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
