import OPProjectorSmall

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Every positive count through the endpoint divides the initial
    product. Its zero reading persists at every positive exponent. -/
theorem op_projector_low (w : rw_marked Q e o f M D P)
    (proj : OPBandProjector Q e o m v)
    (hq : rc_count Q e o q) (nq : ¬ SameRow Q q o) (qm : Within Q e o q m) :
    CongruentCount Q e o q v o := by
  obtain ⟨a,l,b,s,t,prod,aa,la,_,nt,_,pow⟩ := proj
  have ha := (op_row_counts w prod).2
  have hl := count_mul w ha ha aa
  have hb := count_mul w hl ha la
  have qa := (op_band_all w prod).2.1 q hq nq qm
  have ab : CountDvd Q e o a b := ⟨l,hl,aq_comm w la (cd_axis w ha)⟩
  obtain ⟨k,hk,ke⟩ := (rc_cases (rpow_count pow)).resolve_left nt
  obtain ⟨u,_,bk,_⟩ := rpow_total w (cd_axis w hb) hk
  have bv : CountDvd Q e o b v := ⟨u,op_period_power_count w hb bk,(rpow_step w bk ke).mp pow⟩
  obtain ⟨i,hi,qi⟩ := cd_trans w qa (cd_trans w ab bv)
  exact residue_symm (residue_add_multiple w (rc_null am_refl) hq nq hi qi
    ((an_group w).reversible.toProbeSum.zero (ra_origin w) v).1)

/-- While the prime stays above both endpoints, the complementary
    factor sees zero and the prime sees one at both readings. -/
theorem op_projector_stable (w : rw_marked Q e o f M D P)
    (left : OPBandProjector Q e o m v) (right : OPBandProjector Q e o j u)
    (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o)
    (xm : Within Q e o x m) (xj : Within Q e o x j)
    (xx : am_mul Q e o x x c) (ce : IntrinsicSum Q c e n)
    (hp : CountPrime Q e o p) (mp : Smaller Q e o m p) (jp : Smaller Q e o j p)
    (pn : CountDvd Q e o p n) : CongruentCount Q e o n v u := by
  have ve := op_projector_high w left hx xm xx ce hp mp pn
  have ue := op_projector_high w right hx xj xx ce hp jp pn
  obtain ⟨q,hq,pq⟩ := pn
  have nq : ¬ SameRow Q q o := fun qo =>
    roc_live w (count_mul w hx hx xx) ce ((am_zero w pq).mpr (.inr qo))
  have xp := (op_bound w hp.1 hx).resolve_left
    (fun px => read_no_back w mp (within_trans w px xm))
  have qx := (op_large w hx nx xx ce hp xp hq pq).1
  have vo := op_projector_low w left hq nq (within_trans w qx xm)
  have uo := op_projector_low w right hq nq (within_trans w qx xj)
  have cop := (crt_zero_one_iff w hq hp.1 nq hp.2.1).mpr ⟨v,vo,ve⟩
  exact (crt_congruence w hq hp.1 nq hp.2.1 (aq_comm w pq (cd_axis w hq)) cop).mpr
    ⟨residue_trans w hq vo (residue_symm uo),residue_trans w hp.1 ve (residue_symm ue)⟩

#print axioms op_projector_low
#print axioms op_projector_stable
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
