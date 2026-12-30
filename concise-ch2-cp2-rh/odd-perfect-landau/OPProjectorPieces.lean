import OPBandProjector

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

/-- Either the whole norm divides the power, or a prime above the
    endpoint sees one and the cofactor sees zero. -/
theorem op_projector_pieces (w : rw_marked Q e o f M D P)
    (proj : OPBandProjector Q e o m v)
    (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o) (xm : Within Q e o x m)
    (xx : am_mul Q e o x x c) (ce : IntrinsicSum Q c e n) :
    CountDvd Q e o n v ∨ ∃ p q, CountPrime Q e o p ∧ Smaller Q e o m p ∧
      rc_count Q e o q ∧ am_mul Q e o p q n ∧ Within Q e o q x ∧
      CountDvd Q e o q v ∧ CongruentCount Q e o p v e := by
  obtain ⟨a,l,b,s,t,prod,aa,la,mm,nt,all,pow⟩ := proj
  have ha := (op_row_counts w prod).2
  have hl := count_mul w ha ha aa
  have hb := count_mul w hl ha la
  obtain ⟨k,hk,ke⟩ := (rc_cases (rpow_count pow)).resolve_left nt
  obtain ⟨u,_,bk,_⟩ := rpow_total w (cd_axis w hb) hk
  have bv : CountDvd Q e o b v := ⟨u,op_period_power_count w hb bk,(rpow_step w bk ke).mp pow⟩
  rcases op_band_absorb w prod aa la hx nx xm xx ce with nb|⟨p,q,hp,mp,hq,pq,qx,qa⟩
  · exact .inl (cd_trans w nb bv)
  have ab : CountDvd Q e o a b := ⟨l,hl,aq_comm w la (cd_axis w ha)⟩
  exact .inr ⟨p,q,hp,mp,hq,pq,qx,cd_trans w qa (cd_trans w ab bv),
    op_band_high w prod aa la mm all pow hx xm xx ce hp mp ⟨q,hq,pq⟩⟩

/-- Nonzero means exactly that one prime above the endpoint remains. -/
theorem op_projector_nonzero (w : rw_marked Q e o f M D P)
    (proj : OPBandProjector Q e o m v)
    (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o) (xm : Within Q e o x m)
    (xx : am_mul Q e o x x c) (ce : IntrinsicSum Q c e n) :
    (¬ CountDvd Q e o n v) ↔
      ∃ p, CountPrime Q e o p ∧ Smaller Q e o m p ∧ CountDvd Q e o p n := by
  constructor
  · intro neg
    obtain ⟨p,q,hp,mp,hq,pq,_⟩ := (op_projector_pieces w proj hx nx xm xx ce).resolve_left neg
    exact ⟨p,hp,mp,q,hq,pq⟩
  intro hit nv
  obtain ⟨p,hp,mp,pn⟩ := hit
  have ve := op_projector_high w proj hx xm xx ce hp mp pn
  obtain ⟨i,hi,pi⟩ := residue_dvd_transport w hp.1 ve (cd_trans w pn nv)
  exact hp.2.2.1 (factor_one w hp.1 hi pi).1

#print axioms op_projector_pieces
#print axioms op_projector_nonzero
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
