import OPNonaPair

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

/-- The initial return gap is (p−1)b. Raising a return to the
    prime t multiplies its gap by a multiple of t whenever t
    divides the gap. Two repetitions therefore retain t²b. -/
theorem op_nona_repeat {N L J : X} (w : rw_marked Q e o f M D P)
    (ht : CountPrime Q e o t) (tt : am_mul Q e o t t N)
    (hp : CountPrime Q e o p) (pt : CongruentCount Q e o t p e)
    (pow : rpow_at Q e o p k a) (first : DivisorRead Q e o a h b)
    (ke : IntrinsicSum Q k e L) (nl : am_mul Q e o N L J) (nb : am_mul Q e o N b z) :
    ∃ r x, rpow_at Q e o p J r ∧ IntrinsicSum Q e x r ∧ CountDvd Q e o z x := by
  have step {v y q : X} (hy : rc_count Q e o y) (ty : CountDvd Q e o t y)
      (ey : IntrinsicSum Q e y v) (vq : rpow_at Q e o v t q) :
      ∃ m s, rc_count Q e o s ∧ CountDvd Q e o t s ∧
        am_mul Q e o y s m ∧ IntrinsicSum Q e m q := by
    obtain ⟨i,j,s,m,_,_,_,hi,yi,tj,ys,em,_⟩ := op_return_triangle w ht hy ty ey vq
    exact ⟨m,s,count_add w ht.1 (count_mul w hy hi yi) tj,
      cd_add w (cd_self w ht.1) (cd_trans w ty ⟨i,hi,yi⟩) tj,ys,em⟩
  obtain ⟨ha,_,hb⟩ := count_read_counts w first.2
  obtain ⟨u,hu,ue⟩ := (rc_cases hp.1).resolve_left hp.2.1
  have tu := residue_gap_dvd w ht.1 hu (an_swap w ue) (residue_symm pt)
  obtain ⟨y,hy,ub⟩ := cd_mul w hu hb
  obtain ⟨v,hv,pa⟩ := cd_mul w hp.1 ha
  have ey := an_swap w (op_geometric w hp pow first ue pa ub)
  have ty := cd_trans w tu (show CountDvd Q e o u y from ⟨b,hb,ub⟩)
  obtain ⟨q,_,vq,_⟩ := rpow_total w (cd_axis w hv) ht.1
  obtain ⟨m,s,hs,ts,ys,em⟩ := step hy ty ey vq
  have tm := cd_trans w ty (show CountDvd Q e o y m from ⟨s,hs,ys⟩)
  obtain ⟨r,_,qr,_⟩ := rpow_total w (cd_axis w (op_period_power_count w hv vq)) ht.1
  obtain ⟨x,i,hi,ti,mi,ex⟩ := step (count_mul w hy hs ys) tm em qr
  have ln' := aq_comm w nl (cd_axis w (rc_succ (rpow_count pow) ke))
  have pr := op_iterated_power w (rpow_succ pow ke pa) (op_iterated_power w vq qr tt) ln'
  obtain ⟨c,hc,tb⟩ := cd_mul w ht.1 hb
  have by' : CountDvd Q e o b y := ⟨u,hu,aq_comm w ub (cd_axis w hb)⟩
  have cm := op_pair_dvd w ht.1 hs by' ts (aq_comm w tb (cd_axis w hb)) ys
  have cz := aq_comm w (op_reassociate w tt tb nb) (cd_axis w hc)
  exact ⟨r,x,pr,ex,op_pair_dvd w ht.1 hi cm ti cz mi⟩

#print axioms op_nona_repeat
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
