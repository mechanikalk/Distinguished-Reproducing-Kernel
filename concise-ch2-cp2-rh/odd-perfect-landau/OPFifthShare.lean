import OPFifthClass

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


/-- A nonsquare sign shares an odd prime with the outside factor
    because the other sign cannot supply it. -/
theorem op_fifth_share {H : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (base : DivisorRead Q e o m i v)
    (om : ¬ CountDvd Q e o d m) (ov : ¬ CountDvd Q e o d v)
    (hy : rc_count Q e o y) (hz : rc_count Q e o z) (hr : rc_count Q e o r)
    (yz : am_mul Q e o y z H) (hR : am_mul Q e o H r m)
    (gap : ¬ ∃ u, rc_count Q e o u ∧ am_mul Q e o u u y)
    (apart : ∀ q, CountPrime Q e o q → (¬ CountDvd Q e o q d) →
      CountDvd Q e o q y → CountDvd Q e o q z → False) :
    ∃ q, CountPrime Q e o q ∧ CountDvd Q e o q y ∧ CountDvd Q e o q r := by
  obtain ⟨a,ha,zr⟩ := cd_mul w hz hr
  have ya := op_reassociate w yz zr hR
  obtain ⟨q,hq,qy,qa⟩ := op_quin_shared w two base om ov hy ha ya (fun u hu uu => gap ⟨u,hu,uu⟩)
  have qd : ¬ CountDvd Q e o q d := by
    rintro ⟨j,hj,qj⟩
    have je := (factor_two w hq.1 hj two qj).resolve_left hq.2.2.1
    have dq := am_congr w qj (am_one_right w (cd_axis w hq.1)) am_refl je
    exact om (cd_move w (cd_trans w qy ⟨a,ha,ya⟩) (am_rev dq) am_refl)
  exact ⟨q,hq,qy,(count_euclid w hq hz hr zr qa).resolve_left (apart q hq qd qy)⟩

/-- Both signs must supply odd primes. At least one of them
    differs from five. -/
theorem op_fifth_pick {F H : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e F)
    (base : DivisorRead Q e o m i v)
    (om : ¬ CountDvd Q e o d m) (ov : ¬ CountDvd Q e o d v)
    (hy : rc_count Q e o y) (hz : rc_count Q e o z) (hr : rc_count Q e o r)
    (yz : am_mul Q e o y z H) (hR : am_mul Q e o H r m)
    (left : ¬ ∃ u, rc_count Q e o u ∧ am_mul Q e o u u y)
    (right : ¬ ∃ u, rc_count Q e o u ∧ am_mul Q e o u u z)
    (apart : ∀ q, CountPrime Q e o q → (¬ CountDvd Q e o q d) →
      CountDvd Q e o q y → CountDvd Q e o q z → False) :
    ∃ q, CountPrime Q e o q ∧ (¬ SameRow Q q F) ∧ CountDvd Q e o q H ∧ CountDvd Q e o q r := by
  obtain ⟨q,hq,qy,qr⟩ := op_fifth_share w two base om ov hy hz hr yz hR left apart
  rcases hs_row_cases w q F with eq|ne
  · have zy := aq_comm w yz (cd_axis w hz)
    obtain ⟨p,hp,pz,pr⟩ := op_fifth_share w two base om ov hz hy hr zy hR right
      (fun a ha ad az ay => apart a ha ad ay az)
    have hd := rc_succ (count_one w) two
    have hf := op_five_prime w two three four five
    have fd := fixed_small_nonmultiple w hf.1 hf.2.1 hd (roc_live w (count_one w) two)
      ⟨t,rc_succ hd three,roc_live w hd three,an_swap w (az_rotate w four two five)⟩
    exact ⟨p,hp,fun pf => apart F hf fd (cd_move w qy eq am_refl) (cd_move w pz pf am_refl),
      cd_trans w pz ⟨y,hy,zy⟩,pr⟩
  exact ⟨q,hq,ne,cd_trans w qy ⟨z,hz,yz⟩,qr⟩

#print axioms op_fifth_share
#print axioms op_fifth_pick
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
