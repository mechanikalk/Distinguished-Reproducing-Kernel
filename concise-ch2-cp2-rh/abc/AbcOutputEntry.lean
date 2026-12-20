import AbcSlopeLaws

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

variable {E R Y : X}

/-- The ceiling is on the factor left in c after removing one
    occurrence of each prime. The comparison itself uses c. -/
def AbcOutputEntry (Q : X → X → Prop) (e o k l Y a b j : X) : Prop :=
  rc_count Q e o j ∧ (¬ SameRow Q j o) ∧
  ∃ c n r z t u v, AbcPoint Q e o a b c n r ∧ AbcRepeatLeg Q e o c z ∧ Within Q e o z Y ∧
    am_mul Q e o j r t ∧ rpow_at Q e o t l u ∧ rpow_at Q e o c k v ∧ Smaller Q e o u v

/-- The same test at the unit, listing the original three terms. -/
def AbcOutputFailure (Q : X → X → Prop) (e o k l Y a b c : X) : Prop :=
  ∃ n r z u v, AbcPoint Q e o a b c n r ∧ AbcRepeatLeg Q e o c z ∧ Within Q e o z Y ∧
    rpow_at Q e o r l u ∧ rpow_at Q e o c k v ∧ Smaller Q e o u v

/-- Keep the uncancelled copy of E. For t = R E and c = E z,
    t^(k+1) < c^k exactly when R^(k+1) E < z^k. -/
theorem abc_output_cancel (w : rw_marked Q e o f M D P)
    (hR : rc_count Q e o R) (hE : rc_count Q e o E) (nE : ¬ SameRow Q E o)
    (hz : rc_count Q e o z) (RE : am_mul Q e o R E t) (Ez : am_mul Q e o E z c)
    (kl : IntrinsicSum Q k e l)
    (tl : rpow_at Q e o t l u) (ck : rpow_at Q e o c k v)
    (Rl : rpow_at Q e o R l x) (zk : rpow_at Q e o z k y) (xE : am_mul Q e o x E g) :
    Smaller Q e o u v ↔ Smaller Q e o g y := by
  obtain ⟨i,Ek,hi,ni,_⟩ := abc_power w hE nE (rpow_count ck)
  obtain ⟨b,El,_⟩ := abc_power w hE nE (rpow_count tl)
  have xb := (rpow_product w RE Rl El).mp tl
  have iy := (rpow_product w Ez Ek zk).mp ck
  have gi := am_compose w xE ((rpow_step w Ek kl).mp El) xb
  exact (abc_dilate w (count_mul w (abc_power_count w hR Rl) hE xE)
    (abc_power_count w hz zk) hi ni (aq_comm w gi (cd_axis w hi)) iy).symm

theorem abc_output_unit (w : rw_marked Q e o f M D P)
    (hit : AbcOutputFailure Q e o k l Y a b c) : AbcOutputEntry Q e o k l Y a b e := by
  obtain ⟨n,r,z,u,v,point,cz,zY,rl,ck,ex⟩ := hit
  exact ⟨count_one w,am_one_live w,c,n,r,z,r,u,v,point,cz,zY,am_one_left,rl,ck,ex⟩

#print axioms AbcOutputEntry
#print axioms AbcOutputFailure
#print axioms abc_output_cancel
#print axioms abc_output_unit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
