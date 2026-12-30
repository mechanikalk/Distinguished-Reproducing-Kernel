import OPLiftStep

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

/-- At a fixed half-input, test the norm at (py+2)h for division by q. -/
def OPLiftHit (Q : X → X → Prop) (e o d h p q y : X) : Prop :=
  ∃ t g z c s, am_mul Q e o p y t ∧ IntrinsicSum Q t d g ∧
    am_mul Q e o g h z ∧ am_mul Q e o z z c ∧ IntrinsicSum Q c e s ∧ CountDvd Q e o q s

/-- When p exceeds the input, the cofactor lies in the first period.
    It gives a hit, and every hit in that period has its row. -/
theorem op_lift_index (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hp : CountPrime Q e o p) (pp : am_mul Q e o p p q) (hh : rc_count Q e o h)
    (dbl : IntrinsicSum Q h h x) (nx : ¬ SameRow Q x o) (xp : Smaller Q e o x p)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e b)
    (hv : rc_count Q e o v) (pv : am_mul Q e o p v b) :
    Smaller Q e o v p ∧ OPLiftHit Q e o d h p q v ∧
    (∀ y, rc_count Q e o y → Smaller Q e o y p →
      (OPLiftHit Q e o d h p q y ↔ SameRow Q y v)) ∧
    (CountPrime Q e o b ↔ OPLiftHit Q e o d h p q e) := by
  have plus := (an_group w).reversible.toProbeSum.total
  have hx := count_add w hh hh dbl
  obtain ⟨vx,_,_,test⟩ := op_large w hx nx xx ae hp xp hv pv
  have vp := (op_bound w hp.1 hv).resolve_left (fun hle => read_no_back w xp (within_trans w hle vx))
  have hit : OPLiftHit Q e o d h p q v := by
    obtain ⟨g,bd⟩ := plus b d
    have hg := count_add w (count_mul w hp.1 hv pv) (rc_succ (count_one w) two) bd
    obtain ⟨z,hz,gh⟩ := cd_mul w hg hh
    obtain ⟨c,_,zz⟩ := cd_mul w hz hz
    obtain ⟨s,ce⟩ := plus c e
    exact ⟨b,g,z,c,s,pv,bd,gh,zz,ce,(op_lift_step w two hp.1 hp.2.1 pp hh dbl xx ae hv pv
      hv pv bd gh zz ce).mpr (residue_refl w hv hp.1 hp.2.1)⟩
  have only : ∀ y, rc_count Q e o y → Smaller Q e o y p →
      (OPLiftHit Q e o d h p q y ↔ SameRow Q y v) := by
    intro y hy yp
    constructor
    · rintro ⟨t,g,z,c,s,py,td,gh,zz,ce,qs⟩
      exact residue_small_eq w hp.1 hy hv yp vp ((op_lift_step w two hp.1 hp.2.1 pp
        hh dbl xx ae hv pv hy py td gh zz ce).mp qs)
    intro yv
    obtain ⟨t,g,z,c,s,pt,td,gh,zz,ce,qs⟩ := hit
    exact ⟨t,g,z,c,s,am_move w pt am_refl (am_rev yv) am_refl,td,gh,zz,ce,qs⟩
  obtain ⟨r,hr,re⟩ := (rc_cases hp.1).resolve_left hp.2.1
  have nr : ¬ SameRow Q r o := fun ro => hp.2.2.1 (am_rev ((rc_add_zero w ro).mp (an_swap w re)))
  have eq := only e (count_one w) ⟨r,hr,nr,an_swap w re⟩
  exact ⟨vp,hit,only,fun prime => eq.mpr (am_rev (test.mp prime)),
    fun first => test.mpr (am_rev (eq.mp first))⟩

#print axioms OPLiftHit
#print axioms op_lift_index
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
