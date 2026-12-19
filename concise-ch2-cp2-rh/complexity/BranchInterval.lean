import BranchUnit

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q M D P R S T : X → X → Prop}
variable {K L : X → X → X → Prop} {e o f a b c d n t u v x y z : X}

variable {i j m : X}

/-- Transport along rows and closure of recovered counts under addition. -/
theorem branch_count_row (w : rw_marked Q e o f M D P)
    (h : rc_count Q e o a) (ab : SameRow Q a b) : rc_count Q e o b := by
  rcases rc_cases h with z|⟨i,hi,s⟩
  · exact rc_null (am_trans (am_rev ab) z)
  exact rc_succ hi ((ag_rows w am_refl am_refl ab).mp s)

theorem branch_add (w : rw_marked Q e o f M D P) (ha : rc_count Q e o a)
    (hb : rc_count Q e o b) (ab : IntrinsicSum Q a b c) : rc_count Q e o c := by
  refine rc_induct hb (fun j => ∀ i, IntrinsicSum Q a j i → rc_count Q e o i) ?_ ?_ c ab
  · exact fun _ z _ s => branch_count_row w ha ((rc_add_zero w z).mp s)
  intro j k _ prev step i s
  obtain ⟨x,ax⟩ := (an_group w).reversible.toProbeSum.total a j
  exact rc_succ (prev x ax) ((rc_add_step w step ax).mp s)

/-- Adding a count cannot take a row below the starting count. -/
theorem branch_lower (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (hj : rc_count Q e o j) (dj : IntrinsicSum Q d j i) :
    ¬ ro_less Q e o i d := by
  intro lt
  rcases rc_cases hj with z|⟨a,ha,step⟩
  · exact ro_strict w lt (am_rev ((rc_add_zero w z).mp dj))
  exact ro_reverse w lt ((roc_gap w hd (branch_add w hd hj dj)).mpr
    ⟨j,hj,roc_live w ha step,dj⟩)

/-- Translation by the first interval preserves the upper cut. -/
theorem branch_shift (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (dd : IntrinsicSum Q d d m)
    (hj : rc_count Q e o j) (dj : IntrinsicSum Q d j i) :
    ro_less Q e o j d ↔ ro_less Q e o i m := by
  have hi := branch_add w hd hj dj
  have hm := branch_add w hd hd dd
  constructor
  · intro lt
    obtain ⟨a,ha,nz,ja⟩ := (roc_gap w hj hd).mp lt
    exact (roc_gap w hi hm).mpr ⟨a,ha,nz,an_swap w
      (az_rotate w (an_swap w ja) (an_swap w dj) dd)⟩
  intro lt
  obtain ⟨a,ha,nz,ia⟩ := (roc_gap w hi hm).mp lt
  obtain ⟨b,jb⟩ := (an_group w).reversible.toProbeSum.total j a
  have bd := (an_group w).cancel (az_rotate w dj jb ia) dd am_refl
  exact (roc_gap w hj hd).mpr ⟨a,ha,nz,(ag_rows w am_refl am_refl bd).mp jb⟩

/-- Every recovered index below the double lies in one of the halves. -/
theorem branch_cut (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (dd : IntrinsicSum Q d d m)
    (hi : rc_count Q e o i) (lt : ro_less Q e o i m) :
    ro_less Q e o i d ∨ ∃ j, rc_count Q e o j ∧ ro_less Q e o j d ∧ IntrinsicSum Q d j i := by
  obtain ⟨j,hj,ij|dj⟩ := rc_distance w hi hd
  · rcases rc_cases hj with z|⟨a,ha,step⟩
    · have di := am_rev ((rc_add_zero w z).mp ij)
      have dz := (rc_add_zero w (a:=o) am_refl).mpr di
      exact .inr ⟨o,rc_null am_refl,(branch_shift w hd dd (rc_null am_refl) dz).mpr lt,dz⟩
    exact .inl ((roc_gap w hi hd).mpr ⟨j,hj,roc_live w ha step,ij⟩)
  exact .inr ⟨j,hj,(branch_shift w hd dd hj dj).mpr lt,dj⟩

/-- The unit interval of counts has just the blank row. -/
theorem branch_first (w : rw_marked Q e o f M D P)
    (hi : rc_count Q e o i) (lt : ro_less Q e o i e) : SameRow Q i o := by
  rcases rc_cases hi with z|⟨j,hj,step⟩
  · exact z
  have he : rc_count Q e o e :=
    rc_succ (rc_null am_refl) (((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1)
  exact (branch_lower w he hj (an_swap w step) lt).elim

#print axioms branch_count_row
#print axioms branch_add
#print axioms branch_lower
#print axioms branch_shift
#print axioms branch_cut
#print axioms branch_first
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
