import OPOrbitLong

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


/-- Read the half before selecting a long row. A nonempty family
    excludes r=3 since its predecessor cannot be a power of two. -/
theorem op_orbit_base {C H : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hr : CountPrime Q e o r)
    (hp : CountPrime Q e o p) (odd : ¬ CountDvd Q e o d p)
    (hu : rc_count Q e o u) (pe : IntrinsicSum Q p e q)
    (nn : IntrinsicSum Q n n g) (qu : am_mul Q e o q u g)
    (rows : OPFocusRows Q e o d r C H) (nH : ¬ SameRow Q H o) :
    ∃ x a, rc_count Q e o x ∧ am_mul Q e o u x n ∧ IntrinsicSum Q x x q ∧
      rc_count Q e o a ∧ Smaller Q e o e a ∧ IntrinsicSum Q d a r := by
  have one := count_one w
  have hd := rc_succ one two
  have nd := roc_live w one two
  have qd := residue_add_right w hd nd (op_odd w two hp.1 odd) one pe two
  obtain ⟨x,hx,dx⟩ := residue_dvd_transport w hd (residue_symm qd) (cd_self w hd)
  obtain ⟨y,_,xu⟩ := cd_mul w hx hu
  have yn := (am_cancel w nd (op_reassociate w dx xu qu) ((ri_double w two).mpr nn)).mpr am_refl
  obtain ⟨l,hl,le⟩ := (rc_cases hr.1).resolve_left hr.2.1
  obtain ⟨_,_,_,_,none⟩ := op_focus_predecessor w two nH rows le
  have nl : ¬ SameRow Q l o := fun lo =>
    hr.2.2.1 (am_rev ((rc_add_zero w lo).mp (an_swap w le)))
  have ne : ¬ SameRow Q l e := fun eq =>
    none o (rpow_null (cd_axis w hd) am_refl eq)
  obtain ⟨v,hv,dv⟩ := op_twice w one nl ⟨l,hl,am_one_left⟩ ne two
  have nv : ¬ SameRow Q v o := fun vo => none e (rpow_move w (rpow_one w (cd_axis w hd))
    am_refl am_refl ((rc_add_zero w vo).mp dv))
  obtain ⟨a,ve⟩ := (an_group w).reversible.toProbeSum.total v e
  exact ⟨x,a,hx,am_move w (aq_comm w xu (cd_axis w hu)) am_refl am_refl yn,
    (ri_double w two).mp dx,rc_succ hv ve,⟨v,hv,nv,an_swap w ve⟩,az_rotate w dv ve le⟩

#print axioms op_orbit_base
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
