import OPBatchUnit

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

/-- Compare the product of the first n even-input norms with the
    predecessor of a projector at n squared plus one. -/
def OPDoubleBand (Q : X → X → Prop) (e o d n y : X) : Prop :=
  ∃ a m u v h, am_mul Q e o n n a ∧ IntrinsicSum Q a e m ∧ OPBatch Q e o d o n u ∧
    OPBandProjector Q e o m v ∧ rc_count Q e o h ∧ IntrinsicSum Q h e v ∧ CountGCD Q e o h u y

theorem op_double_band_exists (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hn : rc_count Q e o n) : ∃ y, OPDoubleBand Q e o d n y := by
  have hd := rc_succ (count_one w) two
  obtain ⟨a,ha,nn⟩ := cd_mul w hn hn
  obtain ⟨m,ae⟩ := (an_group w).reversible.toProbeSum.total a e
  obtain ⟨v,proj⟩ := op_projector_exists w (rc_succ ha ae)
  obtain ⟨u,prod⟩ := op_batch_exists w hd (rc_null am_refl) hn
  obtain ⟨h,y,hh,he,gcd⟩ := op_batch_gcd w hd (rc_null am_refl) prod proj
  exact ⟨y,a,m,u,v,h,nn,ae,prod,proj,hh,he,gcd⟩

theorem op_double_band_square (w : rw_marked Q e o f M D P)
    (hx : rc_count Q e o x) (hz : rc_count Q e o z) (xz : Within Q e o x z)
    (xx : am_mul Q e o x x c) (zz : am_mul Q e o z z a) : Within Q e o c a := by
  obtain ⟨b,_,zx⟩ := cd_mul w hz hx
  exact op_target_bound w hx xz xx zx (op_within_mul w hz xz zx zz)

/-- The input comparison is strict exactly when the norm comparison is strict. -/
theorem op_double_band_order (w : rw_marked Q e o f M D P)
    (hn : rc_count Q e o n) (nn : am_mul Q e o n n a) (ae : IntrinsicSum Q a e m)
    (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o)
    (xx : am_mul Q e o x x c) (ce : IntrinsicSum Q c e s) :
    Smaller Q e o m s ↔ Smaller Q e o n x := by
  constructor
  · intro ms
    exact (op_bound w hx hn).resolve_left (fun xn => read_no_back w ms
      ((op_shift w (an_swap w ce) (an_swap w ae)).mpr (op_double_band_square w hx hn xn xx nn)))
  intro ix
  obtain ⟨b,_,xn⟩ := cd_mul w hx hn
  obtain ⟨r,hr,_,nr⟩ := id ix
  obtain ⟨j,hj,nj⟩ := op_within_mul w hn ⟨r,hr,nr⟩ nn (aq_comm w xn (cd_axis w hn))
  obtain ⟨i,hi,ni,bi⟩ := op_growth_three_scale w hx nx ix xn xx
  obtain ⟨k,ji⟩ := (an_group w).reversible.toProbeSum.total j i
  have hk := count_add w hj hi ji
  have nk : ¬ SameRow Q k o := fun ko => ni (ro_proper w (roc_nonnegative w hj)
    (roc_nonnegative w hi) ((ag_rows w am_refl am_refl ko).mp ji)).2
  exact ⟨k,hk,nk,bezout_translate w (az_rotate w nj ji bi) (an_swap w ae) (an_swap w ce)⟩

#print axioms OPDoubleBand
#print axioms op_double_band_exists
#print axioms op_double_band_square
#print axioms op_double_band_order
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
