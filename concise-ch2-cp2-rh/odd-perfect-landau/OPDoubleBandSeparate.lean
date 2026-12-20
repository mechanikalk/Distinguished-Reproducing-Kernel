import OPDoubleBandWindow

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

/-- At twice the scale even the full earlier product is coprime
    to the new comparison. No classification of surviving norms
    or existence of any prime norm is required. -/
theorem op_double_band_separate (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (prod : OPBatch Q e o d o n u) (dz : am_mul Q e o d n z)
    (hk : rc_count Q e o k) (zk : Within Q e o z k)
    (test : OPDoubleBand Q e o d k y) : CountCoprime Q e o u y := by
  intro c hc cu cy
  rcases hs_row_cases w c e with same|ne
  · exact same
  have hd := rc_succ (count_one w) two
  have nc : ¬ SameRow Q c o := by
    obtain ⟨q,_,cq⟩ := cu
    exact fun co => (op_batch_live w hd (rc_null am_refl) prod).2.2 ((am_zero w cq).mpr (.inl co))
  obtain ⟨p,hp,pc⟩ := count_prime_factor w hc nc ne
  obtain ⟨a,m,b,v,h,kk,ae,_,proj,_,he,gcd⟩ := test
  have low := op_double_band_low w hd prod dz hk zk kk ae hp (cd_trans w pc cu)
  have high := op_batch_high w proj he gcd hp (cd_trans w pc cy)
  exact (read_no_back w high low).elim

#print axioms op_double_band_separate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
