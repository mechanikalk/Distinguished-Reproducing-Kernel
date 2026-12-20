import OPColumnReturn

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

/-- An immediate image with unit mark p is encountered for the
    first time on the even inputs. One motion must account for
    the present hit and for all earlier exclusions. -/
def OPFirstRow (Q : X → X → Prop) (e o i x p : X) : Prop :=
  ∃ A B, pmv_pair Q A B ∧ A e p ∧
    ImmediateRowImage Q (rc_count Q e o) (RowMoved Q (rc_count Q e o) A) ∧
    (∃ n, OPColumnReturn Q e i x n ∧ RowMoved Q (rc_count Q e o) A n) ∧
    ∀ y s, rc_count Q e o y → CountEven Q e o y → Smaller Q e o y x →
      OPColumnReturn Q e i y s → ¬ RowMoved Q (rc_count Q e o) A s

/-- Identify the first encounter after it has been specified by
    the two motions. -/
theorem op_first_row_test (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (two : IntrinsicSum Q e e d) (hx : rc_count Q e o x) (dx : CountDvd Q e o d x)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e n) :
    OPFirstRow Q e o i x p ↔ CountPrime Q e o p ∧ Smaller Q e o x p ∧ CountDvd Q e o p n := by
  have ret := op_column_return w hi hx xx ae
  constructor
  · rintro ⟨A,B,pair,ep,imm,⟨b,hit,ab⟩,miss⟩
    have hp := (count_prime_motion w).mpr ⟨A,B,pair,ep,imm⟩
    have pn := cd_move w ((count_image_action w pair ep b).mp ab) am_refl
      (am_rev ((ret b).mp hit))
    refine ⟨hp,(op_bound w hp.1 hx).resolve_left ?_,pn⟩
    intro px
    obtain ⟨y,c,s,hy,⟨k,hk,dk⟩,yx,yy,ce,ps⟩ := (op_earlier w two hx dx xx ae hp pn).mp px
    exact miss y s hy ⟨k,hk,(ri_double w two).mp dk⟩ yx
      ((op_column_return w hi hy yy ce s).mpr am_refl) ((count_image_action w pair ep s).mpr ps)
  rintro ⟨hp,xp,pn⟩
  obtain ⟨A,B,pair,ep,imm⟩ := (count_prime_motion w).mp hp
  refine ⟨A,B,pair,ep,imm,⟨n,(ret n).mpr am_refl,(count_image_action w pair ep n).mpr pn⟩,?_⟩
  rintro y b hy ⟨k,hk,kk⟩ yx hit ab
  obtain ⟨c,_,yy⟩ := cd_mul w hy hy
  obtain ⟨s,ce⟩ := (an_group w).reversible.toProbeSum.total c e
  have sb := (op_column_return w hi hy yy ce b).mp hit
  have ps := cd_move w ((count_image_action w pair ep b).mp ab) am_refl (am_rev sb)
  exact read_no_back w xp ((op_earlier w two hx dx xx ae hp pn).mpr
    ⟨y,c,s,hy,⟨k,hk,(ri_double w two).mpr kk⟩,yx,yy,ce,ps⟩)

#print axioms OPFirstRow
#print axioms op_first_row_test
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
