import AbcDirectData

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a c d q m s x y : X}

/-- Equal summands would make q twice the first summand. Thus an
    odd sum admits a strict ordering, preserving the original rows. -/
theorem abc_direct_sort (w : rw_marked Q e o f M D P)
    (base : AbcPoint Q e o x y q m s) (two : IntrinsicSum Q e e d)
    (odd : ¬ CountDvd Q e o d q) :
    ∃ a c, AbcPoint Q e o a c q m s ∧ Smaller Q e o a c ∧
      (SameRow Q x a ∨ SameRow Q x c) := by
  have ne : ¬ SameRow Q x y := fun eq => odd ⟨x,base.1,(ri_double w two).mpr
    ((ag_rows w am_refl (am_rev eq) am_refl).mp base.2.2.2.2.2.1)⟩
  rcases abc_order w base.1 base.2.1 with xy|yx
  · have lt := (abc_order w base.2.1 base.1).resolve_left fun yx =>
      ne (count_bound_antisymm w xy yx)
    exact ⟨x,y,base,lt,.inl am_refl⟩
  exact ⟨y,x,abc_point_swap w base,yx,.inr am_refl⟩

/-- The positive gap b between a and c is odd because q = 2a + b.
    Squaring the endpoints realizes q itself as the quotient of the
    new gap by b. -/
theorem abc_direct_order (w : rw_marked Q e o f M D P)
    (base : AbcPoint Q e o a c q m s) (ac : Smaller Q e o a c)
    (two : IntrinsicSum Q e e d) (odd : ¬ CountDvd Q e o d q) :
    ∃ b n r x y z M' S U, AbcPoint Q e o a b c n r ∧ (¬ CountDvd Q e o d b) ∧
      AbcDirectData Q e o a b c d x y z M' S q U := by
  obtain ⟨ha,hc,na,nc,cop,plus,_⟩ := base
  obtain ⟨b,hb,nb,ab⟩ := ac
  have pd := abc_leg_two_prime w two
  obtain ⟨t,_,da⟩ := cd_mul w pd.1 ha
  have bt := az_rotate w (an_swap w ab) ((ri_double w two).mp da) (an_swap w plus)
  have db : ¬ CountDvd Q e o d b := fun hit => odd (cd_add w hit ⟨a,ha,da⟩ bt)
  have pair : CountCoprime Q e o a b := fun i hi ia ib => cop i hi ia (cd_add w ia ib ab)
  obtain ⟨u,hu,prod⟩ := cd_mul w ha hb
  obtain ⟨n,hn,last⟩ := cd_mul w hu hc
  obtain ⟨r,rad⟩ := abc_radical_exists w hn (aq_live w last (aq_live w prod na nb) nc)
  have point : AbcPoint Q e o a b c n r := ⟨ha,hb,na,nb,pair,ab,⟨u,prod,last⟩,rad⟩
  obtain ⟨x,y,z,M',S,_,U,data⟩ := abc_direct_data w point pd.1 pd.2.1
  have aa := (rpow_step w (rpow_one w (cd_axis w ha)) two).mp data.1.1
  have cc := (rpow_step w (rpow_one w (cd_axis w hc)) two).mp data.1.2.1
  have hq := count_add w ha hc plus
  obtain ⟨Y,_,bq⟩ := cd_mul w hb hq
  have xY := abc_square_difference w ha hc ab plus aa cc bq
  have Yy := (an_group w).cancel xY data.1.2.2.1 am_refl
  exact ⟨b,n,r,x,y,z,M',S,U,point,db,data.1,data.2.1,hq,am_move w bq am_refl am_refl Yy⟩

#print axioms abc_direct_sort
#print axioms abc_direct_order
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
