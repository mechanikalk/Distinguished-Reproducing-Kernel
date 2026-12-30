import OPNonaHalf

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

/-- The two powers in the mixed square readings are ordered by their tallies. -/
theorem op_nona_order {H B : X} (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (ph : rpow_at Q e o p h b) (pH : rpow_at Q e o p H B) :
    CountDvd Q e o b B ∨ CountDvd Q e o B b := by
  rcases rc_distance w (rpow_count ph) (rpow_count pH) with ⟨i,hi,hiH|Hih⟩
  · exact .inl ((multiplicity_power_test w hp ((multiplicity_power w hp pH p).1 am_refl)
      ph).mpr ⟨i,hi,hiH⟩)
  exact .inr ((multiplicity_power_test w hp ((multiplicity_power w hp ph p).1 am_refl)
    pH).mpr ⟨i,hi,Hih⟩)

theorem op_nona_pair_terms (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hq : CountPrime Q e o q)
    (qd : rpow_at Q e o q d x) (qq : am_mul Q e o q q x) (left : DivisorRead Q e o x i z) :
    ∃ m, IntrinsicSum Q q e m ∧ IntrinsicSum Q x m z := by
  obtain ⟨m,a,qm,qa,ae⟩ := op_square_terms w two hq qd left am_refl
  exact ⟨m,qm,az_rotate w (ag_distrib w qm qq (am_one_right w (cd_axis w hq.1)) qa) qm ae⟩

/-- Moving from q to y adds the gap times y + q + 1 to the square reading. -/
theorem op_nona_pair_difference {Y Z : X} (w : rw_marked Q e o f M D P)
    (hq : rc_count Q e o q) (hg : rc_count Q e o g) (hy : rc_count Q e o y)
    (qg : IntrinsicSum Q q g y) (ys : IntrinsicSum Q y q s) (se : IntrinsicSum Q s e v)
    (qm : IntrinsicSum Q q e m) (yn : IntrinsicSum Q y e n)
    (qq : am_mul Q e o q q x) (yy : am_mul Q e o y y Y)
    (xm : IntrinsicSum Q x m z) (Yn : IntrinsicSum Q Y n Z)
    (gv : am_mul Q e o g v a) : IntrinsicSum Q z a Z := by
  obtain ⟨c,_,gs⟩ := cd_mul w hg (count_add w hy hq ys)
  have xc := op_gap_difference w hq hg hy qg ys qq gs yy
  have mg := bezout_translate w qg (an_swap w qm) (an_swap w yn)
  have cg := ag_distrib w se gs (am_one_right w (cd_axis w hg)) gv
  exact raq_medial w xc mg xm cg Yn

#print axioms op_nona_order
#print axioms op_nona_pair_terms
#print axioms op_nona_pair_difference
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
