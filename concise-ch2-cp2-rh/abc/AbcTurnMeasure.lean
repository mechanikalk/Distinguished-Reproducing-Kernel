import AbcLegs
import AbcTurnSquare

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

variable {I G H V A B C R : X}

/-- Observe the two positive primitive count coordinates of a square.
    The definition contains neither a sum of squares nor a radical. -/
def AbcSquareView (Q : X → X → Prop) (e o I G H x y : X) : Prop :=
  Gaussian Q e o I G ∧ am_mul Q e o G G H ∧
    (∃ V, am_mul Q e o I y V ∧ IntrinsicSum Q x V H) ∧
    rc_count Q e o x ∧ rc_count Q e o y ∧ (¬ SameRow Q x o) ∧
    (¬ SameRow Q y o) ∧ CountCoprime Q e o x y

/-- Read the two norms and the radical of x y z using the first norm z. -/
def AbcTurnReading (Q : X → X → Prop) (e o G H x y z k g r : X) : Prop :=
  NormAt Q e o G z ∧ NormAt Q e o H k ∧
    (∃ t, am_mul Q e o x y t ∧ am_mul Q e o t z g) ∧ AbcRadical Q e o g r

theorem abc_turn_unique (w : rw_marked Q e o f M D P)
    (left : AbcTurnReading Q e o G H x y z k g r)
    (right : AbcTurnReading Q e o G H x y A B C R) :
    SameRow Q z A ∧ SameRow Q k B ∧ SameRow Q g C ∧ SameRow Q r R := by
  obtain ⟨gz,hk,⟨_,xy,tz⟩,rad⟩ := left
  obtain ⟨ga,hb,⟨_,xy',ta⟩,rad'⟩ := right
  have za := norm_unique w gz ga
  have gc := am_congr w tz ta (am_congr w xy xy' am_refl am_refl) za
  exact ⟨za,norm_unique w hk hb,gc,abc_radical_unique w rad rad' gc⟩

/-- The count radical reads the same prime images before and after squaring. -/
theorem abc_root_radical (w : rw_marked Q e o f M D P)
    (hg : rc_count Q e o g) (gg : am_mul Q e o g g m)
    (rad : AbcRadical Q e o m r) : AbcRadical Q e o g r := by
  refine ⟨rad.1,?_⟩
  intro d hd
  constructor
  · intro rd p hp np cover pg
    exact (rad.2 d hd).mp rd p hp np cover (cd_trans w pg ⟨g,hg,gg⟩)
  intro check
  refine (rad.2 d hd).mpr ?_
  intro p hp np cover pm
  exact check p hp np cover ((count_euclid w ((count_image_prime w hp np).mpr cover)
    hg hg gg pm).elim (fun h => h) (fun h => h))

theorem abc_leg_radical (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o i j k m r) (legs : AbcLegs Q e o i j k x y z) :
    ∃ t g, am_mul Q e o x y t ∧ am_mul Q e o t z g ∧ AbcRadical Q e o g r := by
  obtain ⟨hx,hy,hz,xx,yy,zz⟩ := legs
  obtain ⟨_,_,_,_,_,_,⟨_,ij,mul⟩,rad⟩ := point
  obtain ⟨t,ht,xy⟩ := cd_mul w hx hy
  obtain ⟨g,hg,tz⟩ := cd_mul w ht hz
  exact ⟨t,g,xy,tz,abc_root_radical w hg (aq_quad w (aq_quad w xx yy xy xy ij) zz tz tz mul) rad⟩

/-- Multiplication of the two norms and the coordinate sum calculate
    the same row k. Together they produce a primitive sum of squares. -/
theorem abc_turn_measure (w : rw_marked Q e o f M D P)
    (turn : Turn Q e o I) (view : AbcSquareView Q e o I G H x y) :
    ∃ z k g r i j m, AbcTurnReading Q e o G H x y z k g r ∧
      AbcLegs Q e o i j k x y z ∧ AbcPoint Q e o i j k m r := by
  obtain ⟨gauss,sq,⟨v,iv,xv⟩,hx,hy,nx,ny,cop⟩ := view
  obtain ⟨z,gz,hz⟩ := gaussian_norm w turn gauss
  obtain ⟨i,_,xx⟩ := cd_mul w hx hx
  obtain ⟨j,_,yy⟩ := cd_mul w hy hy
  obtain ⟨k,ij⟩ := (an_group w).reversible.toProbeSum.total i j
  have hk := (norm_squares w turn (.inl hx) (.inl hy) iv xv xx yy ij).1
  have legs : AbcLegs Q e o i j k x y z := ⟨hx,hy,hz,xx,yy,norm_mul w gz gz sq hk⟩
  obtain ⟨m,r,point⟩ := abc_square_point w hx nx hy ny cop xx yy ij
  obtain ⟨t,g,xy,tz,rad⟩ := abc_leg_radical w point legs
  exact ⟨z,k,g,r,i,j,m,⟨gz,hk,⟨t,xy,tz⟩,rad⟩,legs,point⟩

#print axioms AbcSquareView
#print axioms AbcTurnReading
#print axioms abc_turn_unique
#print axioms abc_root_radical
#print axioms abc_leg_radical
#print axioms abc_turn_measure
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
