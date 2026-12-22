import AbcWindowLaws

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

/-- Count three steps, double that count twice. These are indices
    of the two successive differences of squares. -/
def AbcBandDegree (Q : X → X → Prop) (e d : X) : Prop :=
  ∃ i j l, IntrinsicSum Q e e i ∧ IntrinsicSum Q i e j ∧ IntrinsicSum Q j j l ∧
    IntrinsicSum Q l l d

theorem abc_band_degree (w : rw_marked Q e o f M D P) :
    ∃ d, AbcBandDegree Q e d ∧ rc_count Q e o d ∧ (¬ SameRow Q d o) := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨i,ei⟩ := plus e e
  obtain ⟨j,ij⟩ := plus i e
  obtain ⟨l,jj⟩ := plus j j
  obtain ⟨d,ll⟩ := plus l l
  have hi := rc_succ (count_one w) ei
  have hj := rc_succ hi ij
  have hl := count_add w hj hj jj
  exact ⟨d,⟨i,j,l,ei,ij,jj,ll⟩,count_add w hl hl ll,
    abc_add_live w hl hl (abc_add_live w hj hj (roc_live w hi ij) jj) ll⟩

/-- Read the twelfth power both as the fourth power of the cube
    and as the cube of the fourth power. -/
theorem abc_band_powers (w : rw_marked Q e o f M D P)
    (deg : AbcBandDegree Q e d) (ha : rc_count Q e o a)
    (aa : am_mul Q e o a a x) (ax : am_mul Q e o a x u)
    (xx : am_mul Q e o x x i) (uu : am_mul Q e o u u j)
    (ap : rpow_at Q e o a d p) :
    am_mul Q e o j j p ∧ ∃ v, am_mul Q e o i i v ∧ am_mul Q e o i v p := by
  obtain ⟨two,three,six,E,T,U,V⟩ := deg
  have one := rpow_one w (cd_axis w ha)
  have sq := rpow_add w one one E aa
  have cube := (rpow_step w sq T).mpr ax
  have sixth := rpow_add w cube cube U uu
  have jp := (rpow_add_iff w sixth sixth V).mp ap
  have xj := aq_quad w ax ax aa xx uu
  have hx := count_mul w ha ha aa
  have hi := count_mul w hx hx xx
  obtain ⟨v,_,iv⟩ := cd_mul w hi hi
  exact ⟨jp,v,iv,aq_quad w xj xj xx iv jp⟩

#print axioms AbcBandDegree
#print axioms abc_band_degree
#print axioms abc_band_powers
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
