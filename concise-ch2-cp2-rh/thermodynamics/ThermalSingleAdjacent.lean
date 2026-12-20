import ThermalPredecessorTest
import ThermalRawPrecedence
import ThermalReachedRows

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- Recover the count from a singleton quadrance. Its reciprocal
    fixes the maximum and strict growth excludes unequal counts. -/
theorem thermal_single_count (w : rw_marked Q e o f M D P)
    (ee : Q e e) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r)
    {E' H' : X → Prop} (run : RetentionAfter Q e o K L (SameRow Q o) i E')
    (after : RetentionAfter Q e o K L (SameRow Q o) j H')
    (one : SingleBlank Q e o L E' t) (other : SingleBlank Q e o L H' t) :
    SameRow Q i j := by
  obtain ⟨_,_,_,_,_,_,top,_,_,em,ht,pt,_⟩ := thermal_single_read w ee kc lp two one
  obtain ⟨_,_,_,_,_,_,high,_,_,en,zt,_,_⟩ := thermal_single_read w ee kc lp two other
  have hz := (am_cancel w pt.2 (am_reverse w ht) (am_reverse w zt)).mpr am_refl
  have mn := (an_group w).cancel em en hz
  rcases ro_total w (ro_self w (roc_nonnegative w (thermal_retention_count run)))
      (ro_self w (roc_nonnegative w (thermal_retention_count after))) with eq|ij|ji
  · exact eq
  · exact (ro_strict w (thermal_stage_extension w kc lp run after top high ij).2.1 mn).elim
  exact (ro_strict w (thermal_stage_extension w kc lp after run high top ji).2.1 (am_rev mn)).elim

/-- A change of names for the collection does not affect its blank
    test. No extensionality axiom is needed. -/
theorem thermal_single_move {E' H' : X → Prop}
    (agree : ∀ a, E' a ↔ H' a) (one : SingleBlank Q e o L H' t) :
    SingleBlank Q e o L E' t := by
  obtain ⟨z,⟨read,a,ha,az⟩,only⟩ := one
  refine ⟨z,⟨read,a,(agree a).mpr ha,az⟩,?_⟩
  rintro y ⟨obs,b,eb,by'⟩
  exact only y ⟨obs,b,(agree b).mp eb,by'⟩

/-- Testing the two singleton measurements alone recognizes an
    immediate successor among independently measured stages. -/
theorem thermal_single_adjacent (w : rw_marked Q e o f M D P)
    (ee : Q e e) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r)
    {E' H' : X → Prop} (run : RetentionAfter Q e o K L (SameRow Q o) i E')
    (after : RetentionAfter Q e o K L (SameRow Q o) j H')
    (one : SingleBlank Q e o L E' q) (other : SingleBlank Q e o L H' t) :
    IntrinsicSum Q i e j ↔ ∃ u p c, hs_cube Q e o q u ∧ am_mul Q e o u u p ∧ RadialCell Q e o c t p := by
  refine Iff.trans ?_ (thermal_single_equation w ee kc lp two one t)
  constructor
  · intro ij
    have step := thermal_retention_step run ij
    exact thermal_single_move (thermal_retention_unique w step _ _ after am_refl) other
  intro next
  obtain ⟨b,ib⟩ := (an_group w).reversible.toProbeSum.total i e
  have bj := thermal_single_count w ee kc lp two (thermal_retention_step run ib) after next other
  exact (ag_rows w am_refl am_refl bj).mp ib

#print axioms thermal_single_count
#print axioms thermal_single_move
#print axioms thermal_single_adjacent
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
