import ThermalSingleEquation
import ThermalRawFour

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

/-- The sixth power strictly preserves order on positive inputs. -/
theorem thermal_sixth_increase (w : rw_marked Q e o f M D P)
    (pa : ro_positive Q e o a) (lt : ro_less Q e o a b)
    (au : hs_cube Q e o a u) (bv : hs_cube Q e o b v)
    (uu : am_mul Q e o u u p) (vv : am_mul Q e o v v q) : ro_less Q e o p q := by
  have pu := cube_positive w au pa
  obtain ⟨i,aa,ai⟩ := au
  obtain ⟨j,bb,bj⟩ := bv
  have ij := thermal_positive_product_lt w pa pa lt lt aa bb
  have uv := thermal_positive_product_lt w pa (ro_times w pa pa aa) lt ij ai bj
  exact thermal_positive_product_lt w pu pu uv uv uu vv

/-- Equal output quadrances cannot hide two different positive
    predecessor readings. No existence principle for roots is used. -/
theorem thermal_previous_unique (w : rw_marked Q e o f M D P)
    (pa : ro_positive Q e o a) (pb : ro_positive Q e o b)
    (left : ∃ u p c, hs_cube Q e o a u ∧ am_mul Q e o u u p ∧ RadialCell Q e o c t p)
    (right : ∃ v q d, hs_cube Q e o b v ∧ am_mul Q e o v v q ∧ RadialCell Q e o d t q) :
    SameRow Q a b := by
  obtain ⟨_,_,_,au,uu,first⟩ := left
  obtain ⟨_,_,_,bv,vv,other⟩ := right
  have eq := (thermal_cell_order w first other).2.mpr am_refl
  rcases ro_total w (ro_self w pa.1) (ro_self w pb.1) with same|lt|gt
  · exact same
  · exact (ro_strict w (thermal_sixth_increase w pa lt au bv uu vv) eq).elim
  exact (ro_strict w (thermal_sixth_increase w pb gt bv au vv uu) (am_rev eq)).elim

/-- Every output of a singleton report lies below the quadrance
    of the unit. The unit report itself has no such predecessor. -/
theorem thermal_below_unit_cell (w : rw_marked Q e o f M D P)
    (pq : ro_positive Q e o q) (qe : ro_less Q e o q e)
    (unit : RadialCell Q e o r a e)
    (step : ∃ u p c, hs_cube Q e o q u ∧ am_mul Q e o u u p ∧ RadialCell Q e o c t p) : ro_less Q e o t a := by
  obtain ⟨u,p,c,qu,uu,next⟩ := step
  have cube : hs_cube Q e o e e := ⟨e,am_one_left,am_one_left⟩
  exact (thermal_cell_order w next unit).1.mp
    (thermal_sixth_increase w pq qe qu cube uu am_one_left)

/-- Exact range criterion. An arbitrary shell admits a predecessor
    precisely when its squared radius can be a sixth power of a
    positive scalar below the unit. Whenever this happens one input row suffices. -/
theorem thermal_predecessor_test (w : rw_marked Q e o f M D P)
    (ee : Q e e) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r)
    (shell : RadialCell Q e o h t b) :
    (∃ E' q, SingleBlank Q e o L E' q ∧ SingleBlank Q e o L (RetainedRows Q e o K L E') t) ↔
      ∃ q u, ro_positive Q e o q ∧ ro_less Q e o q e ∧ hs_cube Q e o q u ∧ am_mul Q e o u u b := by
  constructor
  · rintro ⟨E',q,one,next⟩
    obtain ⟨pq,qe⟩ := (thermal_single_domain w ee kc lp two q).1.mp ⟨E',one⟩
    obtain ⟨u,p,_,qu,uu,cell⟩ := (thermal_single_equation w ee kc lp two one t).mp next
    exact ⟨q,u,pq,qe,qu,am_move w uu am_refl am_refl ((thermal_cell_order w cell shell).2.mpr am_refl)⟩
  rintro ⟨q,u,pq,qe,qu,uu⟩
  obtain ⟨x,one⟩ := (thermal_single_domain w ee kc lp two q).2 pq qe
  exact ⟨SameRow Q x,q,one,(thermal_single_equation w ee kc lp two one t).mpr ⟨u,b,h,qu,uu,shell⟩⟩

#print axioms thermal_sixth_increase
#print axioms thermal_previous_unique
#print axioms thermal_below_unit_cell
#print axioms thermal_predecessor_test
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
