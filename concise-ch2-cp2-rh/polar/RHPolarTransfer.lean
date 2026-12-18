import RHPolarAngularLinear
import RHPolarFactor

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C E F G H I J N R S T U V W Y Z : X}

/-- Coordinate comparison of a tangent row with its actual radius
    multiple. Neither the coordinates nor a basis vector are chosen. -/
def PolarTransport (Q : X → X → Prop) (e o f i r : X) (A U : X × X × X) :=
  ∃ a u, PolarAngularAt Q e o f i a A.1 A.2.1 A.2.2 ∧
    PolarAngularAt Q e o f i u U.1 U.2.1 U.2.2 ∧ am_mul Q e o r a u

/-- Test an unknown volume multiplier only on angular tangent vectors. -/
def PolarDilation (Q : X → X → Prop) (e o f i r p : X) :=
  ∀ A B C U V W d z, PolarTransport Q e o f i r A U →
    PolarTransport Q e o f i r B V → PolarTransport Q e o f i r C W →
    hp_det Q e o A B C d → (hp_det Q e o U V W z ↔ am_mul Q e o p d z)

theorem polar_transport (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (sr : am_star Q e o r r) {A U : X × X × X} :
    PolarTransport Q e o f i r A U ↔
      am_star Q e o A.1 A.1 ∧ am_star Q e o A.2.1 A.2.1 ∧ am_star Q e o A.2.2 A.2.2 ∧
        hp_smul Q e o r A U := by
  constructor
  · rintro ⟨a,u,ha,hu,ra⟩
    exact ⟨ha.1,ha.2.1,ha.2.2.1,(polar_angular_scale_iff w pin hi ha hu sr).mp ra⟩
  rintro ⟨a,b,d,ru,rv,rt⟩
  obtain ⟨x,_,hx⟩ := polar_angular_exist w hi a b d
  obtain ⟨y,ry,_⟩ := am_total w (am_star_axis w sr) x
  exact ⟨x,y,hx,polar_angular_scale w hx sr ry ru rv rt,ry⟩

/-- A single triple of actual tangent rows already forces the same
    multiplier as all coordinate triples. This includes radius zero. -/
theorem polar_dilation (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (sr : am_star Q e o r r) :
    PolarDilation Q e o f i r p ↔ hs_cube Q e o r p := by
  have ar := am_star_axis w sr
  constructor
  · intro h
    have unit := polar_diagonal w (show hs_cube Q e o e e from ⟨e,am_one_left,am_one_left⟩)
    have oz := am_zero_right w ar
    have re := am_one_right w ar
    obtain ⟨z,rz,_⟩ := denominator_cube w ar
    have pe := (h (e,o,o) (o,e,o) (o,o,e) (r,o,o) (o,r,o) (o,o,r) e z
      ((polar_transport w pin hi sr).mpr ⟨am_star_one,am_star_zero,am_star_zero,re,oz,oz⟩)
      ((polar_transport w pin hi sr).mpr ⟨am_star_zero,am_star_one,am_star_zero,oz,re,oz⟩)
      ((polar_transport w pin hi sr).mpr ⟨am_star_zero,am_star_zero,am_star_one,oz,oz,re⟩)
      unit).mp (polar_diagonal w rz)
    have zp := am_congr w pe (am_one_right w (ad_axis w pe)) am_refl am_refl
    obtain ⟨m,rr,rm⟩ := rz
    exact ⟨m,rr,am_move w rm am_refl am_refl zp⟩
  intro rp A B C U V W d z au bv cw vol
  exact (polar_factor_iff w ar).mpr rp A B C U V W d z vol
    ((polar_transport w pin hi sr).mp au).2.2.2
    ((polar_transport w pin hi sr).mp bv).2.2.2
    ((polar_transport w pin hi sr).mp cw).2.2.2

#print axioms PolarTransport
#print axioms PolarDilation
#print axioms polar_transport
#print axioms polar_dilation
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
