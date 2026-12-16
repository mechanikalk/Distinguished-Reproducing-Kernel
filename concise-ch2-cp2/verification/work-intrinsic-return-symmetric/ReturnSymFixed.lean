import ReturnNormEntry


set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}

/-- Over a represented magnitude, every square root is fixed.
    Its norm has the same square as that magnitude, so the two
    represented values agree. Cancel the live common factor. -/
theorem sy_fixed (p : Spine Q e f o) (ab : Abelian Q e f)
    (sa : SquareValue Q e f a) (xx : Times Q e f x x a) :
    Adjoint Q e f x x := by
  rcases p.split (product_axes xx).1 with zero|live
  · obtain rfl := p.pin zero
    exact adjoint_zero p
  have fa := norm_square_fixed p sa
  obtain ⟨_,aa⟩ := p.product fa.1 fa.1
  obtain ⟨c,t,xc,xt,tt⟩ := script_sign_norm_product p ab xx fa aa
  have eq := ordered_heat_root_unique p ab ⟨_,_,xc,xt⟩ sa tt aa
  exact p.cancel_right live (ab (eq ▸ xt)) xx ▸ xc

/-- Over the opposite of the unit the fixed case is impossible.
    A root has unit norm and is sent to its negative. -/
theorem sy_skew (p : Spine Q e f o) (ab : Abelian Q e f)
    (neg : Plus Q e f e a o) (xx : Times Q e f x x a) :
    AxialPhase Q e f o x := by
  obtain ⟨y,xy,unit⟩ := script_sign_unit_root p ab xx (antipode_unit p neg)
  obtain ⟨_,yy⟩ := p.product xy.1 xy.1
  have eq := adjoint_unique p (xy.product p xy xx yy) (antipode_data p neg).1
  rcases (ordered_heat_square_sign p ab xx yy).mp eq.symm with same|sign
  · subst y
    exact (ordered_heat_disjoint p p.unit (unit_square p) ⟨_,neg,_,_,xy,xx⟩).elim
  exact ⟨y,xy,unit,sign⟩

/-- Roots on fixed inputs alone recover both factors of the joint law. -/
theorem sy_roots (r : ReturnsAt K e f o) :
    (∀ a, Adjoint (Links K) e f a a → ∃ x, Times (Links K) e f x x a) ↔ cl_full K := by
  refine ⟨?_,fun h a fa => cl_squares r h a fa.1⟩
  intro root
  obtain ⟨p,_,ab,_⟩ := geometry r
  obtain ⟨a,neg⟩ := (Seed.moves p.incidence p.moves).solve p.origin (.inl rfl) (zero_axis p.origin)
  obtain ⟨x,xx⟩ := root a (antipode_data p neg).1
  obtain ⟨A,ph,_⟩ := nr_phase_code r (sy_skew p ab neg xx)
  apply (cl_iff r).mpr
  apply (script_sign_history_iff r).mpr
  apply (positive_selection r).mpr
  constructor
  · apply (ordered_expansion r).mpr
    refine ⟨?_,(ordered_phase_iff r).mpr ⟨A,ph⟩⟩
    intro b sb
    obtain ⟨y,yy⟩ := root b (norm_square_fixed p sb)
    exact ⟨y,sy_fixed p ab sb yy,yy⟩
  intro b fb
  obtain ⟨y,yy⟩ := root b fb
  exact script_sign_fixed_root p ab yy fb

#print axioms sy_fixed
#print axioms sy_skew
#print axioms sy_roots
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
