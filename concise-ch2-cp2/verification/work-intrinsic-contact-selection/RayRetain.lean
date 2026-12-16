import RayCubic

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RayCycle
open Seed Direction Generation Continuity AreaLaw
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Radial Plus Times Grid Origin)
open MotionTest Fibres ContactsTest Readings Probes

variable {X : Type} {K : X → X → X → Prop} {e f o : X}


open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open PencilMoves (product_axis zero_axis)
variable {Q : X → X → Prop} {a b c d i j k t u v w x y z : X}
variable {D M N : X → X → Prop}

open NativeIncidencePlane (Same)
open Release
variable {r₁ r₂ q s : X}


/-- An old exchange entry retained after a half-turn already has
    the value of the constant row. No value is prescribed. -/
theorem retain_half (r : ReturnsAt K e f o)
    (s : Cycle.Exchange (Links K) e f x z) (half : HalfTurn (Links K) x u)
    (old : K x z d) (kept : K u z d) : d = e := by
  have p := r.spine
  have op := Seed.moves p.incidence p.moves
  have neg := (half_iff p x u).mp half
  obtain ⟨a,_,xz,_⟩ := pair_value p x z
  have zx := (exchange_adjoint p s s a).mpr xz
  obtain ⟨b,_,uz,_⟩ := pair_value p u z
  obtain ⟨c,_,zu,_⟩ := pair_value p z u
  obtain ⟨_,ab⟩ := op.sum_exists p.origin xz.1 uz.1
  obtain ⟨_,ac⟩ := op.sum_exists p.origin xz.1 zu.1
  obtain rfl := pair_unique p (add_first p neg xz uz ab) (pair_zero_left p z)
  obtain rfl := pair_unique p (add_second p neg zx zu ac) (square_zero_flip p (pair_zero_left p z))
  obtain rfl := op.cancel p.origin ab ac
  obtain rfl := read_self r old kept xz zx uz zu
  have ao := p.pin (p.double_zero ⟨_,p.origin,ab⟩)
  exact datum_functional r.datum _ _ _ _ old
    (Range.copy_entry r (r.1.1 z) (pair_zero_left p z) (ao ▸ xz))

theorem half_perp (p : Spine Q e f o) (half : HalfTurn Q x u)
    (xz : Projective.pairing Q e x z o) : Projective.pairing Q e u z o := by
  have op := Seed.moves p.incidence p.moves
  obtain ⟨_,_,uz,_⟩ := pair_value p u z
  obtain ⟨_,ab⟩ := op.sum_exists p.origin xz.1 uz.1
  obtain rfl := pair_unique p (add_first p ((half_iff p x u).mp half) xz uz ab)
    (pair_zero_left p z)
  exact op.cancel p.origin ab (op.plus_zero xz.1 p.origin) ▸ uz

/-- The reference point z is held fixed while the first input moves.
    The half-turn forces the shared label to be the constant-row value. -/
theorem retain_two (r : ReturnsAt K e f o) (nx : ¬ Origin (Links K) x)
    (s : Cycle.Exchange (Links K) e f x z) (t : Cycle.Plane (Links K) e f o x y)
    (t' : Cycle.Plane (Links K) e f o y u) :
    (∃ d, K x z d ∧ K y z d ∧ K u z d) ↔
      RaySpread (Links K) e y x o := by
  have half := (plane_square r.spine x u).mp ⟨y,t,t'⟩
  refine Iff.trans ?_ ((two_cells r nx s t).trans (disjoint_iff_spread r nx t))
  constructor
  · rintro ⟨d,k,l,m⟩
    have eq := retain_half r s half k m
    exact ⟨eq ▸ k,eq ▸ l⟩
  rintro ⟨k,l⟩
  have h := (unit_iff_perp r (x:=x) (y:=z)
    (fun a => (exchange_adjoint r.spine s s a).mpr)).mp k
  exact ⟨e,k,l,Range.copy_entry r (r.1.1 z) (pair_zero_left r.spine z)
    (half_perp r.spine half h)⟩

#print axioms retain_half
#print axioms half_perp
#print axioms retain_two
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RayCycle
