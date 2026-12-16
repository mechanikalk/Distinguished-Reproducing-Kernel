import ReturnPureBack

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

/-- The identity on labels commutes with every incidence bridge.
    The comparison of outputs only needs equality of their rows. -/
theorem mg_identity_center (Q : X → X → Prop) :
    Bridge Q Q Eq ∧ ∀ D, Bridge Q Q D →
      ∀ {x u v a b}, x=u → D x v → D u a → v=b → SameRow Q a b := by
  refine ⟨bridge_identity Q,?_⟩
  rintro D d x _ v a _ rfl xv xa rfl
  exact d.same_row xa xv

/-- Intrinsic negation is natural even across different carriers.
    The two additive origins must correspond under the bridge. -/
theorem mg_negation_natural {Y : Type} {R : Y → Y → Prop} {G : X → Y → Prop}
    {O X' Y' : Y} (d : Bridge Q R G) (z : G o O) (dx : G x X') (dy : G y Y') :
    IntrinsicSum Q x y o ↔ IntrinsicSum R X' Y' O :=
  ir_carry_sum d dx dy z

/-- Negation commutes with every incidence bridge, including those
    for which no preservation of numerical pairings is assumed. -/
theorem mg_negation_center (p : Spine Q e f o) :
    Bridge Q Q (fun x y => IntrinsicSum Q x y o) ∧ ∀ D, Bridge Q Q D →
      ∀ {x u v a b}, IntrinsicSum Q x u o → D x v → D u a →
        IntrinsicSum Q v b o → SameRow Q a b := by
  refine ⟨negate_bridge p,?_⟩
  intro D d x u v a b xu xv ua vb
  obtain ⟨i,oi⟩ := d.left o
  have oo : D o o := p.pin ((d.origin oi).mp p.origin) ▸ oi
  exact (negate_bridge p).same_row ((mg_negation_natural d oo xv ua).mp xu) vb

theorem mg_negation_involution (p : Spine Q e f o)
    (h : IntrinsicSum Q x y o) (k : IntrinsicSum Q y z o) : SameRow Q z x :=
  (negate_bridge p).same_row k (negate_reverse p h)

/-- A fixed row gives two coordinates equal to their own additive
    inverses. The recovered arithmetic rules out either being live. -/
theorem mg_negation_fixed (p : Spine Q e f o) (h : IntrinsicSum Q x y o) :
    SameRow Q x y ↔ x=o := by
  constructor
  · intro row
    have twice : ∀ {t}, Plus Q e f t t o → t=o := by
      intro t h
      have rt := ((p.incidence.projective_plus p.moves _ _ _).mpr h).1
      rcases p.split rt with zero|live
      · exact p.pin zero
      obtain ⟨_,r,_,_,inv,_⟩ := p.two_sided_inverse rt live
      exact (p.not_two ⟨o,p.origin,p.left_dist h inv inv (p.times_zero_right r)⟩).elim
    obtain ⟨a,b,g⟩ := p.cover x
    obtain ⟨c,d,k⟩ := p.cover y
    obtain ⟨rfl,rfl⟩ := p.incidence.coords p.moves g k row
    obtain ⟨aa,bb⟩ := negate_coords p g k h
    obtain rfl := twice aa
    obtain rfl := twice bb
    exact p.pin (p.frame.vanish p.origin g)
  intro eq
  have zx : Origin Q x := eq.symm ▸ p.origin
  have zy := ((negate_bridge p).origin h).mp zx
  exact fun t => ⟨fun a => (zx t a).elim,fun b => (zy t b).elim⟩

theorem mg_negation_distinct (p : Spine Q e f o) :
    ∃ y, IntrinsicSum Q e y o ∧ ¬ SameRow Q e y := by
  obtain ⟨y,h⟩ := (negate_bridge p).left e
  exact ⟨y,h,fun r => p.unit (((mg_negation_fixed p h).mp r).symm ▸ p.origin)⟩

#print axioms mg_identity_center
#print axioms mg_negation_natural
#print axioms mg_negation_center
#print axioms mg_negation_involution
#print axioms mg_negation_fixed
#print axioms mg_negation_distinct
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
