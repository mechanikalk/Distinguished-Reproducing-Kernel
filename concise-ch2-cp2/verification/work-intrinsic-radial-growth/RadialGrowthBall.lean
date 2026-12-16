import RadialGrowthView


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

/-- The open ball is read by the original compact table. -/
theorem rg_ball (r : ReturnsAt K e f o) :
    UnitInterior (Links K) y ↔ Range.Precedes K y e ∧ ¬ Range.Precedes K e y := by
  obtain ⟨p,anc,_⟩ := geometry r
  obtain ⟨b,_,yy,_⟩ := pair_value p y y
  have ee := p.unit_pair (show Radial (Links K) e e from .inl rfl)
  apply (unit_less p anc yy).trans
  constructor
  · rintro ⟨le,ne⟩
    exact ⟨(Range.radius_iff r yy ee).mpr le,
      fun ge => ne (norm_antisymm p le ((Range.radius_iff r ee yy).mp ge))⟩
  rintro ⟨le,lt⟩
  refine ⟨(Range.radius_iff r yy ee).mp le,?_⟩
  intro eq
  subst b
  exact lt ((Range.radius_iff r ee yy).mpr (norm_refl p (.inl rfl)))

/-- Only interior hyperbolic diagonal readings, using the unit of K. -/
def rg_other (K : X → X → X → Prop) (y a : X) :=
  ∃ e o, ConstantRow K o e ∧ Range.Precedes K y e ∧ ¬ Range.Precedes K e y ∧
    Dual (Links K) e false y y a

theorem rg_cross (h : ir_table K) :
    ∃ e o, ConstantRow K o e ∧ Origin (Links K) o ∧
      (∀ y a, rg_other K y a ↔ Range.Precedes K y e ∧ ¬ Range.Precedes K e y ∧
        Dual (Links K) e false y y a) ∧
      (∀ x a, K x x a → ∃ y b t, Projective.metric (Links K) e true o x b t ∧
        Projective.pairing (Links K) e y y b ∧ Projective.pairing (Links K) e x y o ∧
        rg_other K y a) ∧
      ∀ y a, rg_other K y a → ∃ x b t, Projective.metric (Links K) e true o x b t ∧
        Projective.pairing (Links K) e y y b ∧ Projective.pairing (Links K) e x y o ∧
        K x x a := by
  obtain ⟨e,o,Y,L,G,E,F,O,row,zero,only,d,de,do',k,p,s,r,_⟩ := rg_view h
  have other (y a : X) : rg_other K y a ↔ Range.Precedes K y e ∧ ¬ Range.Precedes K e y ∧
      Dual (Links K) e false y y a := by
    refine ⟨?_,fun m => ⟨e,o,row,m⟩⟩
    rintro ⟨j,v,c,g⟩
    exact only v j c ▸ g
  refine ⟨e,o,row,zero,other,?_,?_⟩
  · intro x a h
    obtain ⟨u,dx⟩ := d.left x
    obtain ⟨w,da⟩ := d.left a
    obtain ⟨v,b,t,mt,yy,xy,_,le,lt,val⟩ := rg_diagonal r ((k dx dx da).mp h)
    obtain ⟨y,dy⟩ := d.right v
    obtain ⟨q,dq⟩ := d.right b
    obtain ⟨l,dl⟩ := d.right t
    exact ⟨y,q,l,(ir_carry_metric p s d de true do' dx dq dl).mpr mt,
      (ir_carry_pairing p s d de dy dy dq).mpr yy,(ir_carry_pairing p s d de dx dy do').mpr xy,
      (other _ _).mpr ⟨(ir_precedes_map d k dy de).mpr le,fun bad =>
        lt ((ir_precedes_map d k de dy).mp bad),(ir_carry_dual p s d de false dy dy da).mpr val⟩⟩
  intro y a ha
  obtain ⟨le,lt,val⟩ := (other y a).mp ha
  obtain ⟨v,dy⟩ := d.left y
  obtain ⟨w,da⟩ := d.left a
  have iy := (rg_ball r).mpr ⟨(ir_precedes_map d k dy de).mp le,fun bad =>
    lt ((ir_precedes_map d k de dy).mpr bad)⟩
  obtain ⟨u,b,t,mt,yy,xy⟩ := rg_inverse r iy
  obtain ⟨x,dx⟩ := d.right u
  obtain ⟨q,dq⟩ := d.right b
  obtain ⟨l,dl⟩ := d.right t
  exact ⟨x,q,l,(ir_carry_metric p s d de true do' dx dq dl).mpr mt,
    (ir_carry_pairing p s d de dy dy dq).mpr yy,(ir_carry_pairing p s d de dx dy do').mpr xy,
    (k dx dx da).mpr ((rg_same r mt yy).mpr ((ir_carry_dual p s d de false dy dy da).mp val))⟩

#print axioms rg_ball
#print axioms rg_other
#print axioms rg_cross
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
