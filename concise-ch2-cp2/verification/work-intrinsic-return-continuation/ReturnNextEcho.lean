import ReturnNextMagnitudes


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

/-- A common label, with either order allowed at the new pair. -/
def nx_echo (K : X → X → X → Prop) (x y u v : X) :=
  ∃ z, K x y z ∧ (K u v z ∨ K v u z)

/-- Reversing the second pair exchanges the factors in its norm.
    This allows the two tables to report different orders. -/
theorem nx_forms (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (s : Bool) (agree : Agree K (Dual Q e s)) (hit : nx_echo K x y u v) :
    ∃ a b c d t, Projective.form Q e s x y a ∧ Projective.form Q e s y x b ∧
      Projective.form Q e s u v c ∧ Projective.form Q e s v u d ∧
      Times Q e f a b t ∧ Times Q e f c d t := by
  obtain ⟨z,xy,alt⟩ := hit
  have val := (agree _ _ _).mp xy
  rcases alt with uv|vu
  · exact nx_magnitudes p anc ab s val ((agree _ _ _).mp uv)
  obtain ⟨a,b,d,c,t,fa,fb,fd,fc,prod,rev⟩ :=
    nx_magnitudes p anc ab s val ((agree _ _ _).mp vu)
  exact ⟨a,b,c,d,t,fa,fb,fc,fd,prod,ab rev⟩

theorem nx_plus (p : Spine Q e f o)
    (pair : Projective.pairing Q e x y d) (form : Projective.form Q e true x y a) :
    Plus Q e f e d a := by
  obtain ⟨_,xy,plus⟩ := form
  obtain rfl := pair_unique p xy pair
  exact (p.incidence.projective_plus p.moves _ _ _).mp plus

theorem nx_minus (p : Spine Q e f o)
    (pair : Projective.pairing Q e x y d) (form : Projective.form Q e false x y a) :
    Plus Q e f d a e := by
  obtain ⟨_,xy,plus⟩ := form
  obtain rfl := pair_unique p xy pair
  exact (p.incidence.projective_plus p.moves _ _ _).mp plus

variable {L : X → X → X → Prop}

/-- For any four points, two common labels suffice to recover all
    incidence probes in one coherent order. Neither input has to be
    radial, fixed, or off the pole. -/
theorem nx_joint (du : Partners K L e f o)
    (pos : nx_echo K x y u v) (neg : nx_echo L x y u v) :
    SameProbes (Links K) x y u v ∨ SameProbes (Links K) x y v u := by
  obtain ⟨p,anc,ab,g⟩ := geometry (datum_returns_at du.1)
  obtain ⟨_,_,xy,_⟩ := pair_value p x y
  obtain ⟨_,_,yx,_⟩ := pair_value p y x
  obtain ⟨_,_,uv,_⟩ := pair_value p u v
  obtain ⟨_,_,vu,_⟩ := pair_value p v u
  obtain ⟨_,_,_,_,_,fa,fb,fc,fd,pp,qq⟩ := nx_forms p anc ab true g pos
  obtain ⟨_,_,_,_,_,ga,gb,gc,gd,mm,nn⟩ := nx_forms p anc ab false (sd_pair_dual du) neg
  rcases nx_resolve p ab pp mm qq nn (nx_plus p xy fa) (nx_plus p yx fb)
    (nx_minus p xy ga) (nx_minus p yx gb) (nx_plus p uv fc) (nx_plus p vu fd)
    (nx_minus p uv gc) (nx_minus p vu gd) with h|h
  · exact .inl ((probe_equal p xy uv).mpr h.1)
  exact .inr ((probe_equal p xy vu).mpr h.1)

#print axioms nx_echo
#print axioms nx_forms
#print axioms nx_plus
#print axioms nx_minus
#print axioms nx_joint
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
