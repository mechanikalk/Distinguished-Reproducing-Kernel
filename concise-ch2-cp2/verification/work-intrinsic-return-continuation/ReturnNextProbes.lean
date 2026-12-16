import ReturnNextEcho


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

variable {L : X → X → X → Prop}

/-- The two tables give an exact test for agreement of all probes
    up to one common reversal. In the reverse implication the same
    order can be used for both tables. -/
theorem nx_echo_iff (du : Partners K L e f o) :
    (nx_echo K x y u v ∧ nx_echo L x y u v) ↔
    (SameProbes (Links K) x y u v ∨ SameProbes (Links K) x y v u) := by
  refine ⟨fun h => nx_joint du h.1 h.2,?_⟩
  have r := datum_returns_at du.1
  obtain ⟨p,anc,ab,_⟩ := geometry r
  obtain ⟨s,xy⟩ := Escape.table_value r x y
  obtain ⟨t,_,hit,_⟩ := dual_value p anc ab false x y
  have a := sd_pair_dual du
  have l := (a _ _ _).mpr hit
  have keep := dual_probes p false a
  rintro (same|same)
  · exact ⟨⟨s,xy,.inl (((cl_copy r same s).1).mp xy)⟩,
      ⟨t,l,.inl ((keep _ _ _ _ same _).mp l)⟩⟩
  exact ⟨⟨s,xy,.inr (((cl_copy r same s).1).mp xy)⟩,
    ⟨t,l,.inr ((keep _ _ _ _ same _).mp l)⟩⟩

/-- On a symmetric pairing, even the remaining order ambiguity
    disappears. This recovers the exact scalar at the other pair. -/
theorem nx_fixed (du : Partners K L e f o)
    (xy : Projective.pairing (Links K) e x y d)
    (yx : Projective.pairing (Links K) e y x d)
    (pos : nx_echo K x y u v) (neg : nx_echo L x y u v) :
    Projective.pairing (Links K) e u v d ∧ Projective.pairing (Links K) e v u d := by
  have p := (datum_returns_at du.1).spine
  have fix := pair_hermitian p xy yx
  have both {a b : X} (test : SameProbes (Links K) x y a b) :
      Projective.pairing (Links K) e a b d ∧ Projective.pairing (Links K) e b a d := by
    obtain ⟨_,_,g,_⟩ := pair_value p a b
    obtain ⟨_,_,h,_⟩ := pair_value p b a
    have read := (probe_equal p xy g).mp test
    have gd := read.symm ▸ g
    have eq := adjoint_unique p (pair_hermitian p gd h) fix
    exact ⟨gd,eq ▸ h⟩
  rcases nx_joint du pos neg with uv|vu
  · exact both uv
  exact (both vu).symm

#print axioms nx_echo_iff
#print axioms nx_fixed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
