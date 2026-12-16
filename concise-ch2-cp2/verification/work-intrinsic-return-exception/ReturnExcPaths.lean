import ReturnExcOrbit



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


theorem ex_transitive (sym : ∀ x y, Q x y → Q y x)
    (axes : ∀ a, Radial Q e a → ∃ P R, sc_pair Q P R ∧ P e a)
    (turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y)
    (xy : Aligned Q x y) (yz : Aligned Q y z) : Aligned Q x z := by
  obtain ⟨_,_,p,v⟩ := ex_orbit sym axes turn xy
  exact total_aligned_flip ((p.1.2.2 v z).mpr (total_aligned_flip yz))

theorem ex_along (sym : ∀ x y, Q x y → Q y x)
    (axes : ∀ a, Radial Q e a → ∃ P R, sc_pair Q P R ∧ P e a)
    (turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y)
    (xy : Aligned Q x y) (kx : sx_quiet Q k x) : sx_quiet Q k y := by
  obtain ⟨_,_,p,v⟩ := ex_orbit sym axes turn xy
  intro t r yt
  obtain ⟨u,ru,xu⟩ := (rb_contact_move (e:=k) sym p v).mpr ⟨t,r,yt⟩
  exact kx u ru xu

/-- Two consecutive silent projections must return to the original
    direction, even if the reference misses its own axis. -/
theorem ex_two (sym : ∀ x y, Q x y → Q y x)
    (axes : ∀ a, Radial Q e a → ∃ P R, sc_pair Q P R ∧ P e a)
    (turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y)
    (ne : ¬ Origin Q e) (ret : sx_return Q e)
    (ey : sx_quiet Q e y) (ky : sx_quiet Q k y) : Aligned Q e k := by
  have ye := ex_reverse sym axes turn ey
  have yk := ex_reverse sym axes turn ky
  have ny := ex_live ne axes turn y
  obtain ⟨S,r,_,endp⟩ := ret
  have alt := r (fun A => A y ∨ ∀ t, sx_quiet Q y t → A t) (.inl ey) (by
    rintro A (ay|part)
    · exact .inr fun t h => ⟨y,ny,ay,h⟩
    exact .inl ⟨e,ne,part e ye,ey⟩)
  apply endp
  rcases alt with sy|all
  · have al := total_aligned_flip (endp y sy)
    have self := ex_along sym axes turn al ey
    have ek := ex_reverse sym axes turn (ex_along sym axes turn al ky)
    exact r (fun A => A e ∧ A k) ⟨self,ek⟩
      (fun _ h => ⟨⟨e,ne,h.1,self⟩,⟨e,ne,h.1,ek⟩⟩) |>.2
  exact all k yk

#print axioms ex_transitive
#print axioms ex_along
#print axioms ex_two
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
