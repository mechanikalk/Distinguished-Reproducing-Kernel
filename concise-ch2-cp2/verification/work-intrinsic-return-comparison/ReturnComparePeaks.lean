import ReturnCompareSup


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
variable {s n g : X}


variable {A B : X → X → X → X → Prop} {r q : X}

variable {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
variable {E F O I J : Y} {U : X → Prop} {V : Y → Prop}
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}

/-- The peak radius is single valued even if no peak point has
    been chosen. No sequence of point representatives is needed. -/
theorem rv_numbered_of (h : rf_law (Links K) e o) (s : Start (Links K) e f o)
    (r : ReturnsAt K e f o) (rise : lim_rise (Links K) e f o) : rv_numbered K := by
  rintro S stages ⟨b,top⟩
  have p := s.1.spine
  let A := fun (n : Nat) t => ∃ x, S n x ∧ rv_top K (S n) x ∧
    Projective.pairing (Links K) e x x t
  have seq : lim_sequence A := by
    intro n
    obtain ⟨x,hx,mx⟩ := stages.1 n
    obtain ⟨a,_,xx,_⟩ := pair_value p x x
    refine ⟨a,⟨x,hx,mx,xx⟩,?_⟩
    rintro t ⟨y,hy,my,yy⟩
    exact norm_antisymm p ((rv_le r yy xx).mp (mx y hy)) ((rv_le r xx yy).mp (my x hx))
  have rep {x a : X} (xx : Projective.pairing (Links K) e x x a) :
      rv_top K (fun y => ∃ n, S n y) x ↔ lub_upper (Links K) e f (fun t => ∃ n, A n t) a := by
    constructor
    · intro bound
      refine ⟨rv_fixed s xx,?_⟩
      rintro t ⟨n,y,hy,_,yy⟩
      exact (rv_le r yy xx).mp (bound y ⟨n,hy⟩)
    rintro up y ⟨n,hy⟩
    obtain ⟨t,⟨z,hz,mz,zz⟩,_⟩ := seq n
    exact Range.chain r (mz y hy) ((rv_le r zz xx).mpr (up.2 t ⟨n,z,hz,mz,zz⟩))
  obtain ⟨t,⟨z,hz,mz,zz⟩,_⟩ := seq 0
  have pop : ∃ u, (∃ n, A n u) ∧ NormBelow (Links K) e f o u :=
    ⟨t,⟨0,z,hz,mz,zz⟩,rv_nonneg s zz⟩
  obtain ⟨v,_,bb,_⟩ := pair_value p b b
  apply (rv_sup s r pop rep).mpr
  apply lim_recover h s rise A seq _ ⟨v,(rep bb).mp top⟩
  rintro _ _ ⟨_,_,_,xx⟩
  exact rv_fixed s xx

#print axioms rv_numbered_of
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
