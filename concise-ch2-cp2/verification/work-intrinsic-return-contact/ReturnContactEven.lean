import ReturnContactRead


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

/-- Every individual return has even parity. Its terminal direction
    is the destination's direction, which is also the direction of e. -/
theorem ct_even {S : X → Prop} {W : (X → X → Prop) → X → X → Prop}
    (sym : ∀ x y, Q x y → Q y x) (ne : ¬ Origin Q e) (zero : Origin Q o)
    (step : sx_step Q e o) (p : sc_pair Q M N) (ea : M e a)
    (nf : ¬ Origin Q f) (ef : sx_quiet Q e f)
    (run : sc_run Q e S W) (ret : ∀ x, S x → Radial Q a x)
    (d : sc_pair Q D D) : ex_half Q D (W D) := by
  obtain ⟨fe,away⟩ := sx_reverse sym zero step ef nf
  apply ex_parity run ne nf ef fe _ d
  intro sf
  have af : Aligned Q a f := ⟨_,ret _ sf,fun _ => Iff.rfl⟩
  exact away (total_aligned_flip ((p.1.2.2 ea f).mpr (total_aligned_flip af)))

/-- Normalize independently chosen returns to one common length. -/
theorem ct_halves (sym : ∀ x y, Q x y → Q y x) (ne : ¬ Origin Q e)
    (zero : Origin Q o) (step : sx_step Q e o) (h : ct_paths Q e o) :
    ex_sample Q (fun D => ∃ T, sc_pair Q T T ∧ D = Chain T T) := by
  have neq : e≠o := fun eq => ne (eq.symm ▸ zero)
  have loc := ct_first sym ne neq h
  obtain ⟨f,nf,ef⟩ := sx_live ne loc.1
  intro M N m
  obtain ⟨a,ea⟩ := m.1.1 e
  have ra := ct_aligned neq loc (m.1.aligned ea)
  have ao : a≠o := fun eq => ne ((sc_origin m ea).mpr (eq.symm ▸ zero))
  obtain ⟨U,V,D,S,W,z,b,u,d,run,ez,bz,ba,_,ret,_⟩ := (h a ra).resolve_left ao
  obtain ⟨T,t,_,sq⟩ := ct_even sym ne zero step m ea nf ef run ret d
  exact ⟨e,a,U,V,_,z,b,ne,ea,u,⟨T,t,rfl⟩,ez,bz,(sq _ _).mp ba⟩

#print axioms ct_even
#print axioms ct_halves
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
