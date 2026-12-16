import ReturnPureAxis
import ReturnPureMotion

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

variable {Z : Type} {P : Z → Z → Prop} {i' j' o' : Z}
variable {G : X → Z → Prop} {H : Y → Z → Prop}


variable {W : X → Y → Prop} {z₁ z₂ u₁ v₁ w₁ x₁ y₁ r₁ : X}
variable {z₁' z₂' u₁' v₁' w₁' x₁' y₁' r₁' j'₁ : Y}
/-- With the source fixed, the extra one-contact frame condition
    is precisely the existence of the signed roots. -/
theorem pure_frame (s : Start Q e f o) : cor_roots Q e f ↔ sgl_frame Q e o (IntrinsicSum Q e) := by
  have p := s.1.spine
  have ax := pure_axis s
  refine ⟨?_, fun b => (pure_axis_iff s).mp b.2.2.2.1⟩
  intro roots
  have m := sc_translate p e
  obtain ⟨_,d,fe,w⟩ := pure_exchange p ax
  exact ⟨fun _ _ => p.symmetric,⟨m.total,m.onto,fun n u v => (m.compare n u v).mp⟩,
    ((sum_laws p).reversible.zero p.origin e).2,
    pure_sgl_axis s roots,f,_,pure_quiet p,d,fe,w,pure_step s⟩

theorem pure_datum (s : Start Q e f o) (r : cor_roots Q e f) : Concise.ContactInput.datum Q :=
  sgl_literal.mpr ⟨e,o,_,(pure_frame s).mp r,
    fun _ m => pure_row_of_turn s.1.spine (pure_axis s)
      (pure_simultaneous s (pure_axis_reflect s m))⟩

theorem pure_shift (s : Start Q e f o) : sc_shift Q e o := by
  have p := s.1.spine
  obtain ⟨c,a,zero,_,neg,ae⟩ := s.from_contact
  obtain rfl := p.pin zero
  have unit := (sum_laws p).reversible.zero p.origin
  refine ⟨_,a,sc_translate p e,PolarSpectral.polar_spectral_swap p neg,ae,(unit e).2,?_⟩
  intro x
  obtain ⟨y,xy⟩ := (sc_translate p e).total x
  exact ⟨_,_,sc_translate p x,(unit x).2,PolarSpectral.polar_spectral_swap p xy,xy⟩

theorem pure_base (s : Start Q e f o) (r : cor_roots Q e f) : sc_base Q e o := by
  have p := s.1.spine
  have sym : ∀ x y, Q x y → Q y x := fun _ _ => p.symmetric
  refine ⟨sym,p.thin,p.origin,pure_shift s,?_,pure_test s⟩
  intro x
  obtain ⟨_,_,d,l,ry,_⟩ := pure_transport r s x
  exact ⟨_,_,sc_turn_of sym (sx_graph sym p.origin p.unit)
    ((probe_symmetry_iff p).mpr d),l,(p.aligned_axis _).mpr ry⟩

theorem pure_law (s : Start Q e f o) (r : cor_roots Q e f) : rf_law Q e o := by
  have p := s.1.spine
  have u := (ev_unit_iff p).mpr (cx_ab s)
  have i : ev_input Q e o := ⟨pure_base s r,pure_axis s,ev_cover_of p,u⟩
  obtain ⟨b,cal⟩ := u
  exact ⟨i.1,i.2.1,b,rf_any i ((ev_square_iff p (cx_ab s)).mpr r) cal⟩

theorem pure_law_iff (s : Start Q e f o) : rf_law Q e o ↔ cor_roots Q e f :=
  ⟨fun h => cor_full h s,pure_law s⟩

#print axioms pure_frame
#print axioms pure_datum
#print axioms pure_shift
#print axioms pure_base
#print axioms pure_law
#print axioms pure_law_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
