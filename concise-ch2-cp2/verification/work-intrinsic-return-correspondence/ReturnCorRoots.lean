import ReturnCorOrder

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
/-- A consequence of the contact frame, stated on the recovered axis. -/
def cor_roots (Q : X → X → Prop) (e f : X) :=
  ∀ x, Radial Q e x → ∃ t, Times Q e f t t x

theorem cor_full (h : rf_law Q e o) (s : Start Q e f o) : cor_roots Q e f :=
  (ev_square_iff s.1.spine (cx_ab s)).mp (rf_forward h).2

theorem cor_sign (h : cor_roots Q e f) (s : Start Q e f o) (ax : Adjoint Q e f x x) :
    SquareValue Q e f x ∨ ∃ b, Plus Q e f x b o ∧ SquareValue Q e f b := by
  obtain ⟨_,yy⟩ := h x ax.1
  exact script_sign_fixed_root s.1.spine (cx_ab s) yy ax

theorem cor_sqrt (h : cor_roots Q e f) (s : Start Q e f o) (p : SquareValue Q e f a) :
    ∃ r, SquareValue Q e f r ∧ Times Q e f r r a := by
  have g := s.1.spine
  obtain ⟨_,yy⟩ := h a (norm_square_fixed g p).1
  rcases cor_sign h s (sy_fixed g (cx_ab s) p yy) with q|⟨r,neg,q⟩
  · exact ⟨_,q,yy⟩
  exact ⟨_,q,cx_negative_mul g neg neg yy⟩

#print axioms cor_roots
#print axioms cor_full
#print axioms cor_sign
#print axioms cor_sqrt
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
