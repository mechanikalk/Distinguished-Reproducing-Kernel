import ReturnSignedBase
import ReturnSignedThaw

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
variable {E F O I J : Y} {U : X → Prop}
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}
variable {V W Z P H J A₁ B₁ A₂ B₂ : X → Prop}
variable {G G' : (X → Prop) → X → Prop}

/-- Represent U by A minus B, witnessing U+B=A. -/
def sd_rep (Q : X → X → Prop) (e f o : X) (U A B : X → Prop) :=
  mc_pos Q e f o A ∧ mc_pos Q e f o B ∧ sd_eq (mc_sum Q e f U B) A

/-- Only a scalar member of U is compared with zero. -/
theorem sd_split (h : rf_law Q e o) (s : Start Q e f o) (u : mc_state Q e f U) :
    ∃ A B, sd_rep Q e f o U A B := by
  obtain ⟨a,ua⟩ := u.1
  have p := s.1.spine
  have fa := mc_fixed u ua
  have fo := adjoint_zero p
  rcases lub_total h s fo fa with oa|ao
  · exact ⟨U,_,⟨u,mc_down s u ua oa⟩,pm_zero_pos s,fun _ => mc_sum_zero s u⟩
  obtain ⟨b,fb,ab⟩ := cx_mirror p fa
  have oo := (Seed.moves p.incidence p.moves).plus_zero fo.1 p.origin
  have ob := (mc_neg_compare s ab oo).mp ao
  have bpos := mc_pos_point s ob
  exact ⟨_,_,⟨mc_sum_state s u bpos.1,mc_sum_intro s u bpos.1 ua (norm_refl p fb.1) ab⟩,
    bpos,sd_refl⟩

theorem sd_pair_sum (s : Start Q e f o) (u : mc_state Q e f U) (v : mc_state Q e f V)
    (r₁ : sd_rep Q e f o U A₁ B₁) (r₂ : sd_rep Q e f o V A₂ B₂) :
    sd_rep Q e f o (mc_sum Q e f U V) (mc_sum Q e f A₁ A₂) (mc_sum Q e f B₁ B₂) :=
  ⟨pm_sum_pos s r₁.1 r₂.1,pm_sum_pos s r₁.2.1 r₂.2.1,
    sd_trans (sd_shuffle s u v r₁.2.1.1 r₂.2.1.1) (sd_add r₁.2.2 r₂.2.2)⟩

#print axioms sd_rep
#print axioms sd_split
#print axioms sd_pair_sum
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
