import ThermalRectangle
import ThermalWindow
import ThermalProjectionCensus

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- A nonempty range of observed ranks. There is no formula here for the end. -/
def RankRange (Q : X → X → Prop) (e o : X) (R : X → Prop) (h : X) : Prop :=
  rc_count Q e o h ∧ ro_positive Q e o h ∧
    ∀ i, R i ↔ rc_count Q e o i ∧ ro_less Q e o i h

/-- Pair two reports. Use the measured end of the second range as stride. -/
def RankPair (Q : X → X → Prop) (e o : X) (R S : X → Prop) (i : X) : Prop :=
  ∃ h a b, RankRange Q e o S h ∧ R a ∧ S b ∧ ProjectionIndex Q e o h a b i

variable {C' D' : X → Prop}

theorem thermal_range_unique (w : rw_marked Q e o f M D P)
    (left : RankRange Q e o C' h) (right : RankRange Q e o C' H) :
    SameRow Q h H := by
  apply thermal_index_cut w left.1 right.1
  intro i ci
  exact ⟨fun lt => ((right.2.2 i).mp ((left.2.2 i).mpr ⟨ci,lt⟩)).2,
         fun lt => ((left.2.2 i).mp ((right.2.2 i).mpr ⟨ci,lt⟩)).2⟩

/-- The pair code identifies exactly its two reports, and fills
    the entire product range. Neither property is required of RankPair. -/
theorem thermal_range_pair (w : rw_marked Q e o f M D P)
    (left : RankRange Q e o C' h) (right : RankRange Q e o D' H)
    (prod : am_mul Q e o h H c) :
    (∀ a b, C' a → D' b → ∃ i, ProjectionIndex Q e o H a b i) ∧
    (∀ a b x y i j, C' a → D' b → C' x → D' y →
      ProjectionIndex Q e o H a b i → ProjectionIndex Q e o H x y j →
      (SameRow Q i j ↔ SameRow Q a x ∧ SameRow Q b y)) ∧
    RankRange Q e o (RankPair Q e o C' D') c := by
  obtain ⟨cc,pc,ex,same,all⟩ := thermal_rectangle w left.1 left.2.1 right.1 right.2.1 prod
  refine ⟨?_,?_,cc,pc,?_⟩
  · intro a b ca cb
    obtain ⟨aa,ah⟩ := (left.2.2 a).mp ca
    obtain ⟨bb,bH⟩ := (right.2.2 b).mp cb
    exact ex a b aa ah bb bH
  · intro a b x y i j ca cb cx cy
    obtain ⟨bb,bH⟩ := (right.2.2 b).mp cb
    obtain ⟨yy,yH⟩ := (right.2.2 y).mp cy
    exact same a b x y i j ((left.2.2 a).mp ca).1 bb ((left.2.2 x).mp cx).1 yy bH yH
  intro i
  constructor
  · rintro ⟨k,a,b,r',ca,cb,code⟩
    obtain ⟨aa,ah⟩ := (left.2.2 a).mp ca
    obtain ⟨bb,bH⟩ := (right.2.2 b).mp cb
    exact (all i).mp ⟨a,b,aa,ah,bb,bH,thermal_index_move w (thermal_range_unique w r' right) code⟩
  intro ci
  obtain ⟨a,b,ca,ah,cb,bH,code⟩ := (all i).mpr ci
  exact ⟨H,a,b,right,(left.2.2 a).mpr ⟨ca,ah⟩,(right.2.2 b).mpr ⟨cb,bH⟩,code⟩

#print axioms RankRange
#print axioms RankPair
#print axioms thermal_range_unique
#print axioms thermal_range_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
