import NativePolarReturnTransport

/-! Derive both projections. Either compact projection in isolation recovers the arithmetic, return tests and canonical symmetry. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open AreaLaw
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

def ReturnedState (Q : X → X → Prop) (e f o : X) (K : X → X → X → Prop) :=
  let R := ReturnGraph Q e f o
  SignedState Q e f o K ∧ SlideTest Q e f o ∧ CornerTest Q e f o ∧
    ReturnsCorner Q e f o R ∧ CoherentMove R Q Q e e K K ∧
    (∀ x y, Chain R R x y ↔ SameRow Q x y) ∧
    ∀ D, ReturnsCorner Q e f o D → CoherentMove D Q Q e e K K ∧
      (∀ x y, Enlarge Q D x y ↔ R x y) ∧ (SeparatedRows Q → ∀ x y, D x y ↔ R x y)

theorem returned_iff : ReturnedState Q e f o K ↔ RealizesTable Q e f o K := by
  refine ⟨fun r => signed_iff.mp r.1,fun h => ?_⟩
  have s := start_iff.mpr h.presents
  have r := return_canonical s
  exact ⟨signed_iff.mpr h,slide_test_iff.mpr s,corner_test_iff.mpr s,r,r.coherent h,
    return_square s,fun _ d => ⟨d.coherent h,
      fun x y => (d.enlarge h.spine x y).trans (return_graph s x y).symm,
      fun sep => d.unique h.spine sep r⟩⟩

theorem returned_build (h : Start Q e f o) : ReturnedState Q e f o (Build Q e f o) :=
  returned_iff.mpr (start_iff.mp h).realizes

def RecoversReturn (Q : X → X → Prop) (e f o : X) (K A : X → X → X → Prop) :=
  let P := Flow.Contact A
  SignedDecoder Q e f o K A ∧ ReturnedState P e f o (Reconstitute A) ∧
    Equivalent Q P ∧ (∀ D, ReturnsCorner Q e f o D ↔ ReturnsCorner P e f o D) ∧
    ∀ x y, ReturnGraph Q e f o x y ↔ ReturnGraph P e f o x y

theorem recover_return (h : RealizesTable Q e f o K) (v : Flow.Channel Q e A) :
    RecoversReturn Q e f o K A := by
  have d := signed_decode h v
  have g := (channel_unit ⟨_,_,h.presents⟩ v).1
  exact ⟨d,returned_iff.mpr d.1.2.2.2.2.2.2.1,g,
    fun _ => ⟨ReturnsCorner.under g,ReturnsCorner.under g.reverse⟩,graph_under g⟩

theorem bootstrap_channels :
    SlideTest Q e f o ↔
    let K := Build Q e f o
    ReturnedState Q e f o K ∧ RecoversReturn Q e f o K (quadrance Q e true) ∧
      RecoversReturn Q e f o K (spread Q e true) := by
  refine ⟨fun h => ?_,fun h => h.1.2.1⟩
  have s := slide_test_iff.mp h
  have k := (start_iff.mp s).realizes
  exact ⟨returned_build s,recover_return k (.inl fun _ _ _ => Iff.rfl),
    recover_return k (.inr fun _ _ _ => Iff.rfl)⟩

theorem reproducing_recovery :
    Reproducing Q ↔ ∃ e f o, let K := Build Q e f o
      ReturnedState Q e f o K ∧ RecoversReturn Q e f o K (quadrance Q e true) ∧
        RecoversReturn Q e f o K (spread Q e true) :=
  exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => bootstrap_channels

#print axioms ReturnedState
#print axioms returned_iff
#print axioms returned_build
#print axioms RecoversReturn
#print axioms recover_return
#print axioms bootstrap_channels
#print axioms reproducing_recovery
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
